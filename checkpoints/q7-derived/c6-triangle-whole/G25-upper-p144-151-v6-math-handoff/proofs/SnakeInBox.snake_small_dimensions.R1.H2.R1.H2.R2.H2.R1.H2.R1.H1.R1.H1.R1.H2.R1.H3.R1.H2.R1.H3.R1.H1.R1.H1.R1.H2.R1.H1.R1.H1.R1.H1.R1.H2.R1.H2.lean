import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x9598af943acb06961e56595308d13e588e796aa58695e6564952cfbb966a58595e254a44243314414330440c32f440a584958a5490a981b23ee01b03ed81af3ed6576958654895825472c98b242c8c31d9518912069090324081a112ec3d20f683d00f283c90ba429d0a4028a0a2416d else (if page < 2 then 0x46f51cd47297aa43390d95d350cc43550d465fe5d535898bb3140c5c313d79d2b50ac21d5973c1d647585e616d55b482af0aad6d00aa96cd5b316c35b601245b456cf97265c296e25ad967a58995f25679538d92522557156c548455a8d4149b5421540cd384fe65c196de5ac962257b else 0x790e05879660a079a5fb08109cd1805dc637185bd17d6df516f31bcb7d35c5c7145dda7761d637549caa6e95ba1597165e59a965f59c166059b167159d662097665a5641661f97625b4547d52c54c261e975d8d1634261d50d543450f5440661a613975a5cc97165b2968a5804a45293)) else (if page < 5 then (if page < 4 then 0x5bb96ec83556a35a796b05a7d6ab5ac96a05ad16a15ab56af5ac60ba89ba0ac8b920b2899633f89aa2db53554e38b0a2027cf93cf4f913d84f49f607d8e1748afdf627b621c87a8a22b7ae62617b1a21f85b616c759dd6573ae20073aa1fc87e5ce771b9be485c5be36f861667a19fc8 else 0x91aa07c823207b914e088914608792e9ff47ff5ff39089ffb7fc5ffa928241e906deed7bb244b7bbdeee9181ee89061eeb91018025fa17e95fc17ed5fa9df990064008fadd6d8fa63e875b23e78f9a43290b642c8f91c788f8a3e171de3dc8f6e3da6fadbea6fa63f98fe16e75b996ef) else (if page < 6 then 0x436cfcf3dd4d663174b3b2b60927229876b13bc3ec0cfc2b204b63c68f2e3c88f3a3c98f463a08e8e3a5934e50c931e35692fe3558d824be8d8e4c094164b28bba2f5929e2f4929a2b08ac647f89f228391d62458912254917625094061dd87a2429879642793ce112844e11691e20cb else 0x27cc9e927a09da27649d826bc9402064818205480f20205f417cc5f217ac5e9178c5e217845df17645d8175c5d517505cc172c5c917145a815e63d75b09a1b6865a156825a0567cd9ef67799bc66ad9a1665998765b994764258f563a18d563098a961d57ad5d3d5ce4e012a0473d119))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x4191063417505b41650584159050413d04e413504c412d04341090414101023405cfe23f84f113c40f0c3c0ceff3bf4cf833d8cf033b8cea33a4ce7337ccde3374cdb3354cce3330cb432cccb232c0caa2f9cbe62f94be12f7cbd42f40bcf2f38bca2ef8bb72e8ca0027f89fd27e09f6 else 0x5df577b5dbd76e5db576b5da972f5cb972d5c9171d5c7171b5c657185c4d7105c3570952c14ae52b54a752853ae4eb53ab4e8939f4e7939c4e6d38748d523448a5225489122247fd17e45f517c45e517745c917145c116e45ad16a45a51674599163457515c4561155451514444ed065) else (if page < 10 then 0x3dbd6e163898dc24956dd5b718e6630157031211b353b14882ae50bc4fd557d3db94922274f6d520937f2270f6c4df137a4de01183d8488d069817203b00e1999266099719ca67199c4649d926648d922648591d64697ca5f217c75f057be5ef57b85edd7b65ed57b45e297895e11781 else 0x7da64a57da24a1901249f7cae3f18fc23ef928a48f922db038dfa06f88d23388c91fe187462d77c35f2e852df22851e327851a2c57c9a1458af9f1973b5cd57311cc172f9cb372c5cae72a1be66f3dbb96ed1ba76e7db5a6cf9b266c65bad6c69b0c67b19e5445d99e445999a3f3597e)) else (if page < 13 then (if page < 12 then 0x9925a0c00f1f8283c410f7f58d7876e5b978f622ff90e853c2bfa21076ea45f916a4268c6e1529059f0e4bd4e203e34e1c567d2fa7ce23bc5ce2517881a20a90e65048822437940a50085e217b85ea4f785e640793d24f285223f58fd23f393d64ea939a02c90da4bb90d24b97daa406 else 0x76dda4600da15474aa28e67e07394ba155965392995ec95a374526578a95bb8728249d1e500184fa92394605068539993862098b6603cbea65d597d657995d63698d962698995e3d9d866600585cc99fb68095e60001a186842663997a65d99566549946650993e64e993664c992e64a) else (if page < 14 then 0x709611d903a188861a187784e40a783de11784243d8839d3074b1a5d691e20d7079c9b8f164c18bf1b6d01ee4b80de418f3ced44f83785a28ee5f9f0208d888da1f2554f947d46e1242749dcd68fb1a2083ddea08928b002d4500c8a50480877d7a79969f2a6c2c9ff64a59f96e19dc2 else 0xdb01d66d8e2318d7e30b8901f48840e47674422588de1b787829c2770d1c30858231763a6396932a39c8dee3797dee40d7de9c0f096e03580d9db576da1558aa647782603b2841a0ff7121c107065bfe6fb5bf483f61018a9a2a48c51a1e704d2138e5e3998e6dd957625da4687db99)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x4076001796db3a59f9cc651edd036d21dbd731422c62d0158523e3c170622d38b49b8e6e3db907261c9d6e4a2d17246330804e32f6e21ab89225f61364484051bdec90c4636e569047e3874f203cf439f095025051cd47c566843b11493034bf12fd10c447612381f0072e2970d28847 else (if page < 17 then 0x206d9e7998987b62258c983f81c55dce1007c21e656dcd97161f1886478595f60417905e4518341a9811636d4e84fb123b5cd18833fc19115dc177181b58858d4d2192c20f950d003f26dc106e6d00f3488dcd7b3df437a095cf1c0d202d805882d6213150e8fb61d489221026dddbdf else 0x35dc31235f21c45070c2d04e4d0454542558398f4450fd07d5389ebb4a1812002a1e614f69a8e745c1e782a59d554592e06530d5a0caa65b3c5881c0974fc86efd11317d993609e21833565888655027747217165c5c73c100111e1bb4f17997c7827324369652d7ba8a705fd01b407c)) else (if page < 20 then (if page < 19 then 0x3de8fd0772cd5b35594877980dfe76b12c4848148c654ddc602ca182654434d36d07140af01c901a8f841a1c34f07dca775a892b80c008d4428c6691c0d90b0c2c1c41c2c8ea7ca4a9a20b8d588a58d5429918bd420646d2874a0b682d9cf15605242d4c9505cc19cd4ee13b9915c065 else 0x3e5d1e283958ad235596f93c473b04b93df56e94d88d0db7156e147484ca12484cc6358cc6367423438b6c04c40915928b591969c835911a28c1e7a70304a64a3164f65b01308b3e4974da442f8c0c63686113f079ad8053cdc3af36d54fa4b512d73800ff20929b2a36ccdfd4a11952) else (if page < 21 then 0x8b21682304a1cf6d8014520b62758dd6455103e1218bc86e983706a18db13d393bc36d6210d9d8bf5e053679ef814fc94a56dc5f7281592c33f8bec3aaceac8a195778d5cf9483060d770b99b1284ddca7bd20a55f320df8c604ab42c441e8ccc7c66fc50858a4145892653fd902e293 else 0x7e0cfcb6e441de71f5b097fd648a5431812602d0d73dd9eae5eb83908dd9b3b81a1e8460189ea743db892f457c345b1f7c3d30f4f1255bda5f2c41904ad1c37c30c4c082e10b1c110c984a8f1d87a95810e4c1c823063ca3c78a095aaa36a675e2a35d1634b387812a42a1949107613b))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x52f59c8647d73164924e44f29673598db820e29c8687a5bf742a5b3723be0f589c03747489a0d7905b4553f99b578dda3a30adae556bdaa69259d049219aac6aad7d20214db064a895125aa0eb5f35a867881b7e7129a876a1079b6a25a8368894155ade15b564e3b0564574e6c0a392 else 0x904536a360cd76102980336e17fe517ca73104863e18bdf791bfcd7d36087010fe41e343754066b4863f8b8835529e03f10d30f9b8e510c62b7e32c8ed638c6bc542e1040f307499a73312c35741c208e2a8967452cdedc84ae3c28dbd42241fd66e82011c67b756a97679a008f0d9c7) else (if page < 25 then 0x8311d3c4bf86eb67599d44ba821208340117b5636b8da4e1f7899f134ad4daf36b92e1603a2144f0de8162a9af61a085036034ffd8e1d9fe70d5d36764022355e82476601a439961f3f939618065c9c8c72d40677dc87666998415115405b2c2449d02aca5b01103fc0234d7412712c6 else 0x4f8d54f43a8194373d0b92a2cff73fe1f3359b5ff26b615b535fa34668aa21537bcb4f2c9dbaf080a4aa59f16805f9d6a536c564a0935da58d09399592d67d59e0f9a52357af1d693a929f1fb309b421c232d68c4ac9da00acd3cd8350d6c2484f980d9c1d76b883457f81e1e5381b61)) else (if page < 28 then (if page < 27 then 0x340168166fd7ee69fda7c69e9aeb6baa07382fdfe7896e0f264bdaf75f59af564c244f7bf1ffc00c64f98af5aff92220f48a620fc750627f89f9a79857dda36b364637d9e46f67819df938e4648336470926e4ab881e2787fa60c792124e2999587e3435d31689638d8bcc81d1ae0ebb else 0x6985fdd6a61b746924f1f6c9da4a6ad5a708b01b0065ad3d169b20c37f11f908aee3b2535db490d09c856d95db369fa0ed83be3bf19162e602251a61bb896b655da8d6b71ab37705e428bea29a69d1ad95f523718dc9afc6bc1aef904a0e48a324438a263bd5f5d7f16b21fea68ada7d) else (if page < 29 then 0x5f55e856ac16866cc9e4888e1b0a5f3e2365f7d7e050a57de6ba580c771e32b70aa3453555f84621d1c4662a64817e0a3d991d12e259d0d38ed910f6908aef5a75bac4dee3b14b3567a4b38e7a0899dc36d1de28774c4577c257bc6b5dada50758077d59dab760d68383752986cd5b34 else 0x26685f257f55fe179269a12d06964d7255c9490018d5783031b8314957fa6e017f78a21eda79b0c1680d134680cde455a5824b088821a7b157d8)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1b791109bc92f05a663d95a0d5ea613d7698f2d85a6f0435a0e956b7024a2896171700501d5f7577436f01ed81c711c474085c5109bc96bd61218278c564399bc9eca85f5b635ad868e611cb4d3db22b461562b33f9c4675a0244100052fb6141bcf85492ec0f34db24b5d6bf61c581b else (if page < 2 then 0x4c144b76026f29bca6f29bc8d60695c74f1c89b6a371d67f7d396c9331008133140c9616cf955ae86ea2f966f2619d2f3020117b5b3e3868f990989bc96c216c1d0c9bca6f29bca0059bca3139bc82879bca6f29bca6f23ebcda88c62008455c4338da9826604243b106d2ee60d9f4d else 0x9bca6f29bca6f26b7a6f29bc98339bca6f29bca6f29bca6f29bc8d1561795e84bf113f8d596e96d618319bc9c1b5b14ff0094969b857a6f29bca6f25b116b861966f25b19a9d7200d8a02516fe6b283d99bc96ed577df4f7a5d8495af8e5211e4db59bca6f257e16a8108184d5a722b5)) else (if page < 5 then (if page < 4 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bc8d949bc95d39bca6f29bca6f29bca6f250426f29bc9e299bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bc9ae39bc9b189bca6f29bca6f29bca6f29bca6f29bc98589bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2) else (if page < 6 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f25b6984e9bca6f29bca6f29bca6f29bc94429bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bc97fc9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2) else (if page < 10 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bc8f669bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca2729bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2)) else (if page < 13 then (if page < 12 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca1de9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2) else (if page < 14 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bc8fb49bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bc98599bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bc98169bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bc95e39bca6f26b1e6f29bca6f29bca6f29bca6f29bc9b389bca6f29bca6f29bc9bef)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bc9b269bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else (if page < 17 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bc9b089bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f252566f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2)) else (if page < 20 then (if page < 19 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2) else (if page < 21 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2) else (if page < 25 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2)) else (if page < 28 then (if page < 27 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2) else (if page < 29 then 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2 else 0x9bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f29bca6f2)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x13b08cce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4dc23f3708ccdc2233605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d2f096cbc23f2f08ecbc2332f088ef01780ac04f2d094cb423f2d08ecb4223ac07602f015eb01680ac017ac07602d015f602d015802f580bc05a02bbc05a02b005f602f01680ae5211f94846652111d202901380277017809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809e3e11d8f84663e1118e84663a111b603b00e806ed807c03a01bec03e01d00dfc03a01b005c642235c06e01f00bee01f00b801eb807c032017dc03e01900bfc032017003de01f008803e8813402200d9a02d00e8036680b402200d9a01d0088036d00e804401b6807401a00b9202900c8026480a4022009920190088026900c804401348044012007,0xaa10a8b0a2709c3095f09490933091d08b9085507f107db07c507af079907830755073f0729071306fd06cf06a106730646061805eb05be05a80592057c054e052104f304c60498046b043e0428041203fc03e603d003a203740347031b030502d702aa027c024f022301f601c8019a016c013e011100e400b60088005a002d0000) else (if page < 2 then (0x71036813405bf40e206d016f103681ac05bc40da06b026f90348124053e40e2069014f903881a4093a40ce049014f9034819c053c40d2067014f903881a40cf610a0ff030817c03ffc0c205f02bfd02e813403bf40c205d00ee102e813403b840ba05b026f90308164033840b204900cf10288124023c40c2051024f10288134023840a204d008f1030814409b740a204d022d1026812c08b640a2049004d90248114013a40b2049022d10248114013a40a2049022d9028812408b44092047022e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c00418208102080e70410204101ee0820408203fc102080fc0738204101f80f7f810407e01ffe04101f80bff810407e037fe04101f80ee080fc07601f8203f01d80de761379d84be7612d9d847e7611d,0xa570a2909fb09cd099f09710943091508e708b9088b085d0847081907eb07bd078f07610733070506d706a9067b064d061f05f105c3059505670539050b04dd04af04810453042403f503c603970381036b0355033f0329031302fd02e702d1026d023e020f01e001b101820154012600f800ca009c006e00580042002c00160000) else (0xc10508264123c20c105082770414209d048f0830414209fc1050827c123820a104f82670414209f04edd827413608bbb04f8274137b209904a82266412e095044eb82dc12e087d705b827c12fae0b704c825f5c132097043db826412e087b704f826412fa20a104882274412208d044e8833c12208fcf057824411f9a0ad04e8236b413a091046ce824411a08ba904c822410f32091044821e040e2061020c081e40c20418103c81c40830207d0308106040fa079020c081fc0c20418103f81c40830207f03c8106040fe07d020dfc2e37f0a0dfc253fc0f606f02fdf42e37d0a0df425bfc0f605b01dff03d81ac077fc0fa07b01dde42e3790a0c081e40d2059f20770348166ee16ffe07702b80dfc81dc0ae037f207703380dff81e40ee037fe07903b819ee2161b88506e213bb884dee212db884a6e211dfe06f03380bff81bc0d602f,0xa2409f509c6099709680939090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a05eb05bc058d055e052f050004d104a204730444041503e603b703a1038b037503470331031b030502d702a9027b0265024f022001f201dc01ae01800152012400f600e000ca00b4009e00880072005c002e0000))) else (if page < 5 then (if page < 4 then (0x1aa0cd0628117541920c5022c001820be05e02e01600a0808304142041c105882840830106082e4083820b90508107041720b1020c041820bd020e082f414204180830417e041c105f8284083820bf05881070417e0b9020e082fc17a041ff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16f7c0bc05d82c815409a01d7d02f81780bb05902a8075f60bf05d82cefc1760b3055fb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02f81700b7053025806dee0b7053825fdc16e0b304bfb82dc1660a7f705f82dc1677e0b7059825fc41820b1048f883041620a9c105882a4123e20c105882b7041620ad048f883041620afc105882bc123820b105782b7bc15e0ab053df82bc1560a7ed056829411b5a0ab0528237ac15e0ab045f582ec15e0abbb05782ac117d60bb05682afac15e0ad055d782b415608ba90538294113ce0af053821f9c16e0af053db82bc14e087b7054829c10fce0af054829f841820a1048f08304142099,0xcfd0cce0c9f0c480c180be90bb90b8a0b5b0b2b0afc0acc0a9d0a6e0a3f0a1009e109b209830954092508f608c708980869081307bd078e075f070906b3065d060705b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3fc1c20df067fe837419a09dfd070837413bc20dd0668277f41c20dd066fe83741b609dfd06e836c19bc20dd06d8277f41c20dd06dfc8364192099f90708364133c20d90648267e41c20d9064fc83641ae099d906b8324133c20d906b8267e41c20d906bf083641ae0c9f10708344193e20d10668247841a20cd048f883841a20cdf1068833c123c20d10678247c41c20d1067e8833c192091f1068833c193a20cf0668247841a20cf066f703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e02777834419e08fef068833c18fbe0d1067831fb41ba0cd062e8833418a08ded068833418bba0d10668317341960c5046f683341960c5dd066832c18bd60db067832fac19e0cd065ed833c19a0cbe906c832418ba20c90628227a41a20c9062ec83441920c5c90638314113d20c90638317641920c7062e8832418e0c5e7067831c10fae0cf063821f9c1920c7043f3833c1920c7d7067832418fca0c504281175418a085022f2835418a045,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757070106ab065505ff05a90553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0xa9014d3809e9404b3e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261400b0107883841830107c83c41830107e83841830107e83e41830107f83841830107f83f4183fe0fb06f82fffc1f60ef05fff83ec1ee0bfff07d83dc1bffe0fb07b83bff41f60f506eff83ec1b60bbff07d83ac1b7fa0fb06d82eff41f60eb05dfe83ec1d60dbff07e83ec177fe0fd07d836ffc1fa0fb075fc83dc1d20d9ff07b835c16ffe0f707382dffc1ee0e706bfc83dc1ce0b7f907b839c1afe20e906882c7c41da0d1058f883bc1d20d1ff077833c15ffe0f107782bffc1e20ef067fe83b419a0adf1076833415bfa0f107682b7f41e20ed066f883b41d60adfd07883b41d7e20e906482a7e41e20e9054fc83c41d20c9f1074839c153e20e90738327e41e20e9073f083641a20a1e106e8344143c20dd06c8287841ba0d9068ff837c19e09f,0xa400a2b0a160a0109ec09d709c209ad09980983096e09590944092f091a090508d508a508750845081507e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3f81c009803f0180031fc0ce04c01f809c018fc06702600f804e00c7f032013007e0240063f019009803e0120031f00c804c01e0090018ce05b026009c03600c67027013004e00e0063f81f807e03e004ff81f007e03c004ff81e007e038004fe01c0078030004fc019c070027004ff81f809003f01f0021fc0f804801f80f0010fc07c02400f80780087f03c012007e0380043e01e009003c01c0021fc0e004801f80c0010fc07002400f80600087c03801200780300043c01c00900380180021fc0ce04801f809c010fc06702400f804e0087c03381200780270043c019c0900380138021c00ce048018009c010ce066024009c04c0087f032012007e0240043e019009003c01200219c0c80480138090010ce05d024009c03a0086702a012004e01400438a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e68137240937e03fb3019d780beb405b5602b,0xbb60b6d0b240adb0a920a490a0009b7096e093208f608ba087e084207f907b00767071e06d5068c064305fa05b10568051f04d6048d044403fb03b20369032002d7028e02780262024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1fc0f805401f80f0028fc07c02a00f80780147f03c015007e03800a3e01e00a803c01c0051fc0e005401f80c0028fc07002a00f80600147c038015007803000a3f819c0a803f0138051f80ce05401f009c028f806702a00f004e0146702a00e604e01478033815007002700a38019c0a803001380519c0cc0540138098028fe06402a00fc0480147e032015007c02400a3e01900a803c01200519c0ba0540138074028ce05b02a009c0360146702b015004e01600a3301580a802600b0051fc0fc03f01f0047fc0f803f01e0047fc0f003f01c0047f00e003c0180047f80ce03e0138047e00ce0380138047fc0fc04f01f80f801efe07c02780fc07800f7f03c013c07e038007be01e009e03c01c003dfc0e004f01f80c001efc07002780f806000f7c038013c078030007bf819c09e03f013803df80ce04f01f009c01ef806702780f004e00f78033813c070027007be019809e03c013003dfc0c804f01f809001ef806402780f004800f6702e813c04e01d007b3017409e02600e803d900ba04f012007401efe05b02780fc03600f6702d813c04e01b007bf81f809c03f01f0039fc0f804e01f80f001cfc07c02700f807800e7f03c013807e0380073e01e009c03c01c0039e00e004e01c00c001cfe06702700fc04e00e7e033813807c0270073e019c09c03c0138039fc0cc04e01f809801cfe06402700fc04800e66032013804c02400732017409c02400e8039fc0fc04c01f80f8018fe07c02600fc07800c7e03e013007c03c0063f81e009803f01c0031f00f004c01e00e0018,0x11e5119c1153110a10c11078102f0fe60f9d0f540f0b0ecf0e860e3d0df40dab0d620d190cd00c870c3e0bf50bb90b7d0b410b050ac90a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x7f038019807e0300133e01c00cc03c0180099fc0ce06601f809c04cfc06703300f804e0267c03381980780270133c019c0cc0380138099c00ce066018009c04cfe07e03200fc07c0247f03e019007e03c0123f01f00c803e01e0091fc0e006401f80c0048fe06703200fc04e0247e033819007c0270123e019c0c803c0138091e00ce06401c009c048e006703200c004e0247f033019007e0260123e01980c803c0130091e00cc06401c0098048ce066032009c04c0247c033817407802700ebc019c0ba0380138075c00ce05d018009c03ace06602e809c04c01d67032017404e02400ebf019c0b603e013806df00ce05b01e009c036f006702d80e004e01b67033016c04e02600db2016c07302400dbc01900b6038012006d9c0c805b0138090036cc06402d809804801b6702e816c04e01d00dbf81f80ae03f01f005dfc0f805701f80f002ef807802b80f00700177f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ece06402b809c0480177f03f015807e03e00b3f81f00ac03f01e0059f80f805601f00f002cfe07802b00fc0700167c03c015807803800b3f81c00ac03f0180059f80e005601f00c002cf807002b00f006001678038015807003000b3f819c0ac03f0138059f80ce05601f009c02cf806702b00f004e01678033815807002700b38019c0ac0300138059f00cc05601e009802cce06602b009c04c0167f032015807e02400b3c01900ac0380120059980c8056013009002cce05d02b009c03a0166602e815804c01d00b33816c0ac02700d8059fc0fc05401f80f8028,0x123311ea11a11158110f10c6107d10340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 10 then (0xca045012ed0328117d817c0b77c0ba05bbe05700bdd02a8116c815408bcc0b7cc0aff408203d8203d00ec101e80b6080f4077e40820398203900cc101c80a6080e406fd407be8097a80e7900af2025f4073d4067980573012fa033e4067d80dc0674809400b680a404bd00c8056700b801e7004801e2803400b14012005e8072de2c703dd86d9fe07e03c00fc07c0387f03e01e007e03c01c3f01f00f003e01e00e1fc0fc07001f80f8060fe07c03800fc0780307f03800fc0730307e03800f80730307c03800f00730307f03c01c007e0380183e01e00e003c01c00c1fc0fc06701f80f804efe07c03380fc0780277e03e019c07c03c013bf81e00ce03f01c009df00f006701e00e004ef006701cc0e004efe07003380fc0600277e038019c07c030013be01c00ce03c018009dc00ce039818009de00e006701c00c004efe07c03300fc0780267e03e019807c03c0133f81e00cc03f01c0099f00f006601e00e004c,0xb140af30ad20ab10a900a6f0a4e0a2d0a190a0509e409c309a209810960093f091e08fd08e908d608c208af089c088908750862084f083c0829080907e907c907aa078a076a07490728071006f806e00697064e060505bc0573053704fb04bf0476042d03e4039b0352030902c00284023b01f201a9016d012400db009200490000) else (0x37c1ae097f706f835f641ae097f706c835f641ae0c7df06c835f5418a095f506a8317741aa0c5d906a83176c1afb60d5d706af203501980c80628213f41820bdc105e82770417a0adc105e82efe41820b9c105c8267041720a9c105c82dfd01780b80590290129ea095f5052d28256f414bea0b9b9052fa82cecc12b660a5bb05b82ce74132095cb055822eac13608bcb047822eac11e08b9b047822f2c11a08bab046822e6c11a08b8f046822f1c14e087a704b821e9c11e08797047821e9c1120878f044821f1414a085c504a82171411a085c504482162c10f1608587042fd03c81d7d81cf781ac057ec0de06bda06b015ef03681af7819c04fbc0d2067,0x7f607d407b20790076e074c072a070806e606c406a2068d06780663061a05f805d605b405920570054e052c050a04c104ac04970482046d04580443042e0419040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a0125011000fb00da00c600a500840063004200210000))) else (if page < 13 then (if page < 12 then (0x2d315ffb483f81f807e03e554043021000c004dc06082741340998003fc1c20dc06783341411c02280f004001d00d0016000e106082f81780b004cd000e206102080f80780290107702ec1600af053023b981ac0c8063821b981c80d606a03301900c7062c001f20e506c03141710007e03841bc0da06c03501a00cce2833019009c04800700213a03d00f807803b015006bf01da0e706602b3b817c0b0057829811dfc0f007783a81cc0cee2839419bc50728326000f907b03c41ca0b8f507402c01520a6e28334193e80c105d82dc148094b801e40e206e03401840a0030b002000c205e02e01400412e03700f806002f015009ac007903881840bc0580280082fc08003f81e80ec05e01f5c010007103601a00a0030de05f028013e09a04b7083781b80d806803078a04d024fe83e41ebd60cb055fd83ac157f60eb065fd83bc1d7da0eb055f683ac197f60ed075f783b41d7ce0c7053fb839c14fde0e7053fb83bc1cfd20e7053f4839c18fee0e9073f783a41cfca0c5052fa839418bda0e5062f4839418bd60e7eb072f383976c19609bfb06d832fec1ba0dbdd06d832f7c1ba0dbf706b825fdc1ae0c7,0xd620d4a0d0b0ccc0c900c390be20b8b0b270ade0aa20a3f09f50984092d08d6089a0851080807e507c20778073c071906d0066c061505be055a050304ac0463041a03f703d503b30391036f034d032b030902e702c502a30281025f023d021b01f901d701b501930171014f012d0118010300ee00cc00aa00880066004400220000) else (0x3b817c0af055029811d9809c0480234114084aa800a00300133c17c0b005782a814d780b005682a814808cf107603a01c20d006082c3b5840418207c03c5c010007103701ac09a030008dc010007103701a009a030be02000fa0740360170079d58e0606a0330193ab1c5c1ca07103780bebc07e030017c0ba0560275f810007f03981b807d8209d04d0264119bb0d5ff20f107703b01a00b0b805802a414808f043f503681980cb0457f03e01ee0e606b57c0e405a02b01500252701100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306da35783581a805602a6d836183580adac0d0e0ce0275a82bf8270039d00e2a0ea07301a80cdcb0e2e0e603372c38183900c9c58dda0e403270236c83680b5bb0d860da02d6da35883500a9b60d5e0d402a6b03438330099d58e820f003874038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28138081c5060013bb583f80fddac1f807ce7c717e286ede046dbd60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9,0xd060cbd0c740c420bf90bb00b5a0b1b0ab70a600a0909ca097e092708dd08a10889084007f707bb077f073506eb06b906870655062305f105bf05730541050f04dd0491045f042d03fb03c9039703650333030102cf029d025e022c01ed01c801a50182015d01380120010800f000d800c000a80090007800600048003000180000)) else (if page < 14 then (0x5c02c01520a60520223a01700b00548298149f00f007483981c80c8f807803a41c80c80547803a41cc0e406402a3e01d20e60720320151e00e00688338198090f0070034419c0cc06470034419c0cc0640243c01c00d10660320121e00d10670330190090fc07803b41d40e40667e03b41d40e406602b3b01780b00568290119d80bc05682a814808ccc056027012008d0426602b012008d0450213c01da0ea0720330159b00c104e8264111d40ba05602ac115fa0fa07c83701830007e83e81d80dc8003e41d00d506282e38a0c9042d5400f804401e004ed46db06d47007601f00e80640191e01f00dc04001f00d004400f2c02680f006002d01500938a0b701bfe83841bc0dc06803041416c09001b0043f41f40f106e03341830006082f816009d04cd54017807c01e004a001fc0c204101e00e006002f0104001fa0fa07a033418a0bce283e817c0bb05502578a0bb01dde010007d03c81d80d0038eac70303881b40cc045016f5638185c0100071036014008a030017fa837014009d0467702f81600af04d822e000ff07083541a00cf062e402a01300890430213fc1e20e106f037019a0a0ee06782f816e0af0548246000fd07a03c41b80ad9d02e80f403e01d80a8035c5066032013c09c00f00738a0cc06402b815002e0144001e20ee07283141612e01f00dc06002f01500a401d0007883b81d80d0054f140ca04de046b1e4066032018a095f107203501a20cf06282138a0f8066032013007800c7141f80e006603200f8060e283f01f00cc06401f00f1ac09e04c025c10ddc0be05802bc15408e,0x123711ee11a5115c111310ca108110380fef0fa60f5d0f140ecb0e820e390df00da70d5e0d150cd90c9d0c610c240bda0bb70b780b530b090aa50a4e0a2b09d509a6095d091308d40863080c07c2079f074806ef066f063305ea0593054a04f4049e045403fd03a6034f030502a102570234021c01e0018a013300dc008500490000) else (0x4700b803c010007402800c88014006002000880300118a0bc05802b41540858003f41e80eb05d82b6000fd07a03c41d60bb8003e41ec0f406482e2000fd07a037019a0adf606f03601ae0c604b4001c20de06e03401410007083781b80d80686e02f014009d04a0233f81de0ea073033815d0007e83d01d80dc05e57027812008f045021bc01620ae05602a0121d00b80548298148088e805c02c01520a60447402e01600a90520223d81dc0e8073831814d0007c83d81e80d805c5f010007d03d01b00b9fe0fa07b03b81bc0be8003fc1f40f6077037a000ff07d03d81dc0be8003f41f40f407602f2000fd07d03d01b80bcf806c83581a80c804c7c03801b20d606a0323801b20d606a0320131700a004c82581280889401a00600290130023801ba0da06a0330139f80dd06d035019809cbe05802bc1540a60477702c015e0aa053023bb817c0b005782a814d0007883b81d80e80584001e20ee07603a01a1fc0e006f83681ac09e9601b006002d0150032000e106f03701b00a08003841b80d80680283a01b00d00648318111b00b804c8258128088d805c02801320960446802c01400910470222c01400910470230111a00b00500244118088e106f03701b00d00504001c20de06c03401410007883b81d80d00584001e20ee07403401610007c83d01d00d805c6402601200890430213601700a004c82501116e03f01c00de04e0174001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476f02f814009f04d023b2015009004482181098c0a604b0238110087,0x1277122011c91180113610ec10a21058100f0fc50f7b0f320ee90e9f0e560e0d0dc40d7b0d320ce90c9f0c550c0c0bc20b780b2e0ae40a9b0a520a0909c00976092d08e4089b0852080907bf0775072c06e20698064e060505bc0573052a04e10498044f040503bb0371032702de0295024b020101b7016d012400db009200490000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x3301900b605400d8051aa0c505e028013a09aec05782b414809d048f8838418a0c10488217f81f80f80700204083a00b0050026c12208bbc02000f207303400e3401820a904c8244119b00c505c0280132085ee05f02bc1540a90475d828013a094048822e300580208074032008bb01f80f0077033015a4c06601b00b804e006d505b02a0082039fd07c83a01b00c1c104e826412c088fe07c03dc1ac0b6fe07b83981ac0b6b605702a014e086e605702a014e086e605b02a014e086ba05702b015608aea05d02b815608ae605b02b814e086f807b83981ac0b6da05d027013608afe07d83a81b40bada05d027813809bfc07d83a81b40bad605b027812e086d404e026012a084fc07c03d41c80d4c8063829c12f0007f03d01b80bc04101f00f00700300104600d204902280e004001900a5e010007903a017c0ae038ff07083041780b805782463805c01e008003a014005c001fa0f4078837019a0bcbf02000fe07a03b01b807d2e03700f806002f013003ac008003081780b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008bc02000f207403401600717804001e40ec07403400e2fc08003f81d80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e01f00c005e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300110007e83c41dc0cf06682c220050018008002200e0064700b803c0100074034014,0x131612cd1284123b11f211a91160111610cd1084103b0ff20fa80f5e0f140ed80e9c0e600e240de80dac0d700d340cf80cbc0c800c440c080bcc0b900b540b180adc0aa00a7109e70983092c08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 17 then (0xe046af009f0235781cfb51c0f5881680ac054d6207f030817c0a9c08d5e07903081680b3fe0e106e03601a00a0f006002000e80680280110070030011ab81c20d10270133f41c20de06c0340141c20db05d828013a094fd07883841b009d048eae0e282175707140cbbb00b405602a6b106b81680a98d816c0ae01b00bb8a03900c9a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276db06d016b2e02e80758d016c036c680ae01768606401235883581a805602a5fa05602a0058028e2c0e407001900c1a1c19c0cc027013358033819804e0264001fa0f406d82ec13bc08d5e0d702d0152000fd07a03841b60bbd600ce057013805dc509d01e807c03c01d80dc0356c08003f81e80ec06e01f00e006e03201357e06c03141700a004c82500171e01f00dc03e01a00c804401dc506682165804d01e00bc05a02a014e282e014009904b02165007103380dc0600290124001e20ee06803341820ada001f40e204101f00a4041280388194070030014809a3805c01e007c03a0190064a006e03001680a404c00894012407003001480980491002480c004001100700325a04a015006801c00c005ca408c02600b00380100078e812805401a00700300171c02e00ec04001f00e8052fc07f03e81d80bc04101dff83c41c20d50678317e41e20ee07603041530007883b81d00d0056fc83841bc0dc06802832018a0a8048022410dd00b805802a4148087,0x1090106b1046102e0ffc0fbd0f710f280ead0e6e0e250ddc0d930d6e0d490d170ce50ca60c810c5c0c370c120bed0bc80ba30b7e0b590b340b0f0aea0aab0a6c0a2d09ee09af0965092608dc089d083907af074906e506c2066b062205cb0574051d04c6046f041803c1036a031302bc0265020e01b7016e012500db009200490000) else (0x3c81c40d8061028010407c03c0148082e807803b01900bc04001f00b002ee810007a02080ec06e03001500838a0ff074039c17c0b705802a6fc07f03c81c40dc05e01f00dec008003e81840bc0580100077901a80cc02d0128048014006a002000e204101b80b404001fbe02000fe07d03a01340772803c81240600290120022000e106f036019a0c50504b00e206b01d80c005a024bc02000fe07903a01a006fb80d803b01b80bc05a029db05f02f01760b205500ea000e106082f81700ad048f4007001fc0de06403000be5806c02280f006002d002eec2aa015006e01f00d805c0090006082f81700b004e82471a03d817c0b8059025806db80cc05e02b014009d04a0240109b80bc050027413208cdc05001f00c005e026010004401c0088003841820bc05c02c015e09fd620f003876a35781ec0cc06402b01500777004001c40dc0670308124061ac40d40660326b103f817c0a801ff406c01f00ec06002d012007c017d5cd63ac4047ac40277e8ba212805602a006e03001300231a02b8150037013ec02dc140099048821f1a02b815803b015d7e04800435883800c15500520110050026000f907a03c01c80d806402e0151c08d5e07f02f815003fc08d5e07f030817c0a9d58e0607f03881bc0c95500320110050027a01bb40fa06d03300b758197438a04c0246ae0e281300917004001f40e206e02680c002355022005002680c0040019008803b2e03b015203a01700b25806c02680f006002d0120047a01bb4047cf8ddbe00e406002d01640ac054024004aec15a0a004e82501170006102f014009a03c010007402800ced46af03501980c9f80ce03e01a80cc0640277c83c41dc0e8070833c1611802c012407002000c8050023d58e0655409701b80c803e01800bc05a00e002554017804401e004,0x14ae143213c2135212ee128a122611c41160110910b2105b10040fad0f580f020eab0e520dfb0d950d3e0ce50c750c2c0bb00b4c0b270ac10a5d0a2b09ec097d0965094d093508c20883083a07fb07d607b10772070106b50669061d05de05920553052104bd044a03fe039a0375035d02ee02a5022801e90193013d00d9003f0000))) else (if page < 20 then (if page < 19 then (0x25006502280e006002901363405b02b8150027f707382f81600af0476ec03f817c0a801fdd806102f815003fe00b605401c008203980030417c0b80578274123c08d5e16004001fc0c20580280114041b20d705f028013e08efa07403881b80b80500268104061d00e605c02d81600ae05482935416c09802080e7b51abc0fe0710378193b81d60c105f02bc15a08eaa812e03700f805e02d014807c0090007c83d01e00d806403141700a8eac70307303900cc064bc05c01f00f004001f00e806801c00ca082000e206e030817809a0450180083b51abc2e008003f81c409a029008d5409400e0060029013009002200ad00300148098040011007003001155025c06e01f00bc05a0290070012f012804001e40ec06801800a404de807c03b01800b405401f00e8047700f807603001780b404800e0065e02c00f804001f00c805801c0088003c81c40920300148080033fe0f107583781a00c10508107e81d00e206e03081340780308e00f003e01d00a00440173605b0104076037013005ae0080038819c0a002f014ca006e02f01680a40320119601b009a03c01680a4023fc0e003f01a80cc0640304b007802f016809002200b8800bc05a020008802c01128034012406e02f01480478a13603b010407603700b4001fa0dc066032018a09594019c09203001480900331802c00dc04001f00c80535783800fe05f02a007fe41e20ee0708324161c08d5e06102f815003f18030815406e01f00cde00fe07903401840af2803400dc05e02d014ff83c41d80e8070833e3005801b807c03a0198e017008201d00d00679f83f81f807e03e73f07f03c00fc070ba409e048007802174813009000c0042e9027813801e00e5d204e0260038018b4e0fc06401f0091cfc1f80f003e01c38016c08503000db801aa0b603000dbf41f40f1070833758955023c0d402f015007c02000f807401c004,0x159a1543150414bb147c143d13f4139d131d12d41265120211c6117a112410b110400ff40f780efa0e870e140da50d320cc10c520be30b740b110aae0a4c09f5099e094708f00899084307ec0795073e06e70690063905e20596054d050104b7046d042303da03900346030702c80289024a020b01cc018d014e011200d6009a0000) else (0x13605b01d807c03b01c00dc04d8d01820bf01b00ba000e106f03701920c50506ae0e281566c0b603b00f806e02600b6b032e87140cbab838a0e5eac7030b8039010007903881b809a030008eb032e871400bfe0d705f02e016e0b204c80db5416c0ae02080ffe817c0bb0550268075fe0fd07a03701820bbd6065d0e28216e816c0ae02080fef008003e81e40d005801c68833418a0bc05802b4149a20c906282e01600a90524001fa0ec07583701600ad0524001840bc04d01e0074032011fe07d83bc1b40ba8003f41e80f1068833418a0bc96014409a04501e00c005a0298e017004001d00d0032000fd07603901980c806282f010940040018408203e01c00c003b0007e83e81d80e1066e8706701fc0de064017e4030413e09104781300830007c83a01b00c105802b81520a0020ff83f41820be05c02c01419701740ae05600afc8124082030014809003a019f9078830417c0bc05c0280123d00c10548290122088d6212e03d81dc0dc06401f00c005e00ed6207f037819005f8d82e00c1057023010007103701a00a0041d601c5042819757071400b0007f03e41e80e807303801ac0c806282db58197438a0d59d02e80de06b01f00f0076032bc05802080f803e01d00c805801d0007c83d01ce0c705c4600b00490208074032011e284001f20f006a82e0151cf8e2a13a09b02e816c06f01f00f007603801bc001820be05c02b413e091ee07303781ac0d0067832819004e9401bc0ce03801800a40492c03600f006002d0148032fe08003881b80c205e0268114060020e8070235785f810007f03701900bc05401f00eee008003881940a00450185c0100071037019408a030b002000c205e02a81140417e8ba20ec06082a805802880034010407c03c01800a404c0200046803141600910470216fe08003881b80c205e0248114060020b002000c20550280114041d001c007103781900c002fd0e0ce03f81c40de064,0x161515b11572151b14f6149f146d144813bb1389132612ea12a11258122611ea1193113d10e7108310200fe40f800f1c0ed20e610dfd0db30d670d110c930c3d0bfe0b9c0b390af00a700a3109a40972094d08c20890082c07bd0773071c06c5062b05d40564050d04b60438039e034702f00299024001c3017a00fc00a5004c0000)) else (if page < 21 then (0x10007f03e41e80e807302e016ddac1fc0fc04081072e04e817407301f00f003e01df9078835418a0c105c02a70416c0b005702a410b55008a01d008803400d1802480dc04001f00c8052000ff07d03d81d60c1057c001fa0f407583701790007e83e81d60e1066c40092041016807402200ee806082dc15e0a90524001fe0fa077037816f2c03600f005a02a0120047fc1c20d8068033c1820a096010405a02a01480740230007e83d01d60cb05e7b02f816e0a604b00db58197438a0e58e017008202000e8050019ac41f006102d01640a9e40c205e02c014008203e01e00c00410007c83941ae0c505c7141aa0c1056028013a090a001e40c204101f00f0060020d806082dc13e09904a5d0080030417c0b805680700217401b80c104600700318d016c09e02080fee80240021740130018aaa0fe07001f80c174013c01eba009c00e5d02d3808ae916a40450007c83c41d00d806802e0161c507e033019009c02080f7fc1fa0f407083701777e02500a804c02400f2071018009b841aa0c104ffc83841820be05e02c0141f00f007203201700b00548290111abc38a0f806603200fe07803881bee8027012008002080f805a01a00cff03e01ee0d605f02c015e08ed8060828013209604a7883841820bb054827f8a0fe067033019007e0277f83841bc0d50608282000fd07c83d81b00b8cb812e05d02b815806e01f00c001d7004001e40e206e02800c005310030813406002d010004401dfc0fb075037c1751e02f00f804001f009e8030412208e04602225807d03580bc05a0298003c41dc0ec06483141610007d03d01e40ec06c03400f0071ab838a0d5e284d80be05702080ec06fac0cba1c50660322000f1072834018a0b0,0x13b51351131212ac1256120d11c1116a111310c9107f10280fdf0f950f3e0ee80e910e470dfe0dcc0d750d290cad0c630c0c0ba80b5f0af90aad0a6e0a490a2409e509c0099b0976095108ed0896084d07da07ab075506e5067205ff059c0553050a04b3046a042003ad034902e502a9025f021601cc0175010500e00089004a0000) else (0x7e838413a09a04cde0100079033816004fee0b6054029c10d600a003801800800320140088038011780ba05802b815a0a4046022be41e20e906a033018a0848003e41e80f106482676107141a974023809e04e02600b804101df141fe0f902774839c1bc0d0067832809dd00dda07103501a40537e8ba20ac0540097fc19e0be05802bc154091f00700338190090028813b1a02e816c09e02080ec06002d015009004001d0064001fa0f907583701798a0bc05d028013c09d04a0216000d906b03501900c105f02e016009dd906b03501900c105082472e871419c0cc064013b8a0ce066032013004e00c6d82f014009d04a0233fc1ac0c105f825c10dc5067033019009c02700738a0f0067033019007002771419c0cc06402b009c02ce006f83641a80c804c6362e884a016c0a803400c005e024cb863409602e815c0ac0360104078024c6812e06082ec13409601f00e806c030017803b7817c0a004f826810fc507f033814207e0274400a004902080a40400110077141fc0ce03f013800bda8d5e07203881b40cc02dfd07c82ec1700b20520252c007d03081780b004100eca006e02f0148090022008e283381620a19601c409a03c01680a4023ac40e206a0348114053d80c105802b41540a48003881b80d004d01c00c00520260127283141780b005682aafc07f03d01e40ec06e02080fa3806102d80ec04001d0066801c00c0052024010004401c00c00470235784780c205401f00ec03e01d00b7e83e41ec0e8060c001c40dc06802800e006002901300923804d01d808003a01a00cf141f20f107603901a00cf0580106000fd072837018a0bce060f00387e83c41dc0e806802c35883581a807902c8127fc1fa0f106e0334177ac42c00f804001840bc05a02800838a04d002d04100079038819c06e030014f0303901a80cc06488014009a030016808002200ee406282b01500a5,0x159f1563151914dd146113fe13a8135e133912d312a3124d120111c2116c1116106f10250fc20f440eee0ea20e4b0e020db90d620d0b0cb40c6b0bf80b780ade0a950a4b09e7099d094408ee08970840081007b9076d072406a7065e05fa05a3052704a7046b03ee0397032602dc02b7026e022201d90166014300df00a0003c0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x66032017406501d73f07c03c00f0070aaa0f007001c00c15541fc0c803f01235783800e6060fb07b83bc1c9ec0be05b829813e08701b73f07f03f0102079020f6907e03e0102061020ff835819e0be05b027c13408e0434001840bc05c028008003a01a0067703a81600af056029811c08afd07c83d81e20a9f106782bc12208c0445e025008003c819c06e030014dd82bc15a0a404882172e04d81740b605702a007c03800b7f83f41c20de06803341410007883b01a00cf06082bf2e02e816c0ae05602a007c03800b00335418a0bc0500274119dac1f20c105f02c014007c8003e41e00d50500264123ac0c505c02d814009e04c82175885f82f80f004001fc0fa06601f00ef2e87141fc0cc06402100e206fd506282e01520a004c8247901980c806282e014009904402135885801f008003081780a002000ef7033c17c0b00578298109740b604f01fc08203fe406a033c18a0b00548280122084ed45550e283574019e0c5058028012208cfb06f83581a9dc0d005f02c015e0a004882133c19a0b00568280122084ee06f033c1940c6048821009de00ae04801c003e00f0027e03e41e00c102080c00415541f80e003e0182e8030414201c00c5d0060828403c018f907883841a80cf06482835815541fc0ce03f013abc13e08f0426a033c1820be04f82581235a091046821b1415209104502273c13e08f04267824411e084afc5550096782bc11e084af048823c109140860426b10bf02000fe06e03201780a803e01be5f06081078a0f605f02e016e0b20536b10bf02000fe07d03701900bc05401f7e83e41a20c906283075885f81a808003f81e40dc06402f015007ddac1fa0f606081c40d2049fd07c83c41c20d4066032418a0c10424001fe0f607703581a80be,0x143713fb13bc137d133e130c12dd1287123b11ef117f110f10ac107010270fc30f7a0f070eb10e5a0dda0d910d380ce10c7e0bfe0b980b420ad20a5f0a0909c00950091e08c80899083607e0077d072706d106920653061405be0572054304ed04be04820453042403ff03d003a1037f02ff02da0283020301ba012d00d400570000) else (0x4001fe0fc07d83841b00d406783301938d02740ba05702b00fe07d01f00ec06500071037014009a04101f00e005a0208003881b80c204902080f80780290106e02800f807602f016808003a01100777039c1bc0d7068033c1980c60277903881b80c205e02801240600208003b81c20db067832418a0a00275f40fa07903881b80d804902280e250118028812408a03001480800330006102f017009a03000e804401d2808c00dc060029013007c032011b0050024810406002d00e8064023f00e106f036c1a00cd064030413100071034013407803001680a40237407f03e810407603701800a80417408003d010407603701780b404155028206801d80e006e02d01480474014006002901200800320110077002d014809804001d00880380110007903881940a003c01800b40557e04001fc0f205e02d80ec06fdc0de05f02c015e0a004f82126e03701800a404c01f00c8046000ff07e83b81c80de05f02df701780a404001f00c80440195008003c81240600290100066800c005a01d00d006402200ef807802000f807402600e0064d816c07f03c80f80760370134001fe0fd07703901bc0d405f5c00f207103701400820298e01840aa03c0100074035fc0fd07c83701b40c105d4001fa0f907783901920c18003fc1fa0e406a033c17de20cf06082f815e0aa0425e010007f03c81840aa03788014008202d00e804401d2803c819c06002f0148092000fd076037014009d0466f02ec16e0a004f82381097c03e81d00e204d02080762005002080a40320110064b00fa07101e00b40540298003f81c20d5062828013d28038812406002d0148067f419a0c105682740f8041ce066032017404e01d7c83841bc0c90608247b01760b005782b4149fe0fd07a03b01b60c1fd07c83ac1c20cd05e5d02d813c04101f80de5004901b80bc05a029fe07e03e0102071020c001fa0f4078833413babc1f8071036819805bfa0e106f0324182091fa06082ec16e0aa020ed830416e09f04c823b9f83f81f007e03c7e83e41d60dc060d5507c03c00f0070,0x178b170d168d16101593151714a7143813c7135612e5127512041195112510b510450fd50f620ef30e850e150db10d4e0cea0c860c250bc20b600aff0a9b0a3709e00989093308dc0885082f07d80781072a06d3067d062605cf0578052104ca0474042b03e203990350030702be0274022b01e10195014c010300ba007b003f0000)) else (if page < 25 then (0x2000ff07e83b81c80e1060827f9418a0bc05802b4119d58e0617004001fc0f2071036014006100071037014009a03c01800b4048011ed46ed07801c3b51abc1e0070b8033815009003e81e40e206e02680c23003801b808003e01900a0022e815502200c1050814006002d0088023d81b40cc06401100480140060024001fa0f107703901920c50580246000fd07d039418a0bc8003f41f40d506282f358197438a16004001e40c205e02d81400410007f83c41c80e106403141820b00500260123ca0c505e02e0164094cba5f8066032015009e04c01e40e206e02080f8078030ed60f907803941a80c5060827408203001076b07c83d01e00ec07003501980c104e0104060020b801e40e206e0308124061ac038a0e5067013bb01ca0bc05d02c015c0ad8003fc1f00f407603a81d00e606f03681a80cc064030417c0bc05c02dc1600ae053829014208401b4001ba0da06a03301820be05c02c0142091cba1c507281579019e0be05b82c015e0848e017009a03b010007c03a011ba409c04c024002a010cba1c5072833809d8d01820b204b00d805c0288003fc1dc0e406f035019e0c705f76b08003b81c80de06a02f80fc078e805802a414c088ec05802b415408cbe05d02ac14009f04e025811d74023009c04c00e004001600465e05d02b008203dcbc5d10e282e816c0ae05602a00f403e01e0068011f00c805401c40d2067c8054029c13008904276a3a09abf8a0e706b82e016e0b2053025b8b1ac0cba1c50727e83e41ec0f007783141820b805465d0e283c00e006a0337503841bc0d406803301960c80500260115c20de05f027c13a08e045d5408f0178076037010007c01c004e284001f00e106a034019a0c104e82635707140c2051008f2035019e0cd064031c18a0b0050024411c0848f044018209d04c817807c030010007c02200ec680ba05601b807c03b01900c005e01a00755402f017007c03c00f807403200e0060012740ee07603ac1940ba01f00f007603700d63405b02b015004902280f8076030017803aaa04440dc05e01f00c005e02000f80640096c08002080f807803701900c004c01f00cd5403701a007c03801780b405200e0040012a00d005802800c005202000c804401d5500a003c01c00c003e01d00c80440090006102f013408a04101f00b4052020c680b605602a00d003b01c00c005e00ecb80ba05702b013c09c04801e8082030,0x1b721b0e1ac51a4519c81996196418e6188218021793172216d8168e160115691520146c13df133812e112a2124c110b1080104e0ff80f940f480f090eb00e3f0dcc0d900d540cf10c8b0c4c0ba50b5c0b130aee0a8a0a4b09db098f090508af083c07be077f06e8065005c3053604ab041e03910307027a01fd017d010000800000) else (0x7141ae0be05c02dc1640a601b5f010007d03d01e409a03cbf45d109602b015004d01e00c005510028013406002d010004400f0007903b01d00c205e02c0134070020bc01fc0f207101e80dc053c08d5e16004001fc0c205002680800337e8ba20c105880b00517e01820b101600a36018209d04c825bf01f00e004081c4083b40d90648267fc1a80cf05b828013e084cbc63605d02b813c04101fe5e31b17e41740b604001e80820300150083fc1fa0f40760304177a00cf058028013a0910430213f41d80e505d02c015c0adba014106f035019e0cc06402f81740ae050027c11c08403d01040417401a80cf05f028010801e00e5d005f028012c08e01d8074037a20c5056027011a08788014006002d01000740220088003e41ec0e806c6ed07c03c01c0081020f3f07e03e01e0081020f703901ba0d4067833418a08e0276082b41520418083e41e00c102080c0041c507f03e01e00ce050820409c041ba009e04e026010004101f00e006e0300100023fc1a80c1050027c13408e8003fc1fa0ee07203841a80c105dff03e01e00b604081f8082036f007003381820810270107b51bb41e00e00408107e01e00e004081fc0833607c033816c09e04c01fc09c04101f00ec06e026f805b0260082039f00700338198090028813b8019c0cc038814409c011e283f81c00ce06602d80be04e01b7c038019c0b602f014009c04101f00f006c0300100066000c105d82e016009f04cdd004f0270120080028010407c03801800bc0117402300bc050026813008c01c008003201600465e2fc82e816c08002080f8070030013008002de00ee06783301940c8063030412008e020dd004f027013008002e010407c03c01d80c3841820b704f826411d74025c11001f00c005e02000c804802200e006002bfc1b00d705f02e016e09904400dbfc1c20c105e02ec1700b00505b02000f2076034010407c03c01b80c004c020ba009e04c00dc02f97826c0ba05b027813007601f00e006e026ba040010407c03c01d80c005402000f807402800ccb80ba057027813809804800f00600200060023901980c806282f01700b20520212800f806002f01500980400110070032000f907b0354170099e1064826412c091fa06082ec1640af05500ebc418a0c105b02b8152085,0x1a0f19ab195418e1187d180017a9172916dd169e1662161915ea1594153b14ae1465140213ac12d1126b120511bc1158111b10cf108310130fe40f8d0f1c0e820e2c0dbb0d580d020cb60c6d0bc80b8c0b360ae00a6f09be096708cd08330799070f068206390592052204bf042803e9035c02b8021e01ae013200e800ac00560000))) else (if page < 28 then (if page < 27 then (0xba00ff06f835003dcfc1fc0fc0780204083da0e2a0f003901c3b81c80de06a034019e0c9047013bb81c80be05d82c015e08e0427703901820be05782b411c084ee072030417c0af0548238109c80cf06082f815e0a904272033c1820be05782a41090007083781b00d60608277e41c20d4068033418209f8003841a80cf0648304133c5067833417c0b705802be000f9070833c19a0a0f907083341820b0050027813a09103072033c17c0bb05802bc109c80de068033c19a0be05802bc10804ee4067830417c0af0568213e41c20de0668304122060e106e835819bf20da06a02dc14009904a7c83681b2099d5e07203501980c80220050018009f20f107503a6e816c0b38003c41d00d40678314160084ff070837c1a90007c83841bc0d00668282000f907883b81c80d006682c38a0f107083701b00d40680282000f1072034019a0c10568233fc1de0e4057f883bc1c80afee07202f81600af0548238109d58e5a0f607703a81d00e4063029b5019e0be050027c13408ed4067830417c09f04e8213841be0d4067ef83741a8097f1077839019fd5c0e5da8e82072ff07883bc1c9fe0df06a033ffc1be0d404fff83bc1c80cffd07083741adf20e106d0367bc1d20e4055f7839019e0af8003841a80cf0668304133be0d4067827f681ac0d4ea0730393b41cff5883fc1b00d4067831816e09602b01535885800f207103081600a8050010007fb01820b00568290119a00cf06403141820b005402441180860424001fe0fa077035019e0befd07c83c41da0e807202df76004e5c03e01800bc04601f008ca00f207101c00c0052023,0x1288124911fd11be114e10eb108810250fcf0f790f220ecc0e750e1e0dd40d570d010c840c2e0bd80ba90b530b240ab10a820a6009fc09cd0976091208ae084a081b07ec0789071606c0066a063b060c05dd05c505a005710542051304e404b504860457042803d103a20380035e034602c6024601fd0173011c00c600ae00570000) else (0x1a00b005002741320910470213e41ca0e10628304170099f807283801a80c8062830416c0a004e8264122084e105c02d814009e04c8250110086cc05802b014009c04c824411c08a04276a35783c010006e035014007003001480980498a0b0050024411c085ff07c03841bc0c105f02e814009f04e0238114084e407083501a20c50488213fc1a80c105f028013e09d0470212000f906c035c1740b8059c001f20f606c03501a20cc06282e010997438a085032e362fc82f81700b2053025806dbc0d405f028013e0990470213841be0c104fc001c20de06e035c140099e283501820bb05b828013a099f407203501980c806282f01700b2fd07d03d01e20e606283072f18d41f40bc05902a813403af906c0314140099042c4005e029010006402200e0066082e816e0b005782b014c08e0457141f80f806a02f01700b2042c001e20e406803041600af04f823bc41c80be05b82c015e08e0427e83c41c20de06b83241410007c83c41c20de0648283f41f40f90708358183c507c0380182078030013805e01f00c8046000ff072035019e0c105bd540e280f807603801b80c005e02d010007c02c0110026b10b802000f207103701900a0030016cb00e204d01e00c005a024008dd006f03601820be05b8078031ac41fc0710378193301900c506082f01640ad05002641280900427703501a00cf05f028013e084e406f035019e0ca064031818a0af0488213fc1c80be05802bc15408efd07c8384140099048c001fa0f906f83501780b88003fc1e20e80680334161bc0d405f02ec14009f04702135019e0be05d828013e084ff072035019e0c9048821009d0007e83d01be0d906a02f2000fd07b83d01be0d405e4001f20f106a033c1920c50580212000f107703501a00c506082a41090007883901a80cf06283041520848003f01c20de06d03501a00cc064c001fa0e106a033c1920c50507d83c41d80e407083401820b0fd07c83841bc0da0678337e41e20ee072034019a0c10587e83e41c20df06a0306aa03901bc0d4068033c18a0af042013bb81c80de06a034019e0cd047013b5019e0be050027c132084f9070834019a0c104ceb02e014009f04d826412c08604277039017c0b705802bc11c084,0x1971190e18b8181417a41727168d164415a0154a14da1483140513d3136d130a12db1284122011b0115a10f410ab10470fd70f730f020e9f0e490df20da90d1e0cc70c130b930b2f0ac90a8a09f30990090608b00867081007b907560700069d064605ef057e050d049c042b03c70364030e02ab026201e20172011c00d300630000)) else (if page < 29 then (0x3581974aa81c507703901bc091042013a000f907a03a01a80c80608284123f20f1072032018a0c105802a4122084f1072035019a0c506082c015c0ad04f0244108041f807003501900c5060826412208580030417c0ad04c8246000f1077038419a0c1056f203841a80d106783141090007883b81c80d4067832418a0b0047021009d0007883b819e0cd06082b7b81bc0d006782c015a0a0048823809ddc0cf06483141600a0048823809dc507f03e01e00ee07003541980c805802a414009e04882380e004e01bf703781a00cf06282c01520a0048823809d0007e83c41c80d406603141820b005782a410997438a0d5067013a000ff07e03e01c80be05d02d81600af0474001fe0fc07b03b81d40be05d7383041600af0548290111c507f83f41bc0c105deb1030817c0a801fde05f02dc14009f04d02678103380fe06102f8153b503300e206d03300b75881e40e206a034eb12e815563c03e017808003e013008eb108e01840b203b00e8067b51abcba0555c6c5d106082c405c02cba00c105b825011001e00c6af07c01c40d406903300a7f41f20ec07403241837004001c40d606801800af2015009804b822410974017409c04800f807603001780b404001ad506082c81480a1020e082e816e0b005782b011c08a043e3407203301900c506082f014808401d80cfe41e20e706a8314183f20f006a83041500410187803801aa0c10540204083f20d506082a4082030c10208086d807c03801b80c806002d014809802c008e283901820bb05802bc15a08ed706282e0140099042ea83141780b80500274132091cf06282c0140091047e5c05d02b815806e02680f8078030017806801dbe0db05e028013a094d0e1c506703300d40660276a033c1820b7050027c109a80cf06082ec14009f0426b10b882000fe07903881b80c203e01beb00e283381980c80274001fe0ee06f035017c09b04bef03741b20d405f028013e08e8003901c20de06a034018a0c1058028012208ee506f035019e0c1058828013e0940470210083fe0e106e03501a00c105065d0e2833819007103780bf4019c0c5057028013c091042e703141600ae0500278122085,0x18ba183a17c9174c16a8163815ee1597154114a9145213d51365127f11f5115d111e1093102f0fd90f8f0f500efa0eae0e620e230dfe0da70d4e0d1c0cd00c770c1e0bd50b7e0b350aa80a5f09ef0962091908c3086d082408020778071406cb0668061f0585053c04e3048d043703b7036b030702a4020c0175011f00c600630000) else (0x38a0fd07a03b01d40e106803381780af050024410807902701278a0e006702bc1220790277141e00e5067028412204ee2839019c0af048813b5887141fc0ce05082000f2071030814009c04df4077039018a0c105f02f01700b005782a012808e0427c83c01d00d80608104061dc0e406603041600af04f827011c08d0424001c40dc04d022810407c03c01c00c005a02901065c07203041600af047010407b8d038a0e405802bc11c08402700e75895501a808003f818408a04101c00c004001f00e8038009970bf00af055810407b97038a0be05802bc15008e045821810004e01c00dc03e01dbe05b02c015e0aa054023810d6c08002f013808203e01e00dc06403001700a404001f00c80438a0f106702bc12204eee064031417c0b005782a014e0a004c024411c086e283c41c80cd057824409df20f107703401920c10587883841980c80628304123dc0e4062830416e0af04f82475883e00fa06102080f807603801800a804001dfd07883941c00d4066031418209ce281380630007e83941c00d4066031417809ce806082a4148099048fe839418a0c105f82bc13a041ba00e506a033c18a0c105e02e016c0af04e026012208401f00e006e0260100022e802d813809801f00e006e032013008002c008e046af05b02000fa06c030810407603701300800320160047883b01d00cf05802bc123d40e106a033c1980c806082c0130091047022810e04e,0x106a0f9e0f470ef00ea60e0c0d5b0d050c7b0bd70b710afe0a3d09f1093008cd080207b8071406bd0667061105ae051404a40481041003c70364026201c8010700b10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1889 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9832 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000002010140200014000100080010002001002000000000042000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9833 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9833 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9833 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9833 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9833 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9833 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9833 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9833 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9833 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9833 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9833 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9833 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9833 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9833 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9833 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9833 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9833 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9833 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9833 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9833 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9833 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9833 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9833 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9833 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9833 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9833 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9833 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9833 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9833 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 33, refAt (1856+i.val)<9833 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1889) : refAt i<9833 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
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
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_20 : i<1280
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
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9833, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1889) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9833, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1889
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d9816c817760ade05dd82b681776040205dd8396817761a3a05dd80f582ce205b3061f016cc069c05b30183016cc041405b3033d016cc094405b30b3d016cc055c05b30df3016cc34d405b302d902eec174c0bbb05db02eec08ac0bbb0c1b06d840b66067a02d9808280b6602ae02d9830f80b66034e02d980c180b661be602d980a880b661a3a02d987348159202a30d3500a8c187c02a3018300a8c0cf402a3025100a8c2cf402a30df300a8c163c02a3059100a8c176402a30151016cc0b640bbb0b1302eec14c40bbb024302eec17b40bbb057702eec15ac0bbb086d02eec1cfc0e3d02d980c180b6604a202d9839280b660a2a02d980a683a0202a3025100a8c060c02a30cdf00a8c37fc02a301510740404161d220105830f804160c420105871480416067a0105819d804161d420105875d804160bb601058100804160b2e010582cc8041618ae010583478041610f60105808280b660c4602d982ad80b66166202d9862e80b6605b602d9852980b660ac602d983b380b661a460c5a8082c3aec020b05d90082c176c020b04790082c3a84020b0ebd0082c311c020b060b0082c181c020b06030082c315c020b033d0082c165c020b033b0082c0814020b02010082c166c020b031f0082c1644020b058f0082c187c020b01a70082c1884020b0ebf0082c041405b302d902eec1fec0bbb05dd0336c13a415950479819e811e606760479805d811e6016a0458816cc188405b30ebb016cc176405b305db016cc0cf405b3059b016cc165c05b30105016cc1fec05b30acb016cc13a405b3061f016cc158405b30ebf016cc3a8405b30acd016cc051c05b30ebd016cc311c05b3060b016cc181c05b30603016cc315c05b308c1016cc1a3c05b3033b016cc081405b30b15016cc080405b301a7016cc3a4405b30e29016cc0b6408f301df023cc37b408f307b5023cc1af408f30a3f023cc155408f30557023cc2b5408f3084b023cc214c08f308f1023cc2f2c08f300f5023cc2a1c08f304c3023cc02b408f3010f023cc211c08f30e19023cc1abc08f30e3d03d3404161d7e01058750804161d76010582ec804160bb601058566804160c42010580a38041606620105875e80416188e01058305804160c0e010583018041618ae010583478041610f60105819e8041606760105810280416162a010582cc804160b2e0105810080416063e010582c8804160b1e0105830f80416034e01058748804161c52010585678041609d60105823c8041608b20105805d804160bba010586a58041603be01058336804161b4e010585e9804161be201058382804161bc6010585cf8041606520105817a804160fea01058296804160a720105856a8041615320105818780416187a01058082827861b7a0aca8336c13ac0cdb01470336c13940cdb060b0336c181c0cdb06030336c38a40cdb0a3f0336c27840cdb061b0336c143c0cdb0bab0336c04bc0cdb00a10336c02340cdb0a470336c21340cdb05550336c1574192d05dd8566817760c4205dd80a38177609ca05dd8748817760c3e05dd871481776143e05dd86db817760bba066d8336828260e1a0a09851f82826012a0a0984628282601420a09809b82c1a0e1b01dd05e9419b609ca066d8714819b60636066d86f0819b6147e066d804a819b60142066d809b82c1a08f30621023cc3aec08f305db023cc176408f30acf023cc13ac08f30ebf023cc3a8408f30acd023cc051c08f304e5023cc3af408f30c47023cc182c08f30607023cc180c08f3033d023cc0cec08f30205023cc2c5408f30c57023cc0c7c08f30e91023cc187c08f30e29023cc03cc08f3066d023cc0c3c08f304790386c287c0e1b0db70386c1e4c0e1b010f0386c02840e1b008f0386c02540e1b00910386c21340e1b0a3f0386c212c0e1b0de105d6411e60c3e04798310811e61d22047980d3811e61d420479875d811e60b1e047982c8811e60bb2047982ed811e6067a0479819d811e60402047982cb811e60b320479862b811e6159a0479875e811e61d7e04798567811e609d6047982df811e60cda04798187811e608f2070d807981c36028e070d827281c36188e070d830581c360c0e070d830181c360d1e070d843d81c36040a070d871481c361a96070d816c81c3603be070d838781c360e1a0a0985e982826065e0a0981998282613c20a09830d828260d620a09850482a3e02460a8f807e82a3e01420a8f856582a3e148e0a8f82aa8238213c30a3f04f0c0b6413c3056304f0c338413c3076704f0c17cc13c30b9f04f0c0c6413c3008d064f411e601e6047980a3811e609ca04798714811e60652047982ee811e60f26047986a5811e605b2047980ef811e6021e04798092811e6014204798473811e608f209e1867082786138609e185cf827860aaa09e180458111a11cf03350473c278411cf03150473c2a3c11cf072f0473c15ac0e7d066d875f819b61d42066d875d819b60bb2066d82ed819b6159a066d8310819b6028e066d8272819b61d7a066d862b819b60d1e066d843d819b6067a066d819d819b6040a066d8100819b60b22066d82c7819b60c3e066d80d3819b611ce066d80f1819b60abe066d82b1819b61672066d8565819b60c36066d8194819b60bba066d807e819b60a1e066d8703819b617de066d818c819b211cf0ea10473c3aec11cf05d90473c176c11cf0acd0473c03cc11cf05bf0473c3afc11cf06210473c051c11cf0ebd0473c315c11cf068f0473c21ec11cf0c470473c182c11cf033d0473c0cec11cf02050473c164411cf058f0473c187c11cf01a70473c3a4411cf0e290473c3b0411cf061b0473c143c11cf08e70761c2ce41d8705dd0761c0b641d8707b50761c17cc1d8705570761c2b541d870bcb01f24239e0c4208e782728239e060a08e787488239e0c3e08e787148239e061208e780ef8239e13fa08e780508239e143e08e780918239a1d830ebf0760c3a841d830ebb0760c3af41d83033d0760c16641d8305970760c0cec1d8302050760c16441d81) (ReplayFast.packedGroup 3 0xe7f0093c22a4024f0eaf0093c2134024f07bb0093c0284024f03330093c049c090b095b0242c319c090900d98503803660cc200d9844980366067a00d9819d8036603fa00d980ff803661d2200d9830f803660c4200d9871480366161e00d9854080366186e00d985a5803661c5600d9834480366196600d98667803660c4600d985c280366014200d9843d8036601d200d983248036619e600d984b88036601b2045c82eec34740bbb015702eec069c0bbb0b3902eec07940bbb01e302eec077c0bbb01dd02eec074c0bbb01d702eec1ccc0bbb0d4f02eec39ac0bbb0e6502eec2a04191502d9808280b6602ae02d9830f80b66034e02d9831080b66067a02d9819d80b66030602d9812880b661be6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x661006cc224c01b30311006cc347401b30157006cc069c01b30e91006cc38a401b30309006cc079401b301e3006cc07ac01b301df006cc077401b301d3006cc075c01b30733006cc353c01b30c8b006cc0364024f0cc90093c38bc024f07e30093c38b4024f06230093c2e14024f0b7d0093c21ec024f0b3f0093c28a4024f068f0093c1924024f) (ReplayFast.packedGroup 1 0x6cc041401b3033d006cc187c01b30621006cc0b6401b30567006cc15a401b3033b006cc07fc01b301fd006cc080c01b305dd006cc094c01b3030f006cc281c01b3))))
def a0 : List (Nat × Nat) := [(108,0x1c5072035417e0af05002440f004e), (130,0x1c506702bc12204e), (168,0x38a0e5070835019e0cc058024411c04e), (364,0x1c507082bc12204e), (572,0x38a0ce06603200aa04e), (750,0x7203801b40d6068033c1980c8062830415e0a0048821009c041), (902,0x7703781820b0057828013e084), (1139,0x1ac42f010007083781a80cc050027010007d03c81a0092038)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab816c816ae1d2205ab8310816ae0aae05ab8664816ae137605ab837e816ae14d205ab8746816ae05ca05ab817e816ae046a05ab8311816ae0d1205ab8667816ae196605ab843d816ae0d1e05ab8501816ae0c1605ab8303816ae109605ab8301816ae10aa05ab8274816ae0dd205ab82d581c9603de072580fc81c960e4a07b5852381ed6011607b5870a821320e4b0e290392c3a240e4b00a10392c0bdc0e4b00a50392c33640e4b0c710392c133c181905ab830f816ae0c4205ab8748816ae067a05ab806c816ae0b2a05ab82cd816ae14d205ab8746816ae034e05ab82ab816ae0dfa05ab817e816ae05b205ab8082816ae0b2e05ab8741816ae13e605ab8330816ae046a05ab8667816ae196605ab82ed816ae0bb205ab8311816ae10f605ab8347816ae140605ab8664816ae0c1605ab8303816ae10aa05ab8274816ae0dd205ab8301816ae109605ab8324816ae112605ab85be816ae0d1205ab84dd816ae05ca05ab819d816ae040a05ab8100816ae1c5205ab816d816ae0d0a05ab807e816ae12e605ab82d581c96147a072582ae81c9601c20725842681c961d0a0725804581c96193e0725817882c8a0dd3060b0374c181c0dd306030374c212c0dd30e290374c0c240dd301dd0374c074c0dd300a10374c324c0dd3084d0374c02c4128105ab8303816ae0c0605ab8425816ae034e05ab8714816ae12e605ab80fd816ae1d1205ab80bb8291a05b701a7016dc158c05b70e8f016dc3a2c11b10235819e808d60b32023582ca808d60bb2023582c7808d61d220235830f808d60c4202358714808d615da02358598808d605b602358529826ba01b30105006cc055c01b3061f006cc069c01b30e91006cc188401b30e29006cc0cf401b30d1d006cc0364046b022b011ac1b44046b051d011ac145c046b0519011ac37cc046b0b65011ac07b4046b01f3011ac07e4046b023502d5c1ba40b5705ab0392c28ac0e4b0e5b0392c2cc40e4b0dab0392c16f40e4b0d150392c297c047506e9808281ba61a3a06e9830f81ba6034e06e980ab81ba60c4206e9819e81ba601b206e9811581ba61be606e980f481ba60bbe06e9843381ba60cc206e9844981ba6131206e9818781ba603f206e980bb81ba602fe06e980f681ba60a2e06e9828c81ba616ca06e9828e81ba60da206e9841581ba605b206e9874881ba61c5206e985b081ba612ca06e9837281ba61a2a06e9819381ba60dd2072582d181c960316072584bd81c9617720725854e81c96170a0725831181c96199e072585be81c961966072585a181c9614520725843d81c960f220725834781c96021e072584f281c961d5e00a082d5c08d40b57010502d5c34740b57061f02d5c069c0b57015702d5c18840b57033d02d5c03640b57022b02d5c37cc0b5701e902d5c177c0b57068102d5c26240b57030f02d5c07e40b57017f02d5c145c0b57051902d5c2d940b5702d902d5c3a440b570e2902d5c16ac0e4b05a30392c25ec0e4b072503dac2a7416610725808281c961a3a0725830f81c96034e072580ab81c960c420725819e81c9601b20725811581c961be6072580f481c960bbe0725816c81c960a2e0725828c81c9616ca072580bf81c9603f2072584c481c96061e0725834081c96046a072582d581c9603160725819081c9606020725843381c960cc20725844981c9602ee0725874881c961c520725831181c96199e072585be81c9619660725843d81c960d1e0725843e81c9613ca0725830581c961d5e0725830381c96148e0725842a81c9610a60725805081c9615720725826181c96015a07a682d5c0bf40b57086702d5c19840b57089302d5c1b440b57082b02d5c14440b570e9102d5c18840b57061f02d5c34540b5707d502d5c1bdc0b57032502d5c16ec0b570dc102d5c08ec0b570ac902d5c3ad40b57062302d5c1a240b570ccf02d5c2df40b570b8502d5c21ec0b5704e302d5c28a40b57068f02d5c27940b5709b302d5c182c0b57088b02d5c181c0b570c3302d5c21540b57085302d5c130c153502358082808d61a3a0235830f808d6034e023580ab808d60c420235819e808d601b202358115808d61be6023580f4808d60bbe0235817e808d60d0202358433808d60cc202358449808d6131202358187808d603f2023580bf808d603e60235828b808d60a32023585b2808d60a3a02358368808d6105602358288808d61d2202358714808d6046a05ab8621816ae0b560725868a81c960bda0725819281c960326072582d981c960b72072582b581c9618a20725836a81c961662072586be81c960c460725834481c961456072585be81c96170a0725843d81c9609c60725851481c960d1e072584f281c9613660725830581c9611160725830381c9618660725842a81c9610a60725826182a6a04570d1d0115c055c045701a70115c09240457022b0392c09040e4b072503dac07a40f6b0c4d03dac35cc0f6b066d02ef41c961cd2071f860d81592045702490115c3474045701570115c069c0457024d0115c07a404570e690115c2cf40457022b02b2409361a3a024d86b0809361aea024d824281a020493024d0124c09240ac9066d8294819b60b5607d48242c16ec090b053b036c40366020a00d9868e8036602ae00d9830f80366034e00d9831080366067a00d9819d803660ae600d982b880366040600d9806c8121603da048580f98121603d2012786b983ada01b30a07006cc198401b30893006cc0cec01b3033d006cc080c01b301fd006cc07fc01b30569006cc159c01b30105006cc347401b302d9006cc055c01b3061f006cc069c01b30e91006cc188401b30e29006cc2c3c01b305dd006cc094c01b300d90093c3584024f0c4d0093c35cc024f0d750093c177c024f0e2f0093c1f8c024f0c370093c0bf4024f06230093c2df4024f087b0093c30bc024f068f0093c1924024f09ad0093c182c024f084d0093c181c024f084b0093c2154024f08530093c022c024f04c30093c17c4024f00ab0093c02b4024f07a90093c23a415d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7e382d581f8e0c0e07e3842981f8e0c0607e3816c81f8e13e607e3833081f8e0c9207e3844981f8e16fa07e380f781f8e03ea07e380f581f8e067207e382cd81f8e05da07e3818281f8e0d1207e383da81f8e147e07e383f181fd6109a07f585cd81fd610aa07f5847881fd6014a07f5805581fd6124607f585d181fd6124a07f58602811720fc704e703f1c131c0fc705f103f1c3a8c0fc700a503f1c248c124907b5869b81ed61c2a07b583e081ed61a9e0c608392c182c0e4b084b0392c291c0e4b008b0392c3854109905ab830f816ae034e05ab8082816ae067a05ab806c816ae0b2e05ab82ca816ae1d0605ab84f9816ae0cc205ab819d816ae040a05ab8100816ae0bb605ab82ec816ae0b36) (ReplayFast.packedGroup 2 0x1f8e0c3e07e3831081f8e020a07e3819e81f8e067607e3806c81f8e040207e3810281f8e03f207e382ed81f8e0bb207e3871481f8e034e07e382cb81f8e0b2a07e3874181f8e1d2207e3866381f8e0c4607e3843d81f8e0d1e07e3850181f8e0e4a07e3830581f8e1096))))
def a1 : List (Nat × Nat) := [(108,0x38a0e405782440f004e), (147,0xf4077039018a0c105f02f01700b0057825011c084), (277,0x1c80d406783141820af048821009c041), (282,0xe283e41e00e507002e016c04e), (292,0x3901a80d10678314122084), (294,0xe4067832c1820be05802bc11c084), (365,0x8003f41ca0e006a033018a0c105c02bc122041), (578,0x6582e81580ab), (725,0x38a0af05482440f004e), (822,0x6382d81500a7), (884,0x32e030417e0b6057826010004101e00e0060026), (911,0x3901a80cf064031c18a0b0050024411c084), (914,0x65c06a033c1820b6050021008203f), (986,0xe506a033c18a0c105f02f01700b6050027c130084), (1009,0xe2840416c0af04c02440f004e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c985b480b26163202c98173819ea038b060b00e2c291c038b01770392404b609d2012d85fc804b61d62012d83178211a01fb0e29007ec0bf401fb07d5007ec149c01fb07a9007ec2c8c01fb00ab007ec291c014100e18153803861a5200e18387803860bbe00e183e68038615f600e18294803860ad600e1828a803860cb6023a806cc0b6401b30105006cc055c01b3061f006cc069c01b30621006cc0cf401b3033b006cc036401c3058f0070c164401c305d90070c176c01c309f30070c080401c305970070c165401c306610070c3a0c01c308930070c16ac01c301c50070c17d401c300e1007ec1a9401fb0623007ec333c01fb0b7d007ec1a2401fb087b007ec074c01fb068f007ec192401fb0a03007ec182c01fb0607007ec212c01fb0853007ec215401fb07e3007ec2e1401fb0ae5007ec0a9c01fb0d29007ec1c3c01fb0197007ec177c01fb0d09007ec2bec01fb0529007ec0b2401fb065b011d403860bea00e180e2803860b5600e1806c8038613e600e1833080386112600e1830f80386034e00e1808280386067a00e182cb803860b2a00e1874180386067600e1810280386040200e182ed803860bb200e1816c803861d2200e18310803861c5200e182aa8038603ae00e1816d8038612e600e18598803860d0a00e1851a803860c4600e186678038616fa00e1843d803860d1e00e1832480386140600e18305803860c0e00e183018038610a600e1842a80386147a00e182708038601fa00e18070804b6104a012d851f804b60fea012d8180804b6174e012d8056804b6025a0757805081d5e0eae08b7804a822de066608b785c2822de054e0d088412c05dc1c2d07e3831081f8e09d207e3826f81f8e1d2207e3830f81f8e1c5207e3819d81f8e145207e3804881f8e17f207e38758811720d4b033d0352c16640d4b05950352c17640d4b058f0352c187c0d4b0aed0352c156c0d4b0a5304d741a260c420689830f81a26161e0689861b81a260cc20689844981a260c2e0689874881a261c520689831181a2616fa0689843d81a26185e0689834781a260c920689850181a260c160689842681a260c0e0689842581a2610a60689842a81a2601160689826181a260be20689805581a26015a0689841281a2611d2063e82fac07140beb00d902fac27cc0beb066102fac224c0beb061f02fac069c0beb010502fac0cf40beb059702fac16540beb0e8302fac0cec0beb020102fac176c0beb05d902fac166c0beb02d902fac3a440beb062102fac38a40beb055f02fac2a9c0beb0c7d02fac2e6c0beb015302fac0c040beb0e8f02fac2cc40beb068502fac28d40beb062302fac333c0beb087b02fac1a3c0beb064902fac280c0beb060b02fac21340beb060702fac180c0beb0a3d02fac03840beb05f50344c212c0d1308fb0344c2f840d1303330344c2e140d1301df0344c0a9c1a1105f582aa817d603ae05f584cf817d61cea05f5851f817d6011a0c9e80e2c187c038b01a700e2c0414038b033d00e2c0364038b059700e2c1654038b0e8300e2c0cec038b020500e2c0804038b05db00e2c1764038b059b00e2c3a44038b062100e2c38a4038b033900e2c331c038b01ef00e2c07e4038b062300e2c21ec038b068f00e2c280c038b060b00e2c181c038b060300e2c1f8c038b0e1700e2c28fc038b05f500e2c1a24038b01c50352c2a9c0d4b0c7d0352c2e6c0d4b01530352c0c040d4b0ea90352c0ba40d4b084d0352c28f40d4b008d0352c1304191d01c582fa8071601b201c582ed807160bb201c58310807160c3e01c5871480716034e01c5808280716067a01c582cb807160b2a01c58741807161d2201c58663807160c4601c5843d807160d1e01c58501807160c1601c58303807160c0601c5819d80716040201c580fc80716040a01c583f1807161c2e01c5851f807160d8a01c582d58071610a601c5816c8071613e601c58330807160c9201c584498071616fa01c580fa8071603d601c5819c807160b2201c580ab8071610aa01c583fa80716038a06a5839181a960a5e06a5858981a960db206a580c481a960a7e06a582f781a96038606a5867f81a96054e0a2480e2c30c4038b0e3b00e2c1a94038b01c5045bc1454116f053f071a417d601b205f582ed817d60bb205f58310817d60c3e05f58714817d6034e05f58082817d6067a05f582cb817d60b2a05f58741817d61d2205f58663817d60c4605f5843d817d60d1e05f58501817d60c1605f58303817d60c0605f5819d817d6040205f580fc817d6040a05f583f1817d61c2e05f5851f817d60b5605f58429817d609c205f584f9817d61c8e05f5816c817d60cc205f58324817d6112605f585be817d603de05f580f5817d6067205f580ab817d6029a05f58589817d605ce05f58380817d610aa05f58274817d6098605f583fa817d6032e05f58297817d60a7205f58426817d60e4605f58331817d6011a05f58172817d6147a05f582f8817d6004e05f58053817d6015205f58055817d60bea08b785df822de0f4208b7833d822de097e0a9e83fac13a40feb04e103fac055c0feb0ae503fac1a040feb0b8503fac0ca40feb009503fac2fe40feb0eb1022e41c0616420c7c80a6c05340e0301890380c05840e0308b70380c1c040feb057703a441f8e01b207e382ed81f8e0bb207e3831081f8e0c3e07e3871481f8e034e07e3808281f8e067a07e382cb81f8e0b2a07e3874181f8e1d2207e3866381f8e0c4607e3843d81f8e0d1e07e3850181f8e0c1607e3830381f8e0c0607e380fc81f8e03de07e380fa81f8e03d607e3819c81f8e0b5607e3819d81f8e040a07e3810081f8e0b3607e3816c81f8e02ae07e3842581f8e0e4a07e383f181fd61bf607f586c381fd6147a07f5851f81fd609d607f583fa823661bee08d985538236618fa08d985cd82366060208d98174823661a9e08d9842682366191e08d98177831820feb062103fac182c0feb060703fac214c0feb04e103fac04140feb015703fac187c0feb01a703fac14541d4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87f0029c21f400a70a030029c34bc00a7060b0029c212c00a701c50029c293c00a700ab0029c02b400a701230029c0b2400a70b630029c18b400a708950029c18fc00a70a3b0029c17fc00a70b190029c141400a703010029c015400a700530283c141c0a17084d0285c23740a1701d30285c18a40a1705150752414160986050582748141606620505866781416112605058714814160f4e050583638141611460505822d814161212050585e5814160ac6050587478141614860505874581af209730505025cc142c0f4d02c9827480b26149e02c9805580b26098602c9827280b2601ea02c9809680b26065202c9868080b260f4602c983d480b26147602c9825c80b2605fa02c9801e80b260bfe) (ReplayFast.packedGroup 2 0xa706210029c215400a704e90029c214c00a706030029c0b6400a7061f0029c069c00a701050029c0cf400a705970029c165400a70e830029c036400a703310029c27cc00a706610029c333c00a706170029c0cec00a702050029c080400a705db0029c176400a705910029c163c00a701570029c3a4400a70e290029c1a3c00a7))))
def a2 : List (Nat × Nat) := [(41,0x38117e038a10007282d815e0ac05402440c204e), (108,0x1c505782440f004e), (112,0x4001fe0f807503981a80cf06602f816c0b005782a011c04e), (126,0xc680e606a033c1820be05b02a014e09104001a008203c01c00c0052024), (150,0x1ac01980c804001c40dc061022810407c03801800b4052020), (166,0x3e01c00d406402dc15e0a004c824411c087), (226,0x65c06a033c1820b6048821008203f), (604,0x4b00de06b01e00c005a024), (836,0x1abc38a0f807803a81cc0e006603201740b605602a00f004e), (850,0x7142000f9072838016c04e), (896,0x39418a0bc05802b4122086), (1042,0x35019e0c105b827c122084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x105007ec055c01fb0621007ec0c2401fb01c5007ec296c01fb068f007ec21ec01fb00fd021fc0244087f061d021fc0a9c087f0d29021fc2b94087f06a9021fc065c087f0b95021fc05dc0e0900fd8184803f6034e00fd8587803f60c1a00fd8329803f6109600fd8301803f600a600fd830e803f6054e00fd8694803f615ca00fd80cb803f60a7600fd8325803f6166a00fd8046803f60f7a00fd8591828fa00a703090029c2c3c00a700950029c023c00a70a3f0029c192c00a7017706d2400fe067a003f819d800fe040a003f8100800fe0bb6003f82c8800fe0b1e003f806c800fe0662003f8082800fe02ae003f830f800fe034e003f8310800fe161e003f8306800fe00a6003f80f5800fe03f2003f8070800fe007e00fd80e2803f614b600fd8347803f610f600fd830e803f6012200fd804a803f6011e00fd8329803f6109600fd8325803f60c0600fd86d2828fa007f061f001fc069c007f0105001fc055c007f00d9001fc0cc4007f058f001fc1644007f05db001fc0cf4007f033b001fc0804007f0621001fc014c007f01eb001fc0384007f02d9001fc165c007f0595001fc3a0c007f09f3001fc1984007f0ccf001fc1764007f031f001fc1394007f0e91001fc2c3c007f060d001fc38a4007f003f007ec194c01fb084b007ec1ffc01fb0855007ec182c01fb04e9007ec296c01fb08cd007ec22c401fb0db7007ec2fe401fb0eb1021f40386054e00e18694803860bbe00e18336803860faa00e1811d803860a2a00e1832d803860ad600e182c5803860f9a0754801fc0b64007f061f001fc069c007f0105001fc0cf4007f0597001fc1654007f0e83001fc0364007f0331001fc1884007f09f3001fc1984007f0ccf001fc176c007f05d9001fc0c7c007f04e5001fc3a44007f0e29001fc0cec007f00e1001fc22c4007f0649001fc2ddc007f0a03001fc21ec007f0a93001fc34bc007f060b001fc1874007f0607001fc0454007f08a7001fc214c007f0855001fc03d4007f04e9001fc3254007f00a1001fc00fc01fb010f007ec1abc0f2900e1816c803860c3e00e180d380386020a00e1819e803860b2e00e182ca803861d0600e1806c80386066200e183108038613e600e1833080386199e00e18449803860c2e00e182ed803860bb200e182c8803860b1e00e18748803861c5200e18070803f6119a00fd8549803f6122a00fd8501803f610fa00fd808a803f60c1600fd8697803f60c0e00fd8316803f610a600fd842a803f609d200fd8261803f6149e00fd8055803f6015a00fd8091803f6026e00fd85da803f616c600fd8454803f60c7e00fd825c81e6a01c3061f0070c188401c300530070c07ac01c302d90070c069c01c301050070c0cf401c305970070c165401c30e830070c036401c303310070c27cc01c306610070c333c01c3033b0070c080401c305db0070c176401c3058f0070c139401c301570070c3a4401c30e290070c038401fb0a03007ec182c01fb0607007ec214c01fb0855007ec03d401fb04e9007ec130c01fb012d007ec03f40a0b032902ef40386063e00e18748803860c3e00e18310803861c5200e1819d803860d1e00e18460803861b6e00e1843d803860c3a00e187098038618b200e1802a803860c1600e183038038610a600e1842a8038601ea00e18274803860f2a00e1852780386150e06ae802ac1a3c00ab087b002ac187400ab031f002ac36dc00ab033d002ac0cec00ab0205002ac176c00ab05d9002ac3a4400ab061f002ac188400ab0e29002ac313c00ab0627002ac0b2400ab0877002ac265c10b10053816c8014e0c3e005380d38014e020a0053819e8014e0b2e005382ca8014e1d060053806c8014e0662005383108014e13e6005383308014e199e0053819d8014e040a005381008014e0bb6005382ec8014e063e005382c88014e0b1e005380ab8014e1d22005385878014e0c1a005387148014e00a600558303801560ca60055830580156189e0055852d801560d1e005584668015611620055843d8015600aa00e18070814160c3a050585a68141605920505843b81416132e050584c38141610b206268070c077c01c102c9834780b2610f602c9830e80b26169a02c9843b82c4200ab0309002ac024400ab00e1030e4014e05b20053830f8014e034e005380828014e067a005382cb8014e0b2a005387418014e01b2005381988014e0c42005384f98014e0cc2005386678014e0676005381028014e0402005382ed8014e0bb20053818f8014e09ca005387488014e1c52005384298014e10aa005382748014e098600538029801561162005583248015616ee0055850180156152600558697801560c16005580e28015601ea005584258015601420055854380156015a00558087801560cd600558357801561c7a07a68029c188400a708550029c13a400a708530029c180c00a702d90029c187c00a701a70029c041400a7033d0029c165c00a705950029c3a0c00a700d90029c0cc400a709f30029c198400a70ccf0029c0cec00a702050029c080400a705db0029c164400a7058f0029c139400a701570029c3a4400a70e290029c2c3c00a70053002ac21ec00ab00550164c0284059303090164c03840593061d0164c0244059300950164c023c0593084b0164c28fc0593064b0164c05dc1c290055806c801560c3e005580d380156020a0055819e801560b2e005582ca801561d06005585498015601ea0055843d801560986005583108015609d20055816c801560662005584f9801560cc20055866780156067600558100801560bb6005582ec80156063e005582728015602ae00558748801561c520055805580156015a005583d18015605ca0055802a80b260f4a02c985d380b2605d202c9830d80b260e4602c980f980b6a00ab04c3002ac03d400ab04e5002ac02ac00ab07a9002ac0bf400ab0123002ac1fcc00ab010f002ac13a400ab0301002ac38f400ab073b002ac1cf400ab0a85002ac0ca400ab0309002ac2a1c00ab08c9002ac3ac4087d) (ReplayFast.packedGroup 3 0x43f8324810fe1406043f84c7810fe109a043f8465823ea047f02fd011fc1984047f0621011fc1394047f0e91011fc187c047f0e29011fc2c3c047f033b011fc2cd4047f023f021fc1ef4087f05ed021fc0c3c087f0b23021fc0c4c087f0c91021fc0454087f0117021fc1874087f087b021fc1a3c087f0649021fc280c087f0985021fc2134087f08cb047d405761626015d80ab80576034e015d80ef80576054e015d86948057615ca015d80cb805760a76015d859a80576047e015d82f68057602ba043f82b5810fe0b02043f84e1810fe0f8a0754807ec0cf401fb033b007ec081401fb061f007ec155c01fb059b007ec165401fb01a7007ec200401fb0b13007ec1bf401fb0201007ec176401fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x119817e804661626011987468046605b2011982cb804661d060119806c804660662011983108046613e60119833080466199e011982ed80466063e011982728046602ae01198748804661c5201198587804660fda01198180804660a760119811f8046606360119868c8046619220119808a804660232043f808b810fe0c3a043f843d810fe0d1e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11982c7804660b22011982ec80466067a0119819d80466040201198102804660aae011982cd804660b2a011980d3804661002011984dd8046602ba0119807e804660dfa) (ReplayFast.packedGroup 0 0x119830f80466020a))))))
def a3 : List (Nat × Nat) := [(31,0xe2839416c0af05602a012204e), (41,0xc6a5d006a033c18209104201fc08203f), (42,0x358997438a0fe07282000e2061027012007c037), (112,0x1fe0f807503981a80cf06602f816c0b005782a011c04e), (126,0xe2839416c0af054824409c03f), (140,0x1c50b004d81dc0e505f02e816c0af054824409c037), (174,0x1fe0ea073035019e0c806082e015e091044821810804e), (356,0x1ac4cba1c50bf03f81980c804202000e2064030815007c037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x603002ac015401c3006f0070c192c01c3008d0070c28fc01c301770070c0a0401c30df30386401be020a006f868e801be02ae006f830f801be034e006f8340801be0c42006f819e801be0676006f86b0801be0332006f8101801be1be6006f868a801be1a52006f80fc801be12f6070e802ac212c00ab060b002ac187c00ab0621002ac2c3c00ab060d002ac194c00ab0603002ac0c2400ab003f002ac041400ab0157002ac069c00ab033d002ac015400df064b0037c358400df0df30037c279400df01770037c1a3c00df0a3f0037c21ec00df0095030e401561096005583058015606120055808280156007e0055868e8015602ae0055830f80156034e0055831080156067a0055804780156011a0055830e80156074e0055843d8015602ee00558347801561be60055859c80156135a0248801fc0364007f0331001fc0414007f0157001fc187c007f01a7001fc1884007f0b0f001fc0cf4007f033b001fc163c007f0591001fc166c007f05db001fc0804007f0205001fc165c007f003f002ac332400ab0b9b002ac038400ab00550037c071400df0a5b0037c1a3c00df087b0037c187400df00910037c023c00df064b0425401560c3e005580d380156020a005580ab8015601b200558198801560b1e005582c8801560bb60055819e80156067600558100801560c420055801f80156199200558070801560abe0055863e8015605d200558553801560602005583808015602a6005582cb801560b36005585cd8015605b2005582ca801561d06005584f9801560cc2005586678015609ca00558748801561c52005585878015600aa006f8425801be00de011983258046609ce00a0802ac0b6400ab061f002ac069c00ab0105002ac0cf400ab0597002ac165400ab0e83002ac036400ab0331002ac188400ab09f3002ac198400ab0ccf002ac0cec00ab0205002ac080400ab05db002ac176400ab031f002ac139400ab0e91002ac046400ab0c4f002ac296c00ab08cd002ac22c400ab0db7002ac0154081b02c90206c04e418b10119871480466109a0119808c8103609ce040d80598028201c301df0070404660c1601198426804660c0e0119827380466098e011983018046600fa0119851e8046605ea0119801380466147e011980ee8046602ee0119868c82b0201fb068f007ec233401fb08b1007ec36dc01fb087b007ec187401fb08f7007ec2ed410ed006f8091801be014e006f819e801be0b32006f82cb801be0676006f8100801be0bb6006f82ec801be0c42006f8272801be0662006f8748801be0c3e006f8587801be0c1a006f8714801be0ca6006f8425801be0ffe006f8301801be0c16006f8325801be147a006f8627801be14b6006f8347801be119a006f8458801be0c66006f843d801be01ea006f8551801be1d2a006f8427801be10f2006f830d801be1242006f85cc81872007f02d9001fc187c007f01a7001fc0414007f033d001fc165c007f0595001fc3a0c007f00d9001fc0cc4007f0621001fc27cc007f0661001fc333c007f033b001fc0814007f0201001fc176c007f05d9001fc166c007f031f001fc1644007f058f001fc1394007f0e91001fc2c3c007f060d001fc38a4007f003f0037c155c00df08010037c26ec00df00fd0037c057400df006f008cc194c0233084b008cc21540233060b008cc13a402330c4f008cc296c023300a1008cc2334023308b1008cc36dc0233010f008cc04dc0233023f008cc21dc160d006f830f801be020a006f82c7801be0b22006f82ec801be067a006f819d801be0402006f8102801be007e006f82ab801be0b36006f82ca801be034e006f8400801be1376006f80ae801be01fa006f837e801be05fa006f8746801be05b2006f82cb801be1d06006f806c801be0662006f8310801be13e6006f8330801be199e006f82ed801be063e006f8272801be1d22006f8714801be161e006f80378046603a60119861b8046601420119837480466026e011986278046614b60119846680466059208b08037c187c00df01050037c163c00df05910037c176400df033d0037c0cec00df02010037c081400df003f0037c155c00df059b0037c165400df01a70037c200400df09bb0037c057400df00fd0037c2c4c00df02d90037c165c00df0e830037c036400df03310037c188400df09f30037c198400df0ccf0037c176c00df04e50037c055c00df03050037c3a4400df0e290037c046400df06b30037c065c00df07ed0037c0ca400df006f0206c1874081b023f0206c21ec081b010f0206c1a3c081b00a10206c280c081b04e9044c401be020a006f80ab801be007e006f819e801be0676006f8102801be0c3e006f82ab801be0b36006f82ca801be034e006f8400801be1626006f808c801be032e006f83f6801be0652006f82ae801be0d66006f807e801be0dfa006f817e801be1376006f8172801be1d1a006f816c801be0b2e006f8741801be01b2006f8198801be0c42006f84f9801be0cc2006f8667801be0402006f8272801be1d22006f8587801be0c1a006f8304801be1c52006f808a801be00de040d8050810360996040d8274810361062040d8327810360666040d8744810360d6a040d80bd81faa00df01150037c139400df00b10037c04dc00df006f0206c2a94081b03070206c0ccc19050119830f80466020a011982c7804660b22011982ec80466067a0119819d8046604020119810280466007e011982ab804660b36011982ca80466034e01198400804661376011980ae8046601fa0119837e8046605fa011987468046605b2011982cb804661d060119806c804660662011983108046613e60119833080466199e011982ed8046609ca01198748804661c520119858780466186e011980508046601620119807480466021e0119808c810360652040d811f81036022a040d86488103613ee040d817882c8a047f0331011fc333c047f0893011fc1394047f061d011fc2454047f087b011fc1924047f0c59011fc1034047f045f011fc033c17f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5581848015600aa00e180488038601c20119830e8046610f60119834780466023201c586b0807161be601c584f28071602ee01c583058291a02330621008cc015402330091008cc03840233061d008cc21ec0233068f008cc022c02330309008cc04140233003f008cc34740233061f008cc069c0233033d008cc2e540233084d008cc05dc023309e5008cc26b402330249059c4038600aa00e1818480386020a00e1801f803861a3a00e180ab803860c3e00e180d3803860c4200e1819e8038600de00e185ca8038602ee00e18140803861be6070c802ac0c2400ab0105002ac00fc00ab0d1d002ac055c00ab061f002ac069c00ab0621002ac2c3c00ab060d002ac0cf400ab0653002ac212c00ab) (ReplayFast.packedGroup 2 0x70c139401c30e290070c182c01c30eaf0070c181c01c300a10070c180c01c308550070c214c01c300a50070c02ac01c300b10070c28fc01c30a430070c324c01c30a3d0070c130c01c3091b0070c27dc01c3011f03d440156007e005580828015602ae0055830f80156034e0055831080156067a))))
def a4 : List (Nat × Nat) := [(31,0x38a0e505b02bc12204e), (42,0x38a0b6057824409c03f), (55,0xe283fc1c80be05d82bc12204e), (112,0x19701c80c105b02c015e0ac054027813809804702000f204101f00dc060026), (126,0x1ac42fc17807f03c01c008003c819007c037), (287,0x1bb42e00fe07803801980c805601f80f206e02080f8060020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3f0085c292c02170e490687401c61d220071802a801c605b200718037801c6109600718305801c60c1e00718308801c60cc20071806c801c6066200718310801c6199e0071830f801c61c5200718272801c6161e00718082801c602ae007180d3801c6007e00718712801c60c9600718273801c6014200718087801c60156007182af801c61a3a0071819e801c60676007183bd801c60e7600718340801c604560071817e801c603d2007182b3801c60ad2007180ff801c603fa007184d6801c612fe007182ee801c6119a007186db801c6061e0bc08037c041400df003f0037c347400df00d90037c0cc400df02d90037c055c00df061f0037c069c00df06210037c0cf400df033b0037c01bc00e30d4f0038c01c40217022b0085c159c021705690085c15cc021705710085c07fc021701fd0085c15b4021700e10085c1774021702530085c042c023301e5008cc078c023301df008cc077402330c8b008cc1f7402330119008fc047c02b706f900adc2a0402b7015300adc1cec02b7052100adc30c402b707c305114054e1a3a015380d08054e0326015380c88054e1a2a015385898054e041e075a808fc0cf4023f061f008fc1884023f01a7008fc0414023f0157008fc00fc023f0d1d008fc01c4023f022b008fc15cc023f0571008fc0384023f010b008fc078c023f02d9008fc159c023f033b008fc07fc023f01fd008fc15a4023f05dd008fc0464023f015b008fc2d5c023f02e5008fc01bc023f0d4f008fc0794023f0c8b008fc0bec023f01dd008fc077c023f01eb008fc281c023f0661008fc0364023f0331008fc094c023f0ccf008fc15bc023f0055008fc1394023f0e91008fc2c3c023f060d008fc1824023f0e29008fc3324023f0b4b008fc399c023f018f008fc2c7c023f0c37008fc330c023f073b008fc066c023f00a1008fc193c023f0301008fc3454023f06dd008fc02b4023f07a7008fc0c84023f076705c64046600de011986a780466007e0119819d80466067a0119830f804660c42011980828046600e2011981158046603fe011980858046603ca011980fe8046603c6011986458046605f6011980ee8046603be0119816c80466140e011983308046601b201198198804660ace011982b480466034e011980ab804661a3a011982b9804660ae201198070804660bba0119812980466199e011981878046600aa01198272804661d220119871480466161e011985a4804660e4601198174804660232011f85408047e186e011f87338047e0142011f80568047e021e011f80918047e026e011f84c98047e01fa011f85018047e0c16011f83748047e0c0e011f817e8047e10aa011f839d8047e060207a4808cc0cf40233061f008cc1884023301a7008cc041402330157008cc00fc02330d1d008cc01c40233022b008cc15cc02330571008cc038402330723008cc0cec023301fd008cc042c023301e5008cc07fc02330b49008cc01bc02330d4f008cc078c02330c8b008cc077c023301eb008cc0b6402330a07008cc1984023300d9008cc0cc402330567008cc15a4023305dd008cc094c02330ccf008cc0c3c0233056f008cc0154023304e5008cc3a4402330e29008cc054c0233019f008cc067402330767008cc1cec02330a35008cc0bf4023300a1008cc1ba40233010f008cc048c02330137008cc26b4023308cd008cc264c01f9010b816c8042e067a010b830f8042e0c42010b80828042e007e010b80388042e0456010b85038042e0cc2010b806c8042e0662010b82b38042e0676010b80ff8042e03fa010b82b48042e034e010b80ab8042e1a3a010b82b98042e0ae2010b80708042e0bba010b81298042e199e010b80378042e1a9e010b802a8042e09ca010b87488042e1c52010b85878042e0d02010b82ef8042e1a7a010b86ba8042e049a010b83368042e1502010b861b8042e166a010b80508042e0166010b80918042e026e010b8085804661916011980fa804660ab201198618804661d3e01198391804660a2a011980c68046619aa0119836c804660f9a011983fe804660b66011982dc8046614e20119817a804661826011984268046616fe0119807e826b202170e290085c2c3c02170d750085c30dc021700a10085c02ac021701a70085c177c021702fd0085c34f4021706810085c07bc021705610085c158c02170e5f0085c1ccc02170eb30085c30ec021707230085c0bc4021702e50085c328c021708550085c206c10a500e180f68038603e600e180f48049a00e3006f0038c353c00e300550038c041400e3003f0038c347400e306210038c036400e304e50038c0cc400e302d90038c055c00e3061f0038c069c00e30e910038c38a400e30b0f0038c0cf400e3033b0038c144400e305130038c219c00e306d10038c080c00e3051d0038c145c00e305190038c37cc00e309890038c39dc00e306610038c2d9400e301ed0038c07cc00e301e90038c05dc00e301f90038c0c3c00e30ccf0038c373c00e30a2b0038c1a0400e305df0038c2ee400e307d50038c0bf400e305930038c1b6400e306e50038c0c9c00e300e10038c279400e3060b0038c3abc00e3084d0038c181c00e300a10038c131c00e306030038c02c400e30c930038403860d1e00e1846080386119a00e1843d803860c3a00e1808a8038618f600e180858324200df00550037c041400df003f0037c347400df00d90037c0cc400df02d90037c055c00df061f0037c069c00df0e910037c188400df033d0037c0cec00df01d30037c358400df0e250037c17bc00df006f0070c1a0401c3082b0070c219c01c306d10070c080c01c3051d0070c145c01c305190070c37cc01c309890070c39dc01c302fd0070c066401c306610070c2d9401c301f30070c05dc01c3017b0070c0c3c01c30d150070c333c01c30a2b0070c0c8401c300e1008cc279402330de7008cc1a3c023308c1008cc2334023308b1008cc36dc023308c7008cc21ec0233061d008cc384c02330c7b008cc316402330dbd008cc03e40811) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x71803880466007e0119806c804660662011980828046602ae011980d380466067a0119837c804660216011980f4804661be6011981158046602a6011982b381f7202170e910085c0154021702d90085c01bc0217084b0085c182c0217060f0085c1844021706610085c0364021703310085c188402170ccf0085c187c02170e290085c139402170b0f0085c0414021701570085c069c0217003f0085c38940217064b0085c139c021700a10085c03a4021700a70085c1834021706530085c180c02170d1d0085c0bb40217033d0085c0cec02170d750085c080c02170df30085c262402170e770085c241c021709e50085c07cc021701770085c07e40217030f0085c290c021709850085c23340217) (ReplayFast.packedGroup 2 0x21705570085c3474021705df0085c35bc021701850085c1474021705170085c1bec0eb90071801f801c6023200718310801c60c3e00718664801c60216007180ef801c202330105008cc18840233061f008cc0cf40233033b008cc1b44023301fd0115401c60c3e00718310801c6161e00718306801c600de00718329801c610a6))))
def a5 : List (Nat × Nat) := [(55,0x38a0b6057824409c037), (56,0x7141e00b605782b412204e), (112,0x7a03b81c80c506082c015e0a104a0238108041), (133,0x7c03c01c80cf06403141820be05802bc15208e), (140,0x38a0e406482bc12204e), (169,0xf6074039019e0bf05782b4156084)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b80d38042e020a010b819e8042e0b2e010b82ca8042e1d06010b86678042e0676010b81008042e007e010b81028042e104a010b82cd8042e14d2010b82cc8042e03ae010b82aa8042e0d8a010b82728042e02ae010b81828042e1d22010b85878042e0c1a010b83048042e0216018f83598063e0aba018f85cd8063e0ba2018f829f8063e02b6018f80bb8063e0652018f80c28063e05fa018f80c48063e0346018f85898063e039e018f84718063e02e2018f82968063e1a2e018f83e08063e1a16018f80b28063e02fe018f81878063e0e46018f81728063e0316018f804a8063e147e018f83018063e0c9a018f85738063e0c0e018f83d08063e0c16018f80838063e14b6018f85e082332031709f300c5c19840317089300c5c1884031704e500c5c3a440317061f00c5c18740317091500c5c21ec0317068f00c5c296c0317060b00c5c181c03170c4500c5c2154031704c300c5c03d41535018583628061603860185867f8289202ef068100bbc177c02ef019700bbc06241625015b80ab8056e054e015b85728056e0bbe015b80cb8056e03120b128085c187c021701050085c0cf40217033b0085c01bc021702010085c00fc021702050085c2094021701a70085c075c02170d670085c1884021700710085c296c0217068f0085c21ec0217011f0085c1874021702a70085c042c15c9011f804a8047e011e011f81d48047e0b7e03aa8085c01bc021706210085c187c021701050085c0cf40217033b0085c08040217003f0085c0814021708250085c01c402170a5b0085c1a3c0217087b0085c0b64021708b10085c069c021705970085c165402170e830085c233402170c4f0085c166c02170a690085c16440217058f0085c075c02170d670085c1554021700d90085c055c02170e910085c38a4021705df0085c062402170b130085c14bc02170d0b0085c0c3c0217010b008fc1c8c023f015d008fc2d34023f061d008fc0254023f008f008fc21dc023f0bf301d44042e0c3e010b801f8042e03ae010b80d38042e020a010b80ab8042e0bbe010b80378042e0c42010b819e8042e0676010b81008042e040a010b84128042e00e2010b852d8042e0d1e010b843d8042e05b2010b84588042e0b2e010b82ca8042e1d06010b84668042e012e010b82c88042e1ace010b82aa8042e01b2010b87488042e03da010b80bf8042e03f2010b80bd8042e0f82010b816d8042e18c2010b830d8042e0372010b82878042e1cba010b85a68042e0c3a010b84a28042e012a010b804780eaa00df003f0037c187c00df01a70037c041400df01d70037c359c00df05550037c188400df00d90037c139400df03310037c0b6400df01570037c3a4400df0b0f0037c0cf400df033b0037c347400df0c4d0037c3a5c00df06a10037c1a0400df05df0037c219c00df02030037c145c00df05190037c37cc00df09890037c0c0400df02fd0037c062c00df06610037c2d9400df01ed0037c07e400df017b0037c0c3c00df0d150037c333c00df0dc10037c0c9400df01930037c16ec00df05b30037c16e400df01990037c30dc00df006f0085c15ac021707410085c1b5402170dcf0085c0c1c0217010b008fc01c4023f0a03008fc379c023f068f008fc2334023f0e4f008fc231c023f0db7008fc21ec023f0793008fc1874023f061b008fc0494023f011303584042e10ce010b83308042e0662010b83108042e199e010b82728042e1d22010b830f8042e1c52010b80508042e0166010b80878042e00fa010b85018042e1bce010b84668042e1162010b87278042e1b6e05ce803ec182c00fb084d003ec181c00fb007d0085c180c02170a3f0085c009c1479006f8310801be0c3e006f8587801be186e006f868a801be064a006f8433801be0cc2006f8198801be199e006f819d801be067a006f8101801be09ca006f8748801be1c52006f868b801be0bd6006f818b801be0476006f818d801be00de010b80858047e0c16011f80388047e0c0e011f80508047e10a6011f842a8047e0156011f82618047e01ea07a88085c0cc402170e910085c187c021706210085c38a402170a030085c379c021708b10085c393c02170db70085c2a2c0217011103c9401c60c1600718426801c60c0e00718046801c60c060a3e8037c219c00df06610037c224c00df0e910037c187c00df06210037c38a400df08cd0037c2a4c00df09150037c279400df06490037c21d400df084d0037c023c14a9003f816c800fe020a003f80ab800fe0c3e003f80d3800fe0c42003f819e800fe007e006f868e801be0232006f8037801c604a60071874e801c61312007182b2801c60d1a007182b3801c60ad2007182b8801c601c205dc8037c00fc00df01190037c01bc00e3084b0038c182c00e3060f0038c184400e306610038c187c00e306210038c2c3c00e3060d0038c194c00e300550038c041400e30d1d0038c036400e304e50038c0cc400e302d90038c055c00e301a70038c3a4400e30e290038c0cf400e30ccf0038c01c4021708550085c13a4021700a10085c02ac0217010b008fc214c023f0a81008fc130c023f011f00adc177c02b702fd00adc206402b707a900adc03d40885011f801f8047e0232011f80828047e02ae011f830f8047e034e011f83108047e067a011f819d8047e03ca011f80f18047e03d2011f80e98047e1be6011f86a78047e0456011f80ff8322a02170e910085c0154021702d90085c01bc0217084b0085c182c0217060f0085c1844021706610085c0364021703310085c188402170ccf0085c187c02170e290085c139402170b0f0085c1834021706530085c01c4021708550085c13a4021700a10085c03a40217003f0085c0464021706030085c0414021701570085c069c0217033d0085c0cec021705570085c042c023f01e9008fc0774023f0df3008fc2d04023f0a3f008fc159c023f0569008fc0c44023f01ff008fc2414023f09ad008fc2d2c023f05dd008fc395c023f08cd008fc290c023f030f008fc036c0b91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xccf009ac00fc026b059b009ac29a4026b0599009ac0cec026b0205009ac0804026b01d7009ac1554026b06c5009ac1394026b0157009ac0c14026b0e91009ac2c3c026b060d009ac1824026b0e29009ac1acc026b055d009ac2e6c026b05d1009ac14fc026b015b009ac05dc026b0185009ac0ca4026b02fd009ac0624026b01a3009ac2c4c026b0b89009ac073c026b08e3009ac0ccc026b0171009ac14b4026b0d17009ac1f04026b0d0b009ac0594026b017f009ac0c3c026b01c1009ac1c8c026b018b009ac0cbc026b02e5009ac2a94026b0137009ac04d4031f00a100c7c136c031f04e900c7c1e841085010b816c8042e00de010b84f98042e0cc2010b806c8042e0662010b83108042e0c3e) (ReplayFast.packedGroup 2 0x15b83328056e1a5e015b84f98056e0cc2015b818f8056e0676015b84668056e1526015b83168056e14b6015b83248056e109a015b84c28056e11520994809ac042c026b02d9009ac01bc026b09f3009ac1984026b00d9009ac0cc4026b0621009ac187c026b01a7009ac0414026b033d009ac165c026b0595009ac3a0c026b))))
def a6 : List (Nat × Nat) := [(31,0x1c505b02bc12204e), (55,0x38a0e406402bc12204e), (56,0x65c05d027808203f), (62,0x65c09d02e813c09c01f00f006402a), (133,0x38a0c8057824409c03f), (143,0xe283301900ba04f01fc08203f), (154,0x38a0c805d82bc12204e), (173,0x38a17e0b003c01ca0e005d02000fe070037014007c020), (187,0x7702f81760b705802bc11c084), (194,0x7141fc0f805f02e016e0b205802bc14c08e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9830680366155e00d9807a803661a0200d9842a80366131600d982e28036619c600d98000831b201ab0e91006ac187c01ab0621006ac38a401ab033b006ac1a3c01ab08cd006ac22c401ab087b006ac36dc01ab0623006ac1a4401ab04fd006ac2f5c01ab08ff01eb401be00de00d582ec8046200df003f0037c187c00df01a70037c041400df01d70037c359c00df05550037c188400df00d90037c139400df03310037c0b6400df01570037c3a4400df0e290037c2c3c00df033d0037c0cec00df006f006ac164401ab059b006ac27cc01ab0201006ac081401ab0597006ac165401ab0a69006ac198401ab0825006ac3a0c01ab0ccf006ac042c01ab0135006ac035402730681009cc177c02730301009cc062402730b13009cc0644027306a9009cc14bc02730c37009cc0284027300b3009cc04e402b7015b00aec057402e3072300b8c07b402e3017f00b8c07e402e307c100b8c0b6c02e30c6100b8c0c1c02e301b900b8c01f402e30e5d00b8c296c02e30b4d04664057602b6015d809a805760c42015d830f80576161e015d801f8057603ae015d80828057602ae015d80d38057601aa015d834080576067a015d819d8057600de015d8102805760bbe015d80c4805761626015d80c880576186e015d817e805760216015d816c8057613e6015d83308057601b2015d8198805760b2e015d82ca805761d06015d8667805760b36015d8534805760402015d82c8805760b1e015d86b3805760aaa015d8748805761c52015d81728057602ba017180c7805c610a601718303805c60c160171852d805c6169a08cc80adc3a4402b7010b00adc0b6402b7006f00adc27cc02b7066100adc036402b7033100adc188402b7061f00adc069c02b7010500adc0cf402b7059700adc165402b70e8300adc333c02b70e2900adc139402b7013500adc2c3c02b7003f00adc075c02b7015700adc035402b7068100adc0cec02b7020500adc177c02b7018900adc2c4c02b7019100adc30dc02b700a100adc04dc02b7010f00adc14bc02b702fd00adc080402b7082500adc166c02b70a6900adc164402b7058f00adc359c02b7055500adc183402b7060900adc056c02e3017f00b8c1c8c02e302e500b8c057402e3018f00b8c05c4047d015b819e8056e0c3e015b80828056e02ae015b801f8056e03ae015b80378056e0b2a015b82cd8056e14d2015b806a8056e034e015b82ef8056e0312015b819d8056e040a015b85898056e0d52015b83408056e0a5e015b809c8056e1d22015b80858056e05b2015b84f98056e0cc2015b806c8056e0662015b83108056e0b2e015b87418056e199e015b87148056e09ca015b809a8056e161e015b80c88056e186e015b80508056e026e015b80878056e0166015b81808056e0402015b84128056e0b22015b86b38056e0aaa015b874f8056e0f82015b80f68056e03f2015b86308056e05b6015b81838056e0372015b803e8056e1cba015b80cc808fa027301a7009cc177c0273017b009cc198c1d3d00d5809a80356021600d5816c8035600de00d584f9803560cc200d5806c80356066200d58310803560c3e00d580d380356020a00d5819e803560b2e00d582ca803561d0600d5866780356112600d5819d80356040200d5801f80356040a00d58412803560b3600d585348035603ae00d586b3803560aaa00d582728035602ae00d58748803561c5200d5819480356054e00d580c9803560cf200d580c280356060200d581838035601aa0139830e804e6122a0139843d804e60d1e01398324804e614b601398305804e6033a01398303804e60ff601398429804e6025a0854806ac187c01ab01a7006ac041401ab0157006ac036401ab0331006ac00fc01ab0555006ac075c01ab02a7006ac064c01ab0185006ac0c1c01ab0679006ac0c0401ab0329006ac04d401ab010b006ac0b6401ab006f006ac27cc01ab0661006ac188401ab033d006ac165c01ab0595006ac3a0c01ab0ccf006ac0cec01ab0201006ac081401ab0825006ac166c01ab04e5006ac3a4401ab0e29006ac056c01ab07fb006ac067401ab0a5b006ac066401ab08cd006ac22c401ab0137006ac04e401ab09cd006ac028401ab0c59006ac139c071500cf806a8033e019e038c80cec2134033b04e700cec0284033b00b3003e40666067a0199819d8066604020199818f80666189e0199852d8066611620199843b82c1a02b7061f00adc00fc02b701d700adc041402b701a700adc064c02b7067900adc0ca402b7013500adc042c02b702d900adc01bc02b709f300adc198402b700d900adc0cc402b7062100adc0cf402b7059700adc165402b70e8300adc333c02b7033b00adc080402b7020500adc209402b7059b00adc29a402b704e500adc055c02b70e9100adc2c3c02b7060d00adc182402b70e2900adc30dc02b70dd100adc028402b7051500adc14bc02b700e900adc043c02b7013700adc342c02b7017100adc0c3c02b5019380828064e054e019381948064e026a019380858064e05b2019380378064e13e6019383308064e01b2019381988064e0c420193830f8064e034e0193819e8064e0b2e019382ca8064e1d06019386678064e0676019381008064e007e019381028064e104a019382cd8064e14d2019380eb8064e1ace019382728064e1d22019385878064e0c1a019383048064e1c520193817e8064e0346019385558064e186e019380508064e0156019380568064e01d2019380878064e026e0193811f8064e02e2019380c78064e02b6019380618064e0326019982058066613a6045a80c9c03d4032707a900c9c19bc032704c302044056e13e6015b83308056e0662015b83108056e199e015b830f8056e1c52015b85e08056a031f04e500c7c0284031f00ab00c7c262c031f07a100c7c03d4031f00f700c7c130c0815018b83de8062e0b0201c080b8c0cf402e3033b00b8c080402e309f300b8c0c7c02e3064d00b8c214c02e30a3f00b8c181c02e3060b00b8c313c02e30a5b00b8c24a4160d) (ReplayFast.packedGroup 3 0x1358429804d60142013580ce804d6148a0135851f804d6014a01358055804d605ee013585f482cb201b30621006cc187c01b30b0f006cc30dc01b30e91006cc38a401b3060f006cc184401b30661006cc224c01b309f5006cc27bc01b308a1006cc0364026b0a93009ac25d4026b0b7d009ac1924026b00a1009ac2954026b00e9009ac319410e900d9833080366112600d9806c804d6170a013583118259a01b30c37006cc183401b30609006cc139401b300a1006cc028c01b300a9006cc02b401b30cfb006cc291401b30a3f006cc284401b300d9009ac214c026b0843009ac338c026b0cf9009ac36ec026b050d009ac142411e500d9861b8036609ca00d9805080366021e00d98056803660156))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd582ef803560cda00d5817e803560d0200d581808035603f200d580f980356067a00d5819d8035603fa00d582e980356061600d58037803561d2200d5871480356047600d5812080356063600d5868c803561a6a00d5818780356043200d586f48035601aa00d9806c804d60c1601358426804d60c0e01358756804d6109601358263804d60c06) (ReplayFast.packedGroup 1 0x3560da200d582ec803560c4200d5830f8035603d200d58194803561aee00d58587803561aea00d5861b803561b02))))
def a7 : List (Nat × Nat) := [(55,0xe282bc12204e), (103,0x33019009c03881840a201c), (106,0x38a0fe07b03c019e0ca06482c015e0a8050823810006f033013807c00a), (197,0xd7064031c17c0b805b82c814e036), (204,0xcba1c50bf03941c008003f81e40dc03e), (206,0x32e02e813c09c040010407c03801900c0054020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f0073c233401cf08b10073c21ec01cf09910073c261401cf0b07030e4036e0da200db82ec8036e0c4200db830f8036e03d200db86bb8036e161e00db86ba8036e186e00db86c08036e0bbe00db83368036e05fa00db83408036e060200db82e98036e00de00db87488036e0c1a00db87148036e067600db855f8036e01b600e7836e8039e02b600e780ab8039e01b200e783478039e119a00e7843d8039e0c4600e782728039e014200e780558039e016200e780878039e024600e7809b8039e132200e780738047602f2011d80c0804761462011d8303804760ca6011d865a8192a01cf08cd0073c32c401cf08b10073c03f401cf0eb902234036e157e00db83688036e0bb200db83108036e0c3e00db80f48036e1aee00db85878036e1aea00db861b8036e0bbe00db817e8036e0d0200db81808036e1b0200db80fc8036e03e600db819e8036e067600db80fe8036e0ba600db80378036e1d2200db87148036e0e3200db81878036e04b600db810c8036e1bd200db80c78036e01b200db83478036e116200db80738036e10f600db80ba8036e02e600db83118036e149e00db80748036e130a00db843b8036e14aa00db85a38036e01b60370806ac187c01ab0621006ac07e401ab01e9006ac07cc01ab06d1006ac2c4c01ab02e7006ac0cf401ab033b006ac07f401ab05d9006ac174c01ab006f006ac0c1401ab0e91006ac38a401ab0b0f006ac0ca401ab0d81006ac1a0401ab05df006ac35d401ab0d77006ac1f5401ab0afb006ac0c0401ab019b006ac14ec01ab02fd006ac19b401ab0c37006ac0c8401ab05a3006ac0354023b032b008ec39bc023b0737008ec1c64023b0327008ec0c3c023b025b008ec0864023b0de9008ec0234023b011d0095c2afc0257018f0095c03640257068f0095c22c40257087b0095c188c02570a4f0095c03a4025709850095c039c025708770095c05d4025701730095c295402570b470095c036c06e100e784588039e0c3e00e783108039e1c5200e785878039e186e00e787488039e0d1e00e7843d8039e0c4600e785278039e016200e7855f8039e067600e78073804ae0256018985e2832b2025708b10095c38a40257068f0095c21ec025706230095c293c025701370095c063c02570a550095c13cc02570a570095c04ac03130bd500c44063e0282018f809e8123201cf04570073c101c01cf03ad0073c0f7401cf04510073c114c01cf013d0073c039c1809011d81948047603f2011d80f4804761c52011d819b804760e1e011d83a8804761602011d8388804760636011d8693804760666011d818980476023a018f80c78064e08ae019382038064e07ba019382288064e08a6019380a483012031f0b0f00c7c30dc031f0e2900c7c0624031f04df00c7c131c031f007b00c7c02cc031f008500c7c0224031f09ff00c7c1f9c031f0a4f00c7c11cc031f041300c7c0d2c031f093b01f340626161e01898306806261c5201898329806260d82018981d280626195601898201806260c06018984a782cb2011b061f0046c1884011b01f90046c07a4011b0b0f0046c05ec011b070f0046c349c011b0a470046c2e54011b064b0046c0234074900d58310803560c3e00d580f4803560bb200d5836880356065200d586c0803560bbe00d58336803561aee00d586ba8035603f200d5819e80356067600d580fe803560ba600d5874880356161e00d5836e8035602b600d5806a8062602f60189872f806260e1e018985dc806261a4e0189852380626172a0189832580626011a03a480bdc187c02f7062100bdc2c3c02f7015d00bdc05c402f70abf00bdc024402f7008f021e405c61a32023a80aec291c02bb0b9500aec2d0c02bb064b00aec0234074d00d5830f803560c4200d58748803560bb200d580f4803560da200d58194803561aea00d582e9803560dba00d580ad803561b0200d582ef803560cda00d5817e803561aee00d580378035601aa015d809c8055a02b70e2900adc38fc1661015783108055e0c3e0157804f8055e0bb2015782e98055e0dba015780fc8055e03e6015780f68055e067a0157819d8055e03fa015787488055e198a0157811d8055e04820157868c8055e1a6a015785098055e04320157810e8055e199e0157865b8055e0fee015783308055e197a015783a78055e0daa015783088055e0aa2015786998055e0c1e015783948055e0c16015784268055e0c0e015782638055e0c06015784298055e10aa015785228055e1926015785218055e00060e26809cc1b44027305d9009cc18840273061f009cc07a402730d77009cc3604027301f9009cc0cf40273033b009cc07f402730aed009cc397c0273070f009cc2ee402730d4b065d404d60c4201358347804d6119a0135843d804d6028e0135809f804d60c46013585768187201ab06d1006ac176401ab0621006ac187c01ab01e9006ac0ca401ab0d77006ac2c3c01ab0d75006ac30dc01ab0d81006ac177c01ab066d006ac0bf401ab0681006ac0c0401ab01f9006ac0cf401ab033b006ac07f401ab05d3006ac01bc01ab0e91006ac183401ab0e29006ac0354026b0aed009ac397c026b070f009ac1d44026b0b01009ac2ee4026b0d4b009ac0ccc026b0575009ac0364026b06f3009ac22c4026b0ce3009ac2334026b072b009ac214c026b0855009ac0b94026b04e1009ac17c4026b04c3009ac02ac0f4100d58368803560bb200d58310803560c3e00d580f480356065200d586bb80356161e00d586ba80356186e00d582ef8035605fa00d5834080356060200d582e98035600de00d5874880356067600d5806a804d601b201358466804d61b6e01358348804d609fe0135827e804d60692013581f2804d6081e01358532804d609c20135802f8207a01b306d1006cc176401b305d3006cc01bc01b30e91006cc187c01b30621006cc38a401b30643006cc20f401b3060f006cc182c01b30607006cc3ab401b30603006cc214c01b30855006cc028401b30a45006cc130c01b30011006cc02b40f49) (ReplayFast.packedGroup 3 0x157008ec0474025301090094c0fe40253049f0094c120402530c050212404260c4601098084804a6108601298208804a6083e012984ad817c202130e510084c1e440213010f0084c0424025300a10094c13540f4d011d8310804760c3e011d858780476186e011d8748804760c1a011d8304804761c52011d819d8047609ca011d805080476021e011d808e804a60c3a01298094804ae0f22012b85e0804ae1ca208428094c109c025304830094c128402530c0501fd404761d22011d830f804760c42011d87148047609ca011d805080476026e011d808780476161e011d8306804760f76011d83cd80476022a011d8329804761096011d8429804760c16011d832580476142e011d80948309a01cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d9006dc174c01b7006f006dc3a4401b70b0f006dc183401b70609006dc38a401b70d81006dc1a0401b705df006dc35d401b70d77006dc1f5401b70afb006dc0c0401b7019b006dc14ec01b702fd006dc19b401b70c37006dc0c8401b705a3006dc036c023b0e6f008ec08ec023b0241008ec0c6c023b0d35008ec0c3c023b0219008ec37a4023b) (ReplayFast.packedGroup 1 0x6dc035401b7061f006dc188401b701f9006dc07a401b701f3006dc1b4401b70b13006dc0cf401b7033b006dc07f401b7))))
def a8 : List (Nat × Nat) := [(70,0x1c507b03b81a80ce06503181740b6050823809c03f), (106,0x38a0c905802bc1500a104702180de04e), (108,0xd601c506703241600af05602a011c08002700f807802a), (109,0xe283f81dc0c905802bc1500a1047021809c03e), (115,0x6b10bf05c02c00fe07803801a808003c81b80bc05002280f8060020), (132,0x2fd03e01c00cc05602a010007803881b80cc05e028011408203e01e00c0054020), (154,0x6b10e283c010204e), (156,0xe283fc1ec0f007703241600af050823810204e), (173,0x7c83c01d80e80648304082030), (174,0x19781fc0ba05b027808203f), (184,0x77035019e0ca063027c11c04e), (189,0xe283f81dc0d406503181740b6050823809c03f), (199,0x3e01c00ce04081fc09c041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10787148041e01d6010780878041e020e01098092804260142010984108042609b60109826e804261d5e01098307804260c860109834780426117a0109845f8042610f60109830e8042601de0109807a8042619ea01098554804260f46010983ce80426097a01098089804260caa07e48077c186c01df06230077c19cc177500eb8069803ae10a200eb8337803ae113a00eb8338803ae0f2200eb8191803ae01da00eb8444803ae1c8200eb8193838fa012f0d1d004bc34fc012f0d41004bc0ca4012f02e7004bc0c24012f00970075c026c01d700d50075c03ac01df01910077c03bc0213008f0084c1154021303410084c0f74021304510084c04a4021300d30084c130c18f100ef824b803be06a600ef81f8803be08f600ef820d803be01a600ef8261831e201d700990075c026c01d700970075c0c2401d70d1d0075c214401d706610075c34fc01d70d410075c0ca401d70b0f0075c1cf401d702fd0075c169c01d70d150075c0c9401d705ad0075c03ac01df008f0077c187401df04970077c0d4c01df03f10077c11ec01df0c2f0077c034c01df0ae90077c37d401df0be30077c0bec01df0aab020d403ae08aa00eb8426803ae068200eb8325803ae07ba00eb8228803ae0c1e00eb8303803ae0c8600eb8301803ae1c9a00eb8556803ae115e00eb8337803ae020e0742806ac065c01ab073d006ac3a9401ab05a7006ac2e2401ab05b5068a402360da2008d8589802360bb2008d82e98023600de008d8310802360c3e008d80f48023601aa008d804b802360136008d8046803ae1a8200eb868e803ae157e00eb804a803ae011e00eb806d803ae032e00eb839e803ae1d4a00eb82d3803ae171200eb82da8345201b7061f006dc188401b70b0f006dc0cf401b7033b006dc213401b70341006dc192c01b70451006dc0eb401b7060f006dc181c01b700bb006dc05d401b70173006dc05e401b70643006dc180c01b70a43006dc28f401b70453006dc21dc13b1008d806a802360c3e008d83108023603f2008d80f4802360da2008d858980236067a008d819d8023603fa008d82ec802361b02008d8340802360bbe008d86bb8023615f6008d829d802360cda008d80bd80236011a00db869481c3a01ab00d5006dc187c01b70621006dc07e401b701e9006dc1b4401b70b13006dc0b9c01b7033d006dc0cec01b701fd006dc176401b7006f006dc3a4401b70b0f006dc183401b70e29006dc036c01d70aed0075c350401d70daf0075c360401d705df0075c35d401d70d770075c0c0401d707d50075c2bec01d70e5f0075c0bf401d70c370075c0c8401d705a30075c1c3c01d707510075c2ee401d70d4b0075c0ccc01d700eb0077c1cdc01df03270077c042401df00ef008ec0fb4023b0853008ec0f9c023b01490671403be161e00ef8270803ba0213060d0084c105c021308550084c104c021301490671403be0c1a00ef8261803be0f4e00ef802f803be010a00ef8077804260c0601098303804260ca60109832580426098e007a8077c130c01df07a10077c291401df0d7f0077c255c01df00030077c393401df0b2d0077c190c01df094f0077c183c109900eb82ec803ae1a8200eb8310803ae0c3e00eb80f4803ae03f200eb83a8803ae066600eb819e803ae067600eb80fe803ae0e1e00eb86a5803ae063600eb8576803ae0da200eb86bb803ae1b0200eb872f803ae177200eb86ba803ae161e00eb861b803ae1b5e00eb8180803ae0ba600eb8037803ae1d2200eb8306803ae0c1200eb8714803ae027200eb8658803ae01b200eb8671803ae0d1e00eb8460803ae119a00eb8458803ae10a600eb842a803ae0d5e00eb847f8042201b7061f006dc188401b701f9006dc176401b70e91006dc38a401b700db0075c34fc01d700eb0077c2eec166100eb82ec803ae01b600eb868e803ae10a200eb8330803ae157e00eb869f803ae0c4200eb830f803ae03d200eb8368803ae162600eb8173803ae0ba600eb8037803ae1d2200eb8714803ae067600eb8662803ae023a00eb8272803ae01d600ef8466803be08ea00ef81e5803be092600ef81b3803be07d200ef81a6803be0c8600ef8348803be1a5e00ef8307803be0c7200ef8316803be0c1600ef8757803be096e00ef8303803be014200ef8301803be014600ef8056803be147600ef82ff803be163200ef8457803be025600ef820a803be032200ef839e803be05fa00ef82d3803be131600ef8077818f2025709d30637403ae0c4200eb830f803ae1d2200eb8037803ae0ba600eb82ec803ae01b600eb869f803ae1a3a00eb855f803ae198a00eb808e803ae09ca00eb806a803ae03f200eb80f4803ae03da00eb8368803ae162600eb8587803ae0c1a00eb8304803ae1c5200eb819d803ae025600eb8050803ae015600eb8087803ae024600eb84c8803ae01d6015780ab8062606920189841f80626107a018981f2806260c1e018986de8062601ea01898261806260c1601898657806260f460189830380626030201898001806260c060a4280abc3ac402af0bfb00abc034c067d00eb868e803ae01d6015780c88055e081e015784218055e01ea066e8075c347401d7073d0075c0bf401d705a70075c345401d703250075c16d401d705ad0075c03ac02af083d00abc0f9402af0e4f00abc231c02af011304a8403ae0cde00eb8639803ae01ea00eb80758055e1112015781ec8055e0e9e015782a782aaa025706210095c1394025705d90095c3474025700d50095c187c025701e90095c1b4402570b130095c174c02570e910095c136c025704e90095c139c02570eaf0095c183c025706430095c20fc0257068f0095c2304025706910095c04a40257073d0095c3a94025702fd0095c169c02570d150095c257c025705b50095c03ac02570b890095c2aa407b9012980cb804a603220406808ec2144023b0e29008ec188c023b0477008ec1254023b034f008ec0fb4023b087b008ec2564023b04e1008ec1a3c023b010f008ec190c023b00a1008ec183c1d5d) (ReplayFast.packedGroup 3 0xab001ec1764007b0d1d001ec34fc007b0d41001ec1b44007b0b13001ec0b9c007b05d3001ec0c14007b0107001ec20fc007b083d001ec11ec007b060f001ec182c007b0607001ec180c007b0e4d001ec22bc007b00ed001ec1e8c007b098b001ec044c007b09fd001ec1314007b003d02fd403b60d1e00ed843d803b601ea00ed807680476169e00ee8089c1384022700a10089c02ac022707a30089c262c022704c30089c0bf40227040f0089c06440e79010982ec804261a3a0109869f804260ba6010980378042608aa010981ee8042608a2010981a08041e0bb2010787488041e0c420107830f8041e1512010783488041a01ab01d3006a4041e09c20107868e8041e1a82010781948041e060a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d86a0800f60652003d82e9800f600de003d8748800f60c3e003d8714800f609c2003d8050800f6021e003d8097800f6026e003d801e803b6148a00ed81a4803b606a600ed8301803b60cde00ed8303803b601da010783058041e0c86060e801ec3a44007b0621001ec139c007b061f001ec38a4007b04e1001ec0284007b0137001ec04bc007b) (ReplayFast.packedGroup 0 0xf60c42003d8273800f60bb2003d868e800f61a7e))))
def a9 : List (Nat × Nat) := [(30,0x1c507783241600af047021810007102700f8076029), (70,0x1c506482c015e0a8050823810c04e), (75,0x7783901980c105802bc150090047022c10c04e022810407e030), (106,0x3bc1c80c105d82c015e0a8047022c10c041), (109,0xe283381980ba050824010007f02700f007401e), (117,0x170067032418208003881b80c804e02680c0052011), (119,0x1dac1de0e406483040f8078), (132,0x1c507783241740b005782a011c08002700f807400a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5590083c0bcc020f0ad70083c182c020f06070083c180c020f04790083c3a44020f06210083c38a4020f033d0083c0cec020f068d0083c1594020f02e30083c1474020f05170083c1464020f00d90083c1fbc020f0e230083c209c020f03150083c09ac020f0d550083c2114020f02f10083c22c4020f00e50083c0504020f00fb0083c28f4020f00ff0083c390c020f084b0083c0244020f011b0083c2734020f00b10083c03a4020f006d0083c24c4020f08f50083c0c1c020f0b9f0083c2adc0c3500ff8310803fe028200ff8303803fe0c0600ff8726803fe1d2200ff830f803fe1c5200ff819d803fe1d5600ff835d803fe0d9e00ff8424803fe00de0a44807dc158415a500d98179803661c9a00d987148036602fe00d9859580366165a00d980c080366148a00d9836780366116200d980a083aaa018f061f0063c02b4018f02df0063c3844018f068f0063c21ec018f0aed0063c1874018f05590063c2b5c018f060b0063c181c018f06030063c11e4018f0e910063c1884018f0e290063c0cf4018f033b0063c159c018f05730063c15c4018f056f0063c15b4018f02010063c29e4018f06d30063c38c4018f0c870063c214c018f0d510063c1f6c018f032f0063c1384018f0b830063c2934018f061b0063c29f4018f0a3f0063c13b4018f00950063c2314018f00a10063c04dc018f080d0063c171c018f0b9f0063c0ccc018f05d10063c2e24018f01950540402b60c3e00ad82ac802b61d2200ad8310802b61c5200ad8663802b6015a00c787158268a015b033d0056c187c015b06210056c3a44015b0e110056c1a3c015b087b0056c031c015b00c90056c38a4015b0cc70056c04d4015b0acd0056c2bb4015b05590056c11e4015b033b0056c1594015b00ad02f4403261c5200c98598803260ac600c986638032602fe00c985a9803261b5a00c982b28032618ba0e8e8063c1884018f061f0063c38a4018f0e910063c331c018f0b310063c3844018f01350063c2b34018f068f0063c21ec018f0aed0063c1874018f0ad70063c182c018f06070063c11e4018f033d0063c0cec018f02030063c145c018f02050063c1464018f00c30063c09ac018f02650063c02b4018f08b10063c1bc4018f0ad90063c2114018f01050063c0394018f0a0f0063c1fc4018f07210063c2124018f0e030063c214c018f01ab0063c024c018f09c70063c3014159500c3828b8030e0a3a00c3828d8030e0a2200c382de8030e0ab200c386ea8030e115a00c3850d8030e0e5200c380fb8030e02ea00c3837f8030e0b0600c380de81f0a015b0e290056c2cc4015b05bd0056c158c015b0cc70056c1a3c015b087b0056c1874015b03150056c09ac015b02650056c3554015b0ae30056c22c4015b08450056c0394015b07ab0056c0444015b09930056c36dc015b07910056c0c9c015b07670056c09d418b5000b81748002e0986000b83108002e09ca000b87488002e0c3e000b819d8002e028e000b807a8002e1a02000b83d48002e0f46000b83f98002e097a000b8005802b6176200ad8281802b615fa00ad80568030e018e00c3803780d0a015b0b0f0056c1834015b042f0056c03241369000b807d8002e0c42000b80a38002e0676000b827e8002e0976000b81748002e05fe000b84288002e1d22000b830f8002e1c52000b84638002e171a000b86a98002e1c22000b83218002e001600ad8307802b6108e00ad8305802b6179600ad8303802b60c0600ad8524802b604fa0a3c8052c3a44014b061f0052c1884014b0b0f0052c1834014b033b0052c1104014b084b0052c1b04014b00c30052c182c014b01050052c1e4c014b0e05042f4022e0c42008b82728022e0da2008b82ec8022e0ba6008b80378022e1d22008b830f8022e1c52008b85878022e1b02008b83408022e0bbe008b86ba8022e1aee008b81808022e05fa008b861b8022e015a008b807a8022e014a008b82288022e088e008b82078022e011600d9826180366014200d9805581ea2014b06210052c187c014b0e290052c3a44014b006f0052c174c014b04e50052c2c3c014b0c370052c02b4014b00f50052c0354014b04070052c100c014b008b0052c3254014b0117005240356098600d583638035600be07a88056c0f94015b03dd0056c0cfc015b03db0056c0f64015b008b0056c03fc015b00110056c0284015b00ad0398402960d2200a58310802960c3e00a5858780296186e00a58748802961c5200a5806c80296014200a5846380296015600a5805980296021e00a583d4802960cde00a58266826aa007b05d9001ec1884007b061f001ec3504007b0d3f001ec3474007b0851001ec1984007b0893001ec00f4014b03390052c35f4014b0bbb0052c025c014b01470052c04fc17090097824b8025e027a0494801ec187c007b0621001ec1764007b06d1001ec2c4c007b00d5001ec0cec007b0e91001ec01bc007b05d3001ec025c007b0d1d001ec2144007b0d3f001ec3504007b0329001ec0234007b02e7001ec0cf4007b01fd001ec38a4007b0109001ec139c007b003d0052c2334014b0a930052c11d4014b03cb0052c124c014b03670052c0fa4014b034d0052c125c014b06430052c1a44014b00bb0052c34bc014b04e10052c183c014b062d0052c0284014b060b0052c0294020f01370083c181c020f09950083c180c020f031b0083c394c020f08ab0083c28ec020f04890083c0ed4020f05ff0083c0774020f07090083c308c020f0de30083c2c64020f02f10083c22bc1871003d8310800f60da2003d8589800f605ce003d819d800f60c3e003d8748800f600de003d82e9800f60bb2003d804b800f601aa003d8084800f609ce003d868e800f61a82003d8714800f6007a010781f58041e07ca010784298041e07e20107819f8041e1a5e010783038041e0c16010783078041e0c86010783478041e10f6010780768041e021e010780508041e09b2010782728041e01de01078098823ba01db087b0076c0ca401db089d0076c27c401dd) (ReplayFast.packedGroup 4 0x83c1884020f061f0083c2b5c020f060b0083c181c020f00ff0083c0394020f04e10083c214c020f0cc90083c2b2c020f00ad0083c06c4020f04df0083c212c020f00990083c1354020f02df0083c3844020f068f0083c21ec020f0aed0083c1874020f00c70083c0bcc020f06030083c3934020f0e910083c2b3c020f0b2d0083c1584020f0ddd0083c14f4020f06bd0083c355c020f0ad30083c2134020f01d90083c27f4020f02e90083c28fc020f09b70083c1aec129900ff819e803fe067600ff8544803fe017204588072c384401cb068f0072c21ec01cb0aed0072c187401cb04790072c031c01cb061f0072c156401cb033d0072c02b401cb02df0072c041c01cb0a530072c211401cb0dfd0072c22c401cb00e5007fc17a401ff0d55007fc0c5401ff05d7007fc1a9401ff0599007fc165401ff0597007fc166c01ff0591007fc163c01ff0ad7007fc182c01ff0607007fc180c01ff0e91007fc188401ff033b007fc036401ff00ff0084c2b3c021305610084c14f4021305530084c06dc02130adb0084c26f4021301a90084c1bbc02130769039a403fe116200ff819e803fe067600ff8102803fe0c0e00ff8301803fe0d1e00ff843d803fe1d2200ff830f803fe0c4200ff8714803fe05ee00ff8275803fe01fe0109874980426147e0109830d80426170e0109855a80426164a01098074804260d7208488083c031c020f0e110083c1a3c020f087b0083c2bb4020f061d0083c187c020f))
def a10 : List (Nat × Nat) := [(5,0x38a1780b804a019c0c803c81c40da04e01680a402000d), (30,0x1c507783241600af054023810c04e), (69,0x1c507703381920be05802bc15008e04001e40e204e), (75,0x7f03e01e00ce04081c009c041), (82,0xe285c019c0c805b02000e206802700d8020009), (86,0xe283e41e00ce066032013204e), (97,0x8003f41f20f007203601900c5060826410a041), (99,0xe283e41aa0ce066032013204e), (100,0x3b583e41e00cc06403141820990488210082030), (106,0x6802680f007003001680a8052026), (108,0x35897401a80c105082640fe04502080e0060004), (114,0x1c507c83381980c804c8138070004), (118,0x3ab1c0c2e00ef07203241820800388134060011), (125,0x1b60c1050027412808c), (127,0x38a0ce066032009c005), (131,0x1c507c83381980c804c819009c01c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7060c4034601a200dd82e68037601ba0a8a8056c14f4015b05610056c1564015b033d0056c0cec015b0ddd0056c14fc015b056f0056c080c015b0e210056c36d411a90091803680246159e0091829e8024605e60091856b802460c1600918303802460c060091830f80246165a00918310802461c22009183478024610f600918009802460c460091809e80246066e0091822c802460d2200918272802460ab20091807f80246117e0091851d802460bfe009187268024608f200918748802461c520091819e8024610960091808a80246012200ad804c802b609ba00ad8274802b609ce00ad8276802b6159600ad85cf802b60c3600ad8447802b6012a00ad8458802b619ee00ad818a802b60fde00ad8417818a2012b053d004ac1584012b0aff004ac0b74012b027b004ac05bc012b0a95004ac1dac012b0ba5004ac14640ac90091803680246159e0091856b802460c1600918303802460c0600918708802460d1e0091843d8024608f20091831080246118a0091843b80246147e00918230802460122009582738025609da009585cf802560c36009580b782bfa012304790048c38440123061f0048c21dc012304610048c2b5c0123060b0048c181c012306030048c231401230a3f0048c28bc012306330048c1a3c0123087b0048c004c012306230048c0454012306210048c0244012b006d004ac2b3c012b053d004ac0bcc012b0b2d004ac04f4012b0459004ac1a44012b04e5004ac1564012b08c1004ac3a44012b0e29004ac0284012b00b1004ac04bc012b0137004ac02b4012b07af004ac13ec012b084f004ac21e4012b086b004ac28141099006d8310801b61c22006d8347801b610f6006d8009801b60c46006d809e801b608b2006d8348801b609ca006d830f801b60ab2006d856b801b60c16006d8303801b60c06006d8460801b608f2006d8748801b61c52006d8275801b6012a006d8425801b60122006d808a801b60142006d8058801b60246006d8097801b6026e006d804c801b6118a006d843b801b6147e006d8230801b6015a006d83d7801b609f6006d843c801b60f6e006d827b801b609a2006c8056c211c015b087b0056c229c015b09c90056c04cc015b04630056c2124015b0cfd0056c0b84015b01a90056c186c015b0563046740266027a009982728026601220099805080266026e0099808a802661622009982e3802660a1200998463802660a060099828083252012b061f004ac3a44012b0e11004ac11e4012b0ad7004ac182c012b0607004ac180c012b00ff004ac1164012b0621004ac1a3c012b087b004ac004c012b0623004ac04f4012b0099004ac13ac012b0691004ac211c012b0e4d004ac38a4012b033d004ac1b14012b00e5004ac0254015b00930056c2124015b006f0056c2914015b00ad0071c118401c702dd0071c0b8401c7061b0071c2b3401c7050f0071c038c020f09810083c034c12d90093809e8024e09ca009387268024e1c52009380498041e136e010780508041e0f76010780578041e026e010785838041e0f36010782b98041e0ada010784dc8041e149a0107835d828fa012b033d004ac187c012b0e11004ac11e4012b0ad7004ac182c012b0607004ac180c012b0013004ac3a44012b00ff004ac1164012b0621004ac1a3c012b087b004ac188c012b013d004ac0264012b06c5004ac0394012b04eb004ac1a44012b04e5004ac38a4012b00950083c2914020f01050083c2124020f00930083c26dc020f00a10083c1eec020f01370083c0ccc020f0b070083c2c2c020f061b0083c158c18cd00e5819b80396118a00e5843b8039601be0460804ac181c012b0603004ac1164012b068f004ac21ec012b0623004ac04f4012b0099004ac13ac012b0337004ac1394012b0e4d004ac38a4012b00ad004ac1184012b00c7004ac037c012b02f9004ac025401cb0ba50072c028401cb00a904804037e0ab200df81798037e147e00df80af8037e03b200df864e8037e145e00df86f08037e104e00df86dc8037e1caa00df82b28037e04c200df86c18037e0b1e00df82928037e0cb20b728063c0bac018f06cf0063c3274147d00ad8007802b60c0e00ad8301802b601be00ad8043802b601a200ad8175802b60d9e00ad8440802b616d600ad851f802b613fa00ad817a802b602be0706804cc0bcc01330e4d004cc05fc01330b2b004cc060401330a45004cc2314013306cf004cc22c4010f00df05f54004e05e60013807f8004e15ae001383058004e0c0e001383018004e1c22001383478004e10f60013823c8004e1d220013830f8004e0c42001387148004e15da001380568004e01ca0013830e8004e05be001382698004e09920013826b8004e09be0013804f8004e0132001382708004e1096001384298004e1992001381498004e0362001385658004e018e0013822c8004e0d22001380838004e05ee001380098021e0212008780438044602fe011185958044603020111852280446118a011184588044601a2088c8063c1884018f061f0063c2b5c018f060b0063c181c018f00ff0063c0394018f04e10063c214c018f0cc90063c2b2c018f00ad0063c06c4018f02930063c137c018f084b0063c0264018f04c90063c134c018f02df0063c3844018f068f0063c21ec018f0aed0063c1874018f00c70088c0bcc022306030088c3934022304790088c3a4402230e290088c0cf40223033b0088c02dc022301070088c0bdc022301090088c021c0223017f0088c2cac02230a450088c2314022306cf0088c29ac0223003104804021e0ab2008783058021e0c0e008783018021e1c9a008783478021e10f6008784608021e16aa008780fd8021e0a96008782ae8021e14d2008787468021e109a008784248021e17fa008785228021e136e008784408021e010e08828084c182c0213084b0084c181c021306030084c3934021308c10084c1a3c021301d70084c0764021309fd0084c0744021309c10084c28fc021309b70084c1aec021308830084c021c00f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f85418023e0f0e008f80668023e0196008f84e98023e05ca008f84578023e00b6008f80358023e009a008f834a8023e102a008f84258023e05ea008f857f8023e147a008f83d98023e004a008f81778390a00db04590036c1a4400db06210036c384400db068f0036c21ec00db00130036c188c00db04e50036c0bcc00db00ff0036c2b5c00db060b0036c181c00db06030036c393400db04790036c3a4400db061f0036c38a400db033d0036c0cdc00db013d0036c01b4011f0acf0047c2cb4011f00910047c1b14011f00e50047c02b4011f084d0047c139c011f008f0049c0284012700930054c028c015300a9006ec03a401bb0849006ec01bc01bb0a45006ec034401bb0461006ec037c01bb) (ReplayFast.packedGroup 2 0x9387088024e0d1e0093843d8024e0c42009380a48024e0282009383118024e15da0a1e8048c187c012305630048c3a44012306210048c38a40123033d0048c29ac012308170048c2b3c012302e90048c09ec0123017d0048c24bc0ed5008f81798023e0c0e008f83018023e0022))))
def a11 : List (Nat × Nat) := [(9,0x7141f20ce066032013204e), (54,0xe283381980c804c81fc09c048), (67,0x4001840bc04d018007402200e), (71,0xc6855408803f41c20c104c813408a03e01e00c005e02d014808002200e), (72,0x1c508804001fa0e1067033019004e02480b402200e), (73,0x71419c0cc06402040c204e), (74,0x3f81fa0e1066032018a0c105d828013a099), (76,0x35882d80fe07903201780a804101e00dc060020), (86,0x1c506603201820bb05b828013a099), (99,0x5d02aa03841820b704c804401e004), (104,0x6b10b003e010006102f0134040011), (111,0x5d007f03e01c20cc06403141820b7050026406c01e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b0084c33ac021301090088c333c02230ccd0088c1984022306190088c2194022308410088c05240223014502564042606760109819e8042603fe010983108042615da0109800d8042601ca01098694804261056010982ed804260ba60109819c804260c3e01098345804261b32010980848044603ce01118054804461a9a011181148044615d606f48084c176c021306210084c2bb40213001b0084c039402130d250084c0cec0213033d0084c07fc02130d290084c0ce4021301090088c310c0223022901224006e15da001b819d8006e067a001b80ff8006e1056001b82ed8006e0ba6001b819c8006e0c42001b830f8006e1a96001b80888006e1a56001b812a8006e1b36001b800d804960242012585588049603ce012583b7804960e3a01258387804960af20d588090c095402430d2b0090c02a402430da90090c08cc024306f50090c1a8c0243059f0090c07a40e1d011d812a804760366011d80c1804760152011d811981dba023701b3008dc060c18c5001b819e8006e0c3e001b819d8006e03fe001b80888006e0672001b84158006e0bb6001b86958006e04aa001b86cd8006e1ce6001b86a58006e063a001b85768006e0ba6001b83108006e0136001b804e8006e013e001b87488006e161e001b83068006e0c12001b83028006e1c52001b86e08006e1a36001b86c48006e17ca001b860f8006e05d6001b858d8006e162e001b858e8006e1a2e001b81898006e0236001b83018006e0c9a001b83278006e0ca2001b83298006e006e001b800d804761166011d8489804761892011d8488804760bfe011d8023804760012011d81a2804760286090a8023c22ec008f004706384006e006e001b808e8006e0006001b800d8048617b2090e808ec2434023b0bd9008ec001c023b0377008ec050c06e9001b801b8006e0006001b849e8006e0036011d871380476008e011d8267831c202370609008dc291402370a3f008dc290c02370a3d008dc130402370117008dc194402370653008dc324c0237011b008ec210c023b0003008ec00dc023b0c71008ec3a1c023b0047008ec13341565011b82608046e001a011b85e68046e0236011d85358047600460a72808dc0f7c0237014301f04045e09820117842a8045e10a6011780068045e0986011780018045e0f0e011785e38045e1542011784388045e005a011780118045e00520117840e8045e18e2011783f48045e0f720117827a8045e088a0117809082242022b0607008ac212c022b0849008ac180c022b0855008ac214c022b0a45008ac28fc022b0a43008ac28f4022b000d05e64044e0c220113844f8044e0c1e011383058044e0c0e011384be8044e0c060113842a8044e10a6011385228044e147a0113800382f620223033b0088c0cf4022301ff0088c352c02230aed0088c2bc40223082b0088c176c022305d30088c0c34022306210088c187c0223009b0088c027c022303390088c38a4022301350088c3334022306190088c224c02230c2b0088c19840223060b0088c227c022308510088c21bc022306070088c370402230d250088c346c02230d890088c180c0223084b0088c290c02230be50088c307c022302eb0088c2c6c02230b1d0088c291402230a3f0088c00140223001b0088c18d402230a3d0088c30e4022300290088c00cc1059010985768042606760109819e8042603fe01098415804260bb6010982e980426067201098310804260c3e010986758042601ca0109807480426199e01098666804260cc20109830c8042610ca01098420804260292010980a2812b201d30d290074c34ac01d3068b0074c366401d3070f0074c1cd401d3059f037a4039610a200e5833080396112600e586898039616de00e58246803960286048e8018c176c00630d2b0018c0ce40063061f0018c0cf4006305630018c0a6c006300310072c212401cb01a90072c077c01cb00a90072c1cdc01cb09d50072c08b401cb02310072c153c01cb0a8d0072c1afc01cb0d0d0072c0aec01cb0d150072c168c01cb05df0072c1ce401cb0535036c400c6053600318303800c60c06003182ed800c61a560031819d800c6067a003180ff800c615da00318310800c60c3e0031804d800c6013a0031804f800c6067200318748800c61c5200318072800c61786003185dc800c60636003186bf800c610a200318074800c61562003180d6800c60362003180d9800c610aa00318429800c6148a00318261800c6002e00318084800c6017200318003800c6020e0031801880446008a0111802c804460f3201118476804460f420111849b80446097e01118311804461c8e067a8084c11940213014902304041e102e010785358041e05d20107851e8041e04fa0bae8074c181c01d306030074c0ce401d30d2b0074c039401d30bc30074c35fc01d30bb90074c0a6c01d305630074c027c01d30e290074c02a401d307370074c0c3c01d302590074c275401d3022d0074c08c401d303230074c291401d3054f0074c152401d305450074c2a3401d306bf0074c005c01d30d0d0074c0aec01d302cf0074c2cec01d308550074c345401d3057f0074c168c01d3028f0074c071c01d308d70074c214c01d30c030074c247c01d3044f0074c0114157900e5818280396053600e582b1803960c0e00e58301803961a5600e580f38039603d200e580f08039603aa00e580ed803960f0a00e58054803960e6e00e5851f80396109600e5842d80396061e00e5812c8039613aa00e5811680396046200e58522803960a9e00e5835f803960d5600e5800b803961a1a00e5819980396057600e5851e8039610aa00e58600803961a2a00e585d9803960c4e00e5814780396008a00e585c98214a01c705630071c0cf401c7033b0071c077c01c702a50071c1a5c01c709cf0071c080c01c70d4b05e1403760c0e00dd83018037605d600dd836780376110200dd851f80376109200dd8517803761bc200dd80bc8037603ba00dd838480376054a00dd870781c1201530a010054c34ac0e35) (ReplayFast.packedGroup 4 0x94c0494025301110094c006c025306210094c1fdc025302550094c0cec0253033d0094c07fc025305db0094c1efc02530a7d0094c21ec0253068f0094c20ac025305d30094c0c340253061f0094c02740253009f0094c0ce402530e910094c38a4025304990094c18940253046d0094c34d402530d1b0094c34c402530d990094c39b402530d130094c307c025307c10094c0e1402530d890094c2a04025303fd0094c10a4025306190094c224c0253039f0094c0bac02530b1b0094c2c5c02530b1d0094c002402530c2b0094c1984025303610094c044c0253000d0094c174419190125808880496003601258310804960fee0125812a8049606760125819e8049603fe01258415804960bb6012582e980496067201258748804960c3e012580a180496027a0125823880496093a0125868d804961a62012586cc804961cda0125860f8049607120125820080496085a012581d180496098609be8088c18840223001b0088c29f40223033b0088c0cf4022301ff0088c2bc4022305db0088c174c022303390088c3a440223061f0088c38a402230b310088c333402230b910088c1fdc022308930088c025c02230c750088c091c02230d350088c346c022308650088c2f940223085d0088c18d4022304f10088c35ec022301090088c050c0223013d0258404261722010982578042602760624800dc176c00370621000dc2bb40037))
def a12 : List (Nat × Nat) := [(13,0x38a0ff07e033410204e), (24,0xc681c507f83f41e20e0066832010204e), (35,0x5fa2e882b015003801b80c004c02000f8064028008), (84,0x4001fe0f1076034018a0b0), (110,0xc6855408003fc1e20e1060804401e004), (113,0xe284001fe0fd07883b01c20cc06403041600af), (114,0x3f01f00e0067020409c041), (116,0x10007f83e01e20ec072035019e0c8062830417c084), (131,0xba011008003f41d80cd0500124082030016808002200e), (132,0x3b483f81f80f807802040f0041), (136,0x38a0fc078033410204e), (137,0x357071416c0ae05602a013809002600e004000e), (138,0xc680b605702b015009e04e0260120020), (139,0x2fc032016c0ac05402040c0056022810407c03c01c00c004001f00e806402200e), (141,0x2000ff07883901c20c80628304130091), (142,0x10007f83c41c20de0668314182091), (144,0x2000ff07c03c41c80e106f03341900c506082c0150041), (146,0x7141f80f806682040f204e), (148,0x7141f80f806682040f804e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f81a8804be1a3e012f8646804be179a012f85c481132020703390081c0314020701010081c123c02070141024e404061a620e6c8062c10b4018b01410210402de003200b78092802de022200b78310802de003600b7853e802de10f600b782ed802de0ba600b78186802de067200b7830f802de113e00b78233802de08e200b78330802de025200b780a08192200730019001cc049400730111001cc18840073001b001cc29f40073087b001cc1a3c0073033b001cc0cf4007301ff001cc20ac007305db001cc0ce40073061f001cc00e4016f0141005bc02e4016f00b70062c0304018b048f0062c0efc018b068b0062c34c4018b0b1d0062c34641b1100c1812a80306025200c186b580ee2017300b90060c0954018301290060c20d4018301a90060c34fc1b1d00b98247802e6086600b98345802e61a6200b980d48351a016f0621005bc00e4016f0141005bc0cec016f033d005bc02dc017300b90060c0064018301250060c04440183001b0060c29f4018301ff0060c20ac018305db0060c187c0183009b0060c027c018303390060c38a4018300c10062c03140203048f0080c2cbc0203068b0080c34c40203012b0080c351c020301b301ac4031605f200c5843d803160d1e00c5804d80316013e00c5819c803161c5200c5812a803161b0a00c580948031610a200c5832180316079a00c581bd803160c1e00c58004803160c1600c58303803160c0600c5851d803161c8e00c582ff803160d7600c584b180316025600c5845980316181600c5803280316036600c580c1803161ac600c58062804060fd203948078c25e401e308ab0078c192401e30129042840306020600c1808080306111200c1809480306094a00c186968237a0073033b001cc0cf4007300b9001cc130c00730019001cc049400730111001cc18840073001b001cc29f40073087b001cc1a3c007301ff001cc20ac007305db001cc187c0073009d001cc027c00730339001cc3a4400730e29001cc127400730917001cc0dbc007303d5001cc1a2c00730d31001cc04a400730619001cc224c00730d47001cc12ac00730c2b001cc1984007301f7001cc079c007301a9001cc06cc0073060b001cc36cc0073043b001cc0d9400730607001cc0f2400730c1d001cc001c00730017001cc180c00730abd001cc28ec00730045001cc0164007305ff001cc1e8400730937001cc2c6400730039033d40066024a00198088800660c420019800d8006614fa0019843d8006606760019819e8006603fe00198415800660bb6001982e9800660c3e0019804d80066013e0019819c800661d220019871480066028a0019809d8006601e200198248800660c92001985208006608d600198345800661a62001986cc800661cda001983308006601720019805b800661a8e001981fb800660846001983088006603ee001980f3800660352001980d9800660c1e001986d980066086a001981ad800660c16001981e0800660d7600198003800660c0e001983018006602560019800c80306148600c1805e80306102e00c1853580306126a00c1817480306147a00c18524803060c5200c18331803060a660cca805ec130c017b0045005ec0164017b099b005ec28341271001982618006614820019800c802f6008a00bd802c802f6125a00bd8506824e200330007000cc1aec003304c3000cc2af400330935000cc02f4003300c1000cc19ec003307a3000cc00e4003300190409404ae000e012b835d804ae12c6012b8605804ae00c6012b806082af201e306210078c04ec01e301250078c044401e3001b0078c29f401e3087b0078c1a3c01e3033b0078c0cf401e301ff0078c20ac01e305db0078c174c01e3061f0078c026c01e303390078c3a4401e30e290078c095401e30d850078c35ac01e301290078c190c01e304690078c2aec01e30b270078c2afc01e3037d0078c0eec01e3060f0078c02dc01e30d490078c182c01e3031b0078c181c01e3012b0078c0ca401e30d3f0078c20d401e306bb0078c303c01e300f10097c214c025f0cc90097c0a4c025f01b10097c39ec025f041b0097c2714025f03530097c0c54025f00050097c24d4025f094b0097c00640cf500f1809d803c610f600f18347803c6164e00f181dd803c6106a00f1835d803c60c8600f18307803c60c1600f18303803c610a200f1804d803c6013e00f1819c803c61c5200f18004803c601e2012f842a804be1a86012f80d6804be1cf2012f8174804be1ba603528078c1aec01e309630078c302c01e3006b0078c03c4025f0a0d0445404ae0c42012b800d804ae14fa012b843d804ae0d1e012b830f804ae0672012b82ed804ae0222012b8092804ae0252012b8321804ae0c1e012b8305804ae0c0e012b8301804ae04aa012b855f804ae1a92012b818d804ae0676012b819e804ae0ba6012b8234804ae016a012b80ff804ae1ad6012b81dd804ae1b0a012b81be804ae164e012b855d804ae10a2012b830a804ae1056012b804d804ae013a012b804f804ae1d22012b8714804ae1a8e012b8739804ae1b36012b80d4804ae0366012b820d804ae07e2012b841a804ae06a6012b8004804ae0d76012b8095804be147a012f813c804be1a8a012f818a804be04be012f84a5804be003a06468095c29ac02570c070095c008c0257004505f6404a604aa01298698804a61aca012980fb8351a024b01110092c1884024b001b0092c29f4024b087b0092c1a3c024b033b0092c0cf4024b01ff0092c20ac024b05db0092c174c024b030d0092c187c024b009d0092c027c024b03390092c3a44024b0e290092c1efc024b07f70092c0954024b01250094c04a40257013b0095c2e140257049b0095c11bc025706190095c224c02570d350095c346c02570d310095c366402570e6d0095c30ac025706610095c307c025707c10095c0e1c02570d890095c2a04025703ff0095c10ac025703a10095c0bac02570b1b0095c2c5c02570b1d0095c0024025703630095c044c0257000d0095c17441919) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb980a0802e6017200c183248030604aa00c186c28030601820103851b8040e06f6010380788040e002e0103818a8040e04be010380028040e12960103800e8191a00730339001cc1004007303ef001cc05040073012901fa40026016e0009800c80026024a00098088800260c420009800d8002614fa0009843d800260d1e0009819d80026067a000980ff800261056000982ed800260c3e0009804e80026067200098748800261c520009801c8002602060009818e8002604aa000986c280026025200098060800260172000986b58002606f60009832180026083200098182800260012012f8307804be1ce6012f814f804be035a012f86a1804be1cf2012f833a804be1b26012f8174804be02aa) (ReplayFast.packedGroup 2 0x9819d80026067a000980ff800261056000982ed800260ba600098310800260c3e0009804d800260672000987148002600360009853e8002610f60009830a800260d1e0009808880026024a000982ad8002600320009805b80026016a00098004800e6007200b986cc802e6052600b980d8802e61cf600b98428802e6093a00b981a8802e60cc2))))
def a13 : List (Nat × Nat) := [(4,0x1c507e033410204e), (94,0x11107f03800fc07d03781900c003801800bc05a029), (98,0x7f03f01c00ac04081f008202c), (120,0xe0410007c83c41c80cd06081fc0c005f02a013808201f), (128,0x4001e20e406783341820ad), (148,0x10007c83c41c80e10678334182041), (149,0xaa806e024811408203e01c00bc05a029010007c022004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4980038012601ee004980138012612aa004984998012614ea0049802481b2200ef014b003bc052416f900698667801a60cc200698308801a60c1e00698305801a6109200698426801a610960069842e801a601360069804e801a6013e00698714801a60c3200698420801a60296006980a4801a612ee006985c0801a60d7600698610801a600d20077803b8020e0106011184d0804461432011183d680446199208b88081c32dc020700b90081c1864020708410081c052c020701490257403060c4200c18019803060c3e00c1865d80306001200c182ed80306067200c1819e803061a4a00c1801c80306017200c1865b80306199e00c1830c803060cc200c1843280306108200c180a580306029204ae801cc158c007305bd001cc1adc007305b5001cc2dd400730d15001cc167415390033830f800ce0012003382b1800ce06760033819e800ce03fe003382ed800ce067200338310800ce04ee00338019800e6048e0039869a800e60d86003980f9800e603ee0039804b800e6007200c185cb803060b7a00c1836b803061b2200c1868a80306044200c184d38030615d600c181228030616ea0a9c804bc34c40f090039801c8025e0c3e009780048025e04ee009780198025e048e0097819d8025e067a009780ff8025e1a6a009782e08025e0ba60097819c8025e1a36009783a58025e0af6009782bc8025e17ca009783108025e0d86009780fb8025e1056009782ed8025e03d2009786af8025e17720097818a8025e0306009780be8025e02f2009780f98025e15e2009781868025e013a009787488025e1c520097809a8025e01720097830c8025e1126009786158025e0cc20097831a8025e0c160097844f8025e0c0e009784248025e0c06009785218025e147e0097851e8025e148a0097804b80306000a00c1826080306005200c1800b8030610aa00c1843880306054200c183b98030605d200c182a783432017300b90060c051c0183013f05c2402e6122a00b9809e82df2016f06c1005bc14fc03810097809a8025e0c420097830f8025e01360097804e8025e1d22009787148025e14860097851f8025e147a009785228025e0982009780068025e012e00b78305802de109200b78032802de125600b78425802de0a7e08d68032c005c00cb0bc70032c130400cb002f0032c008c00cb0065005bc250c1935009780068025e0c26009787488025e0c3e009783108025e1c52009783138025e13de009784d28025e17ce009780118025e01ae009785998205a0073061f001cc002400730277001cc00cc00730247001cc0cec0073033d001cc07fc00730d35001cc1704007305d3001cc0ce400730d1b001cc1d2c00730577001cc15ec00730313001cc2f9400730621001cc1b0c007301f7001cc20ac007305db001cc07a400730d5f001cc2ee400730183001cc05f400730179001cc07cc0073031d001cc158c0073009b001cc02740073009f001cc3a4400730b0f001cc183400730e29001cc00e4012f007f004bc272c012f06b7004bc29b4012f0327004bc08a4012f0545004bc3454012f0245004bc090c012f0aeb004bc0ca4012f05a7004bc0bac012f05d5004bc30b4012f0115004bc192c012f0097005bc02dc01730603005cc290c01730a3f005cc28f4017301170522402de0c1200b786f2802de0ca200b78472802de0c9a00b7851f802de147a00b78013838e2012f0609004bc2154012f064f004bc210c012f0de5004bc1944012f0a43004bc2914012f0003004bc324c012f0037004bc131c1d0d007f83e4801fe13ae007f81118091200730277001cc0a8400730773001cc272c0073054f001cc276c0f9100338004800ce04ee0033830f800ce0ac60033819d800ce067a003380ff800ce1056003382ed800ce0ba600338310800ce01360033804e800ce013e0033819c800ce1d2200338714800ce00320033809a800ce0c8600338307800ce108e00338305800ce0c0e00338301800ce006600398187800e6045e00398118800e61bde003983b3800e6139600398522800e60a9e003982de800e606660039800d800e61a960039815f800e6057a00398426800e61a2e0039801c801fe11d6007f85d7801fe1bbe007f818a801fe0af6007f851e801fe1486007f8260801fe134a007f85f3801fe000a007f857c801fe00fe0097842a8025e05d6009786868025e0dc6009780f38025e06020097866b8178a0073022f001cc272c007302bf001cc352c00730333001cc09dc00730563001cc1d9c0073054f001cc07a4007301f7001cc05e40073017d001cc2f0c007309df001cc350418010033830f800ce067200338004800ce00320033809a800ce0c8600338307800ce0c1600338303800ce0c060033819d800ce067a003382e9800ce108e0033805a800ce04ee0033818e800ce03fe003382ed800ce0c420033804d800ce013a00338714800ce00720033819b800ce15da003386a5800ce1c0e0033872c800ce0b82003380f4800ce02f2003380be800ce0302003380c1800ce109a0033818a800ce17860033851f800ce147a00338521800ce0e9600338522800ce004e003386a0800ce134a00338189800ce106a00338017800ce00660097803f8025e002e009785778025e1c96009783cb8025e14f6009783338025e09f20656801cc187c00730339001cc002400730019001cc04d400730643001cc183c0073060b001cc181c00730603001cc174c00730847001cc09dc0073031d001cc0cec0073033d001cc07fc00730621001cc006c007305bd001cc363400730d85001cc1b5c00730d6b001cc1dcc007306c3001cc356c007305c1001cc290c00730a3f001cc21540073017d001cc2afc00730a45001cc0c5400730d21001cc001400730a3d001cc04fc007302c5001cc0034007307e9001cc11540073002f03654006e012e001b80a38006e027e049a800cc09dc0033033b000cc0cf4003301ff000cc176c0033029b000cc240c00330255000cc364c00330ab1000cc1dbc00330d45000cc15d41675) (ReplayFast.packedGroup 3 0x661000fc2194003f09f9000fc26c4003f0cbb000fc0cec003f033d000fc07fc003f0339000fc040c003f0dc1000fc34a4003f0009000fc3964003f0bb9000fc077c003f0611000fc183c003f060b000fc181c003f0603000fc0784003f0a3f000fc01a4003f0077000fc2124003f084d000fc07a4003f01e7000fc212c003f030d000fc227c003f082b000fc026c003f009f000fc38a4003f0b7d000fc2dec003f06bb000fc0124003f041d000fc3044003f0b41000fc0d54003f0dbf000fc0bc4003f001f0041c236c01070c930041c17ec01070e390041c053c0fbd004985bd8012610920049830380126066a00498714801261992004985d080126166e00498429801261172004981cc8012606aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83858c8020e0d76008384268020e1096008382638020e061a0083844f8020e13f20083819d8020e067a008380ff8020e1056008382ed8020e0c420083830f8020e01360083804f8020e1d22008387148020e10aa008386088020e182e008385a08020e11b6008386df80d5a003f0621000fc187c003f0e91000fc176c003f0033000fc333c003f) (ReplayFast.packedGroup 1 0x8383308020e1362008386828020e0c22008383078020e0c16008383038020e0c06008380198020e079e0083851d8020e0bfe))))
def a14 : List (Nat × Nat) := [(12,0xe284001fa0f1070833819a0c1), (13,0x3f81f00f0067020409c041), (15,0x7141f00f006682040e004e), (25,0x1c5070833410204e), (28,0x8003f41f20ef072033418a0c1), (36,0x31a03f41e00e006783341820b005702b414008403c81c00c0049022810407c03b01b80c003e00e), (50,0x2e8046407c03c01800bc04001f00e806402200c), (52,0x39f03e01e00e407003041740b605702040c805402080c003e004), (59,0xe7e0f807802040c2041), (63,0x1fc0fb06f03681a00cf066831817404e), (65,0x6ec0e283e019e0cd05d02d81600ac05002040f006e030013805e01f), (75,0x4001fa0f1072033c19a0b0), (91,0x7b02f81760b804b024006c010), (92,0xe7e0fe07c03c0102041), (96,0x38a0f0077833410204e), (129,0x7f03e01e00e407002040c8041)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x796803fc05e400ff086d003fc1dbc00ff0315003fc0c6400ff0d23003fc09ec00ff0261003fc15ec00ff0a3d003fc290c00ff05c3003fc130400ff0885003fc0bd400ff002f03c0401860d1e0061800480186140600618305801860c0e0061830180186067a0061830f801860c42006180a0801860cc200618324801861d32006185228018601360061804e80186013e0061819c801861d2200618714801860676006182df8018601760061802280186075e006180bc8018610da006183b7801861c1a00618137801861a460061813d8018605d600618130801860af60061851e801861486006182e180186001e006182608018605ea006183e58018610e20061851080186000603de8022c22ac008b06cf0022c011400c3017d0030c060400c30a3d0030c290c00c3000f0030c301c00c300cd060a401160d9e00458436801160ede0045818c801161a460045813d8011604c20045851e8011614860045800783052006706210019c007c006701410019c0ce400670bb90019c04cc0067087b0019c00240067061f0019c026c0067009d0019c3a4400670e290019c0cf40067033b0019c1b44006700330022c1a2c008b0d310022c3664008b00310022c07dc008b01ad0022c06a4008b01b30022c3654008b0db30022c0d5c008b047d0022c1924008b03f30022c10c4008b03cf0022c128c008b041f0022c0da4008b03bd0022c2a24008b06910022c1984008b00170022c34b4008b06110022c237c008b060f0022c182c008b06070022c180c008b0a3b0022c17fc008b0b190022c254c008b00630022c01ac008b09d30541400ce0da200338310800ce027e00338004800ce0c3e0033804d800ce013a0033804f800ce067200338748800ce067a0033819d800ce09020033865b800ce17020033863b800ce15120033805d800ce1ce20033869a800ce1b2a003386b4800ce1b16003385c5800ce02f2003380be800ce07020033821b800ce06ba003381e1800ce07360033800b800ce12f200338007800ce180e0033806683052003f0621000fc0ce4003f0bb9000fc04cc003f087b000fc1a3c003f0009000fc187c003f009d000fc027c003f0e91000fc0cf4003f0487000fc0db4003f0b85000fc0f4c003f05bf000fc2a24003f0691000fc1864003f046f000fc30ac003f06d1000fc182c003f0607000fc180c003f0a3b000fc17fc003f0b19000fc007c006701030019c12bc00670d350019c365400670d690019c2e2c006701790019c05f400670a430019c0d8c006703c70019c28f4006700d306034007e0672001f85dc8007e0d16001f86988007e1b32001f81ff8007e0062001f80d68007e003e042a8018c34c40063068b0018c35340063071b0018c0a3400630297068a4007e0986001f804d8007e013a001f804f8007e0672001f87148007e03ee001f80d48007e0366001f86ca8007e1b66001f821c8007e06c6001f82548007e078e001f800b8007e142a001f80228007e00b2001f80318007e126e001f84148007e12c6001f80308255a001306210004c187c0013009f0004c0ce400130e910004c38a40013033d0004c0cec001305d30004c176c0013082b0004c07fc00130009000fc00cc003f001f0018c0a6c0063007f0018c00c4026f068b009bc34c4026f0d99009bc0404026f0097009bc2d6c026f0735009bc07dc026f01e7009bc06cc026f0323009bc2ee4026f0db3009bc0444026f0611009bc1984026f0893009bc04cc026f087b009bc1924026f0149009bc0504170901338311804ce027a061c8098c147c0e05012f83a2804be0e26012f82bd81d22024b02e90092c0034024b0a3d0092c2e3c024b027d03554041e0986010780038041e020e0125802281e8a0223060f0088c211c0223060b0088c181c022308490088c180c022308550088c214c02230a3f0088c2914022304c30088c001c022300170088c1e8c022300450083400c60c4200318019800c600fe0031808b800c6003e00318004800c60ba600318088800c60c8600318018804960c1e060a808bc1a3c022f08b1008bc21ec022f0149031140446031e0111824d8044602920490803fc002400ff001f003fc0a6c00ff0033003fc187c00ff0563003fc0cec00ff033d003fc07fc00ff05db003fc174c00ff0621003fc027c00ff0339003fc3a4400ff0331003fc2bb400ff055b003fc16f400ff0dab003fc00e400ff0809003fc2e3c00ff06b7003fc1ec400ff09d5003fc208c00ff071b003fc1cd400ff0273003fc079c00ff01a9003fc06cc00ff0323003fc354400ff0d17003fc1ddc00ff00c1003fc01fc022300f70088c190c0223060f0088c211c0223060b0088c2704022306070088c180c022308530088c215402230a450088c28f4022304c30088c001c02230a610088c017c0f4500f7819c803de0d1e00f78458803de10f600f780a083102018305810060c15dc0eb1001f80198007e0c3e001f80048007e0ac6001f819d8007e067a001f80ff8007e0bb6001f819c8007e0c42001f865d8007e0182001f800f803de0ab600f782de803de1b5600f7806b803de045a00f78139803de044e00f7868b803de048a00f782c0803de0aee0758806bc16f401af0adf006bc1d9c01af0d15006bc08bc01af0229006bc269c0489008386658020e1b120083811781d9a003f0621000fc00cc003f061f000fc32ec003f0009000fc0cec003f033d000fc07fc003f082b000fc176c003f030d000fc026c003f0339000fc3a44003f0e29000fc333c003f0661000fc3414003f0611000fc2194003f09f9000fc26c4003f089f000fc183c003f060b000fc181c003f0603000fc040c003f0dc1000fc34a4003f0bb9000fc3964003f084b000fc079c003f01e9000fc077c003f01e1000fc2124003f0a3f000fc01a4003f0077000fc007c010701470041c188c010703cf0041c128c01070a3b0041c34b4010705ff0041c260c01070b190041c1aec01070083006bc332401af0b37006bc214c01af08b9006bc0d5c01af0007006bc035c11a1) (ReplayFast.packedGroup 3 0x9b0002c0274000b009f0002c3a44000b0e290002c0cf4000b033b0002c007c000b013f0002c0504000b00330002c1594000b0a030002c144c000b02e30002c219c000b060b0002c1984000b0c750002c181c000b06490002c3a64000b0d310002c093c000b06030002c34d4000b0a450002c391c000b00610002c1174000b00b50002c18c4000b007f0002c0ecc000b08ab0002c1b3c000b01370002c07dc000b017d0002c0604000b071b0002c28f4000b0a430002c0a74000b0c070002c0014004708550011c02fc004707e90011c008c14d501378436804de0ede0137818c804de04de01378691804de04f60137831b804de04c20137851e804de005201378521804de0982013783c0804de006a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x787148001e03ee000780be8001e03060007838d8001e1522000781c88001e148a0007814e8001e052e000781918001e10aa0007868a8001e001a000782d08001e051e000781468001e047a000784298001e08be000781758001e000e001f826182a82000b06210002c0ce4000b0bb90002c04cc000b087b0002c1a3c000b00090002c187c000b) (ReplayFast.packedGroup 0 0x1e0c06000781278001e1a62))))
def a15 : List (Nat × Nat) := [(2,0x38a0fd07c03901a80cf05f02040f004e), (3,0xbf010007f03f41e20e4070837819e0cc06082840fc04e0260104070030), (4,0xe2833410204e), (24,0x2000fd07883901a80cf0648314160084), (34,0x7023579740aa810007e83841bc0d006081fc0a804d02280f8078038018007c022004), (63,0xba010007e83841bc0d006082f813e04901e00e0040011), (65,0x10007e83d01dc0e406f035019e0cd06282f011c04e), (96,0x2000f907a035c18e0b8), (107,0x10007e83e41dc0e406f037019e0cd06282f017004e), (123,0xd620ee07203801bc0d405f02040f0041), (131,0x2e804001fa0ec06682800d004902080e006002d014808002200e), (136,0x68608003f41d80cd06402b81580a8050027812006802080e0060020), (139,0x6b107c0380102041), (146,0x5d008003f41e20cd05000b402200d), (151,0xf807003501900b80500264128088), (152,0x1900a8048023c112084), (153,0x76b07f03e0102041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4180998010610f600418324801060292004180a082e12004305190010c1474004305130010c077c004301d50010c320400430add0010c2bdc022900058310800160c3e000580008001603d2000580f28001603ce000582b18001615e2000580048001601360005804e80016013e0005819c800161d220005871480016067a0005800280086199e00218259800860cc2002183088008610ca002184fc800861362002184338008610ae00218307800860206002182b2800860c16002186e0800861a52002186928008603be002180f08008603aa002186d1800860c0e0021842580086109200218426800860c060021826380086147e002185228008600d20021803b80086004a002186bc80086004200418521801061926004186e18010611fa004180a38010616f60041833d801060c5200418452801060082005b82958016e0a66005b86528016e00ea09408010c0134004301e10010c182c004306070010c180c00430a3f0010c0754004301df0010c008400b7005b0030c2c4c00c3065d0030c148c00c3054d03a24016e0a2a005b829b8016e048a005b81038016e0426005b856881c9a009b02170026c147c009b02450026c14dc162500218305800860c0e002184298008610920021830180086148a0021800b80086109a0021842580086098e0021802d800860042004d8026801860db600618389801860e4e0061806980186147a006181778018605e2006185bd80186004e0061847e80186115e08708010c182c0043084b0010c158c004302130010c098c00430ce90010c0914004306450010c0af4004305370010c08940043058d0010c161c004300210030c1d3400c307d10030c17e400c30b590030c153c00c3067d033b4016e0ac6005b81748016e001e005b851e8016e0db6005b84698016e04ea0ce88027c28fc009f0a430027c324c009f0bd104a0400960c1600258303800960c060025851f8009610920025800b80096109a002584258009603d2002580f28009603ce0025804d80096013e0025871480096061e0025810c8009604360025810e80096003e002580128013e1992004f84298013e009a004f80078013e147a004f836d8013e1486004f86498013e17a209408026c182c009b06070026c214c009b08490026c005c009b06030026c212c009b07830026c2f34009b00730026c290c009b0b5f0026c0bc40e4d00258305800961092002583038009610aa002584e08009600220c88800fc0bf4003f075f045c40016026a00058310800160c3e000580008001603d2000580f28001603ce000582b18001600120005819c800161c520005819e800161b2a00058346800160aca00058501800160a22000582898001610ce0005828e800160a2e0005828c800160c160005833080016145600058449800160172000586e0800161a4a0005865f8001618fe000580ef800161bf20005856e8001615ee0005808a80016167a000580ac81c8a000300090000c18840003061f0000c026c0003009d0000c027c000303390000c3a4400030e290000c0cf40003033b0000c2ee4000301330000c21ec0003068f0000c0014000301470000c04f4000301490000c0004003f00b9000fc0f44003f0c75000fc1284003f0483000fc0dac003f0619000fc1844003f09b1000fc219c003f0d35000fc16fc003f0c2b000fc211c003f0e71000fc2e2c003f060b000fc3654003f0d69000fc0d7c003f0607000fc05e4003f017d000fc0e0c003f0603000fc0f14003f039d000fc28ec003f000f000fc1304003f05ff000fc2c64003f0d8b000fc301c003f06cf000fc2124003f00cd000fc032c003f077f000fc00b4003f0067000fc374c003f0c9b000fc214c003f0025000fc2044003f0cc9000fc0134084d0001831080006000a000180a480006027a0001819c800061772000180998000610f6000183478000600120001830f80006013a0001804f800061d220001871480006067a0001819d800061a620001800f800060b7e00018544800060002004f80fb8013e0076004f82b28013e1406004f82358013e16f2004f83fc8013e0c16004f81278013e02f2004f80be8013e0302004f81a38013e0c0e004f838d8013e1522004f81d88013e071e004f81bc8013e064e004f814e8013e052e004f80078013e0982004f86038013e10aa004f868a8013e019a004f81478013e0efe004f81f18013e00b60998801dc0cf4007706d1001840006067a0001830f800060c42000187488000606720001804f80006013a00018004800061772000180998000610f60001834780006000a0001809e8000602920001800f800060d2200018544800060b7e000186988000601360001871480006067600018011800060c920001823580006094e0001852080006108200018330800060da200018125800061a5a00018308800061b3200018018800061b660001825b800060c1e000181fb80006035a000180d4800060366000181e0800060c1600018211800061092000181ad800060d9e0001800880006098600018019800060e6a0001819380006052e0001844b800060c560001802c8000600d600018027800061506000183c3800061ba6000184b1800060d2a00018457800060002003b81bf800ee0a12003b8425800ee0196003b840a800ee0bf6003b8461800ee05ea003b80b0800ee1586084c8019c130c006700110019c0c8c0067028d0019c2a840067063d0019c22bc0067003b0019c013401a9002386988008e1a6a002381278008e1b2a002384368008e0ede002382b28008e1a46002382898008e04c2002382bb8008e048a002385fa8008e184a0023814b8008e0e6a0023834981bd2003f0d31000fc2ee4003f0e29000fc18bc003f047f000fc183c003f0d35000fc093c003f060b000fc181c003f0603000fc001c003f0d95000fc21b4003f076f000fc1594003f0e99000fc117c003f0d23000fc1444003f0513000fc2914003f0261000fc15dc003f0245000fc08f4003f0c25000fc01fc003f0765000fc0a5c16b5) (ReplayFast.packedGroup 3 0x5b81048016e042a0a7e8002c16f4000b055b0002c158c000b033d0002c1444000b06d10002c376c000b0d4f0002c074c000b01c90002c072c000b0a770002c1dec000b074f0002c1f64000b0005002dc1b7400b70593002dc1bdc14fd000582de800160ab600058698800160eee000586ec800161aa2000584d3800160eb6000583f080016110e0005815781d1a0003061f0000c158c000300090000c0ce4000306210000c38a40003033d0000c0004000b01e70002c0794000b01e90002c001400b7003b002dc008c00b7068d002dc159400b70117002dc219c00b70517002dc146400b709e5002dc198400b7012f002dc182c00b70041002dc078400b70dc1002dc008400b70253059e401061126))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x580f48001603ce00058000800160b7a000582ad8001615da000582b18001600120005819c80016067a0005802d800160aca000586ed80016000a006186a7801861c460061865482d4200b7055b002dc158c00b70dab002dc16f400b70bbb002dc2c2400b70d79002dc016c00c302450030c14dc00c30a5f0030c196c00c3058b0030c161c0dad) (ReplayFast.packedGroup 0 0x58310800160c3e))))
def a16 : List (Nat × Nat) := [(0,0xe283f41f00e406a033c10204e), (2,0x1c507e83901a80cf05f82d810204e), (15,0x31a03a01700b0057022006e027), (16,0x31a03fc1e20c506082fc1780b6058028013c09804a024010a020), (17,0x8003f41f00f107203841a80cf066031414004e), (18,0x19701a20c9062830417e0ba05b02b813c0810268104060011), (25,0x3961c5caa80f1074832409a03c01c00c005e02d014808002200e), (29,0x1c508003f41e20e406a033c1920b0), (32,0xdda0fe07c0380102041), (38,0x1dc0de068033c1920c5047822410804e), (39,0x174016c09e04c010407603701800a404c011), (45,0x10007f03f41f20e406a033c1980c9062830416c04e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15583a58055605660d1480a3c0184028f062100a3c0004028f089300a3c3334028f0d1300a3c2dbc028f014b00a3c21ec028f064900a3c093c028f0d3500a3c34c4028f000900a3c0ce4028f061f00a3c051c02ab071d00aac2ffc02ab01e906844052e0c46014b80a18186a028f006100a3c1884028f000100a3c224c028f0ccd00a3c34c4028f000900a3c0ce4028f013900a3c093c026d01398449804e61a26013985b7804e60c9201398343804e610f6013980a18188a026f0d35009bc179c026f076d009bc15ac026f0587009bc2bac1339006180008018600120061819c801861d220061830f801860c42006187148018615da00618598801861a6200618030804de0cc201378002804de1a6a01378127804de00e601378148804de1aa201378145804de0196013782f3804de0ad6013781128267201970d210065c097c0197022504ce401ce049e0073869a801ce1a620073838c801ce0e6a00738403801ce03ee00738373801ce0bc2007382d8801ce16520073838e801ce04be099c8030c188400c3061f0030c38a400c30e910030c000400c30b310030c34c400c3055b0030c002400c3009d0030c0ce400c3033d0030c184400c308670030c215c00c3060f0030c159400c30af50030c1a2c00c30d990030c182c00c30d9d0030c1cd400c308070030c181c00c301f70030c079c00c301a90030c06cc00c303270030c215400c306030030c214c00c30db30030c212400c30a450030c24ec00c300110030c28fc00c300170030c016400c307870030c374c00c302e50030c290c00c3026d0030c2bcc00c3055103894001614fa0005843d80016112600058324800161a26000580a080016028a05fc8000c0024000303390000c18840003061f0000c0cf4000305630000c0004000b0aed0002c156c000b05bd0002c36ac000b00050030c016c00c3068d0030c159400c30ddb0030c219c00c305170030c198400c300730030c018401970a1b0065c167c01970d150065c032c026f00d3009bc1ddc026f0dd9009bc37ac026f02c1068b4032e0c3e00cb82b18032e0b7a00cb819c8032e14be00cb85c18032e0ab600cb850d8032e001200cb87488032e04f600cb86918032e0b0600cb80608032e1bd600cb83948032e0d6600cb805f8032e0ef200cb81618032e026a00cb83a78032e140600cb82d98032e0b5a00cb83058032e13d200cb811d8032e048a00cb83038032e05ea00cb81758032e02b200cb81878032e0c0600cb842a8032e148600cb851e8032e17920a448030c01cc00c303230030c002400c3033d0030c187c00c303390030c000400c30aed0030c016c00c305650030c219c00c306610030c145c00c305110030c156c00c305bd0030c158c00c30ddb0030c1a3400c300050030c36ac00c30e910030c188400c30e290030c0c5400c302b90030c032c00c30d4f0030c1b1400c301370030c348400c3025f0030c09ac00c3026f0030c371400c30061009cc2b7c0273058b009cc0c0c02730cc9009cc1a7c027308e1009cc345402730c29009cc04d4027309a7009cc168c02730aeb009cc280c0273023b009cc06fc0273030f009cc0a240273060b009cc0bac02730683009cc28b402730607009cc0be402730cef009cc180c02730e43009cc3024148901378000804de00e60137815c804de064601378004804de067a0137830f804de067201378576804de00b6013782b2804de10ce01378330804de0a320137828e804de000a013782ad804de0ac6013786d5804de0b7a01378198804de1d2201378310804de1c5201378069804de1a62013785b3804de1aa201378145804de01ee0137852f804de052e013786ec804de140601378160804de0b7201378305804de1a2e013786aa804de0dc601378303804de0aee0137842a804de0c0601378429804de047601378122804de098601378521804de05d6013780ac804de061e013785ed8291201a70cb90069c187401a7013f0069c050401a70a9303244032e067200cb803a8032e017e00cb865c8032e0c3a00cb809f8032e028200cb854981922017f05bd005fc1ddc1aa100b5852f8196a00eb05bd003ac20dc1a410073819e801ce00120073830f801ce067200738000801ce15da0073802d801ce0aca0073828b801ce0a3a007382ad801ce0b7a007382b1801ce1bb600738002801ce1b5600738198801ce0c420073804e801ce1d22007383f0801ce153a007382bc801ce1a2e00738034801ce1a9e0073853f801ce106e0073841d801ce058a007384d3801ce0b4a007382d4801ce0dae007383a7801ce01ee007383b0801ce0b0e00738193801ce14060073811d801ce048a00738305801ce05d6007380ac801ce061e00738303801ce0dda00738301801ce10a60073814e801ce147a00738522801ce10aa007385d9801ce001a0073802c8266200d30a9d0034c1f8400d305790034c345c00d305650034c144400d3055b0034c16f400d305630034c376c00d30dab0034c0ac400d301bb0034c345400d305ed0034c2e0c00d30a5f0034c0b0400d30d230034c1d3c00d30dd90034c1d1c00d305ad0034c209c00d302450034c39f40dd9005b82ad8016e0ac6005b86d58016e0b7a005b85dd8016e1612005b83ba8016e00b600698158801a61a2a0069852f801a6048a00698109801a6042a07168002c187c000b00010002c156c000b05630002c0ce4000b0dab0002c16f4000b0aed0002c0024000b06210002c0cf4000b01e70002c07a4000b00050034c019c00d305650034c2eec00d30b090034c1dd400d302b10034c345400d30a5f0034c091400d302130034c08540e2d006780e88019e03ae006780ec8019e0b7a006782ad8019e0ac60067819e8019e0a26006783688019e0a360067828e8019e0a320067857b8019e1bb60067856e8019e036e006780da8019e153a006783ac8019e104e006780308019e0ad60067812f8019e0e820bbc8030c16f400c305630030c1d1c00c30d170030c371400c30d230030c0b0400c307670030c35440db9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14780a58051e10f6014780048051e06720147830f8051e1126014786898051e199a014785b78051e1a62014783248051e049e0147809d8051e028e0159848e805660e32015984038056603ce01598373805660b5e0d08809dc344c02770b71009dc2e140277013b03124051e00c2014783108051e0002014784498051e199a014786898051e16de014780a58051e10f6014783248051e049e0147869a8051e1a62014780048051e06720147830f8051e067a014786e08051e028e0159810f805660d1a015982b28056602aa015983b78056602ae015983a9805660e1e015982c48056603c6015980f08056603aa0159856e81cfa02af059f00abc15e40f99015580f4805560302015584a3805560e1e) (ReplayFast.packedGroup 2 0xa2c3334028b061900a2c33ac028b084100a2c0524028b014502564057e1a4a015f86948057e1af2015f81228057e0a6e015f82db8057e0b16065a80acc349402b3068b00acc1cd402b30d4d00acc201c02b301e700acc1b9c02b305af06844051e0c42014780008051e00c2))))
def a17 : List (Nat × Nat) := [(0,0x7141fa0e406a033c10204e), (2,0xdda0fe07e0380102041), (45,0x8003f81fa0f9072035019e0cc064831418204e), (48,0x7141f20e406a033c10204e), (51,0x38a10007f03f41f20e406a03301820bf05b82c0140085), (52,0x10007e83e41d00e406a033c1980c8062830416e04e), (57,0x10007e03e41e20e807203841a80cf066030409c041), (58,0x2000fd07c83841b20bb), (90,0x8003f41e80da066032c17808a), (95,0x2000fd07c83c41d20bb), (101,0x3e41dc0eb07303841bc0d9068033c19004e), (105,0xdda0fe0780380102041), (155,0x8003f01dc0e907083601a80d0067833019004e), (156,0x6ed0e283f01f00e00660320102041), (157,0xe7e0fe07e03e0102041), (162,0x7e03e01e00e407002040c8041), (163,0x1bb438a0e406a033c10204e), (165,0x76b07e03e0102041), (170,0x4001fe0f807883b81c80e106f03641a80d00640304142041), (171,0xf807b83a41b20b6), (172,0x10007f83f01e20e8072035019e0cc0628304108041), (175,0x1fe0fb07203501a00cf066032418c04e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8576800ae1a96002b80a5800ae0ac6002b854a800ae1732002b872c800ae04f6002b8427800ae173e002b8567800ae005600e380718050e10920143871c8050e1596014380d68315201c701a90071401e61802007980d683152005f03390017c29f4005f01330017c158c005f0a950017c02241a4500018004800060c3e0001831080006013a0001819c800061d220001871480006067a0001819d800060002002f82c7800be0b36002f82ec800be13e6002f8102800be0b2a002f82cc800be0cc2002f8449800be005e0079803c8050e14fa014380028050e0276014386be8050e10f60143869a8050e0ab6014382f48050e14fe014386fe8050e1a9a0143874c8050e049e014383478050e1a42014380fb8050e035a014380d48050e03620143852d8050e0ede0143870b8050e0c16014381388050e0c0e014383e08050e0c060143842a8050e10a6014382e88050e147a014385228050e1486014380068050e00060c8c803cc00bc00f30001003cc27cc00f30661003cc224c00f3033d003cc166400f30595003cc0cec00f30205003cc176400f3059b003cc164400f30009003cc0ce400f30621003cc187c00f30563003cc31a400f30a95003cc162400f30d17003cc1f2400f30089003cc04cc00f300b9003cc21ec00f30d4d003cc1a3c00f301f7003cc06a400f30e15003cc296c00f3060b003cc010400f30e99003cc09ec00f1008982ad8294a00f30d35003cc38a400f30d4d003cc093c00f301f7003cc06b400f301b1003cc21b400f30261003cc1f0400f305d1008a400be0002002f84f9800be0cc2002f819e800be0b32002f82ca800be0b2e002f819d800be040a002f82ec800be0b36002f8004800be0672002f8748800be0c42002f830f800be15da002f8694800be00c2002f82b1800be18d2002f854a800be1cb2002f8199800be0286002f809a800be199e002f852d800be04f6002f803c800be054e002f80178022603ee008980bc8022603060089866e83002005f00010017c050c005f01350017c296c005f060b0017c187c005f06210017c3a44005f00090017c0cf4005f059b0017c1764005f033b0017c0814005f05970017c1664005f05950017c27cc005f06610017c2bb4005f00610017c158c005f03390017c2a54005f0d290017c3964005f0c690017c0ccc005f0ccf0017c01e4005f02a70017c2124005f02cd0017c0b4c005f027b0017c181c005f06030017c28f4005f084d0017c2e64005f0d170017c0c64005f009b0017c0274005f009f0017c00bc0113086d0044c08e4011302370044c0944011307710044c0bc4011301490044c361c011301650044c28fc01130c010044c212c011300270044c3324011308330044c022416bd0149830180526148a01498714805260f82014980a4805661c120159869c8056619ba0159817a805661c72085480a4c28f402930a3f00a4c2bbc0293002700a4c005c0293003503c7400be04f6002f8305800be0c0e002f8301800be147a002f8426800be1a2e002f818c800be0ac6002f818a800be0506002f8130800be0af6002f82bb800be005e01498121805261c1a0149866b80526016a01498577805260a760149829880526010201498371805261382069c8017c182c005f06070017c180c005f0a430017c28f4005f084d0017c2c6c005f0b1d0017c2914005f0c010017c2bbc005f03030017c3154005f002f00a4c33bc0293000303f4401e604f6007985cc801e61a2e0079818c801e61a52007982c8801e600f20149814180526050a01498130805260aee0149812280526184a0149829b808f200f30563003cc2e6400f30d17003cc182c00f3084d003cc01e402930d2900a4c052402b301e900acc077c02b301e100acc21b402b30cdd00acc0944180101498303805260c06014982b1805261a520149804f80526067201498714805260e1e014982f980526056e014982c1805260f8201498521805261096014986a7805260aa6014982ab8052603e6014984298052610da0149812880526148a0149800180526028e0149858e81c22028f0a3d00a3c290c028f04c100a3c2bbc028f0a3f00a3c00bc18e100798303801e60c060079851e801e61a520079804d801e6013a0079819c801e61c52007980f8801e603ee007980f3801e60e1e0079815b801e61096007986a7801e6098e007982a9801e605de007983e0801e61b0e0079851f801e6004e00798407801e60102007880a1c0cf40287000100a1c16640287059700a1c187c0287062100a1c0024028705d900a1c1654028709f300a1c198402870aed00a1c018402870b9900a1c345c0287033900a1c158c02870c6900a1c0ccc02870d2900a1c39640287033b00a1c08140287009b00a1c02740287009f00a1c2c3c02870d4d00a1c2474028702a300a1c079c028701ad00a1c06a4028701b100a1c045c02870e9300a1c1c3c02870a5b00a1c34dc0287032f00a1c0adc0287057900a1c160c0287060b00a1c2134028709c100a1c212c0287097d00a1c33b4028704c700a1c01ec0287008906484018611260061809c80186123a0ccc8000c0024000303390000c18840003061f0000c0cf4000300010030c01840287014700a1c19840287086500a1c27e40287086700a1c21740287056500a1c050c0293021b00a4c087c0293021500a4c052402b30d2900acc349402b3015f00acc091402b30d0900acc1d4c02b301e700acc07a402b3059f00acc1c7402b30d1500acc051402b305b1038d405260672014983fb805261a6a014986cb805260eda0149818b805260b0e0149843180526048a01498277805261a62010880a1c15940287085d00a1c0ce40287014900a1c1fdc02870d3500a1c39c402870d9700a1c0c5c0287086300a1c13bc0287010900a1c34c402870d4d00a1c07dc17e1010985c8804261af6010980848050e02860159809e812c20293056500a4c0ce402930d2900a4c34940293015900a4c051402930e7100a4c365c02930bf100a4c07a402930c4300a4c057c1a11) (ReplayFast.packedGroup 3 0x2580ef8009603c2002580ed80096004a014984fd8052610da0149812e8348a00430d4b0010c187c004305630010c00ac004300010010c0024004303390010c188400430e290010c0cf400430d2b0010c31fc00430bc30010c079c004301e50010c07a4004301db0010c038c004301430010c2b5c0043068d0010c15940043060b0010c1444004305170010c37e40041014386e48050e1a4609fa8071c2e2c1d31002b8000800ae0012002b8310800ae0c3e002b804d800ae0672002b8748800ae1c52002b819e800ae0bb2002b82cb800ae0b32002b8623800ae18ae002b823c800ae0126002b8305800ae0d1e002b809a800ae1162002b8319800ae0c0e002b843d800ae1d32002b8301800ae005e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe290031c212c00c700630040c0bac010307090040c3304010305830040c0bd40103070b0040c2744010303330040c02041065006383038018e1c52006385fb8018e0f060063842a8018e00c6014986648052612fa07ac8016c003c005b0c4b0016c005c005b002d03c140096171600258305800960c0e0025830180096148a0025819c8009603d2) (ReplayFast.packedGroup 0 0xc706210031c187c00c7009b0031c027400c703390031c3a4400c7))))
def a18 : List (Nat × Nat) := [(0,0x1c506a033c10204e), (16,0xe283fc1fa0f1070835010204e), (18,0xcb80ff07e83841bc0c9062830417e0ba0408134082030), (21,0x1c5072835010204e), (22,0xb805002680ec06002f010007c03a011), (23,0x3b583f81ca0e10628304102041), (48,0x37687141fe0fc07c03b01d00cf0660320102041), (49,0x6340e283fc1bc0d706a02f816c0ae050027c10206e02e014009c03b017807402200c), (60,0xcb80f107603941820bc05d02b813c09c04801e8082030), (68,0x2000f9072835c18a0c1), (113,0x7e83c41c20de0660314182091), (132,0x38a83f81f80f807802040e4041), (161,0x8003f41e20e106f032418a0a0), (163,0x174013c09c04c017008203b01c00dc040008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf78305803de116200f783fc803de027a00f7843d803de0c0e00f78311803de0c0600f782ad803de0b7a00f786d5803de002600f78726803de148a00f78521803de1bb600f7802c803de061e00f7802f803de00d600f786a7803de011e00f78156803de00ce0b548047c16f4011f05630047c1f84011f0d070047c0a0c0ecd006b805f801ae00ea07e0802fc05e400bf017d002fc28fc00bf0c07051e401660066005980fb801660cbe0059854880166052e0d508019c20140067086d0019c09bc1a410011830f8004600c6001182b180046002e0011801580046000200118428800460cc200118004800460c420011804e8004606720011819e800460da20011801280046010200118008800ce008200338198800ce0ab6003382de800ce1b5600338584800ce052200338579800ce1b360033874d800ce0e6a003380f3800ce035200338193800ce1a0e0033807b800ce106a0033841e800ce0c8600338307800ce0c1600338303800ce109600338301800ce10a60033842a800ce148a00338521800ce12760033802f824f20023033d0008c187c002303390008c00ac002300630008c0204002306d10008c005c002300010008c2144002300090008c18840023025b0008c2c0c002301330008c21ec0023068f0008c20f4002306430008c2a240023060f0008c182c002306070008c180c00230e470008c2914002300110019c0bac006708810019c1b3c006708490019c28fc006701a906e640046067a0011830f8004606720011803180046004a00118000800460c420011800b80046001200118368800461606001180998004610f600118347800460c8600118307800460c16001183038004610aa0011841e80046005600118040800460c060011852280046002200338428800ce1c8e0033812d800ce1b3600338429800ce0cc200338348800ce0c7200338617800ce096e0033804d800ce013a0033804f800ce1d2200338714800ce067600338019801660e6a0059854880166064e005980d48016612760059841a8016600b2006b8047801ae1ba60a428019c0204006706070019c180c00670a450019c0094006708550019c0a34006700330035c345400d708490035c0a5c00d701a905054018e002e006380008018e10a2006383308018e1126006380048018e0672006383108018e0c3e0063853e8018e000a0063809d8018e10f6006383478018e1c22006381488018e04ce0063812d8018e124e006386688018e03ee006386e38018e0e5a006382be8018e0b0a0d16800bc00ac002f0001000bc2144002f0661000bc224c002f0009000bc0ce4002f0621000bc187c002f033d000bc2bb4002f00170031c039400c7014b0031c333400c70d4b0031c21ec00c70d2b0031c1a3c00c70e110031c096c00c70d970031c008400c7005d0031c282c00c707350031c07dc00c7021f038e401760ad6005d82f0801760dce005d8163801760ea6005d853381f32004301ad0010c201c00430a0b0010c0a3400430299068a4005e15da001780158005e0002001784288005e0cc2001780048005e0c420017830f8005e01360017804e8005e0672001787488005e1c520017819e8005e00420017808b8005e199e001787088005e107a001783218005e1a56001783688005e1512001783078005e0c16001783038005e0c06001783008005e004a0017842a8005e0102001785228005e0022001780b08005e05f20017800b801760352005d80ef801761cc6005d8505801761786005d842980176064e005d814b801760636005d8261801761332005d868a8017600ba0063802c8018e051a006385088018e1522006381878018e1506006385d48018e05d6006383678018e1486006386d78018e1aee006386e58018e16320063835e8018e0602006384268018e15c20640800bc187c002f0339000bc00ac002f0aed000bc0004002f0851000bc1984002f0621000bc0084002f0ccf000bc34ac002f0117000bc190c002f060f000bc182c002f0607000bc180c002f0161000bc0cf4002f0009000bc3844002f0025000bc2154002f083d000bc0204002f0a45000bc0044002f0691000bc2a24002f06d1000bc026c002f009d000bc3a44002f0e29000bc20d4002f0159000bc018c002f005d000bc0164002f006b000bc340c002f001700b3c392c02cf0a3b00b3c1e2c02cf078300b3c285402cf078700b3c1e3402cf05ff00b3c0c3c02cf048b00b3c192402cf04bd00b3c0bf402cf050300b3c2c6402cf0d9b00b3c34bc02cf063b00b3c2a1402cf095f00b3c17ec02cf097d00b3c0c9402cf028d00b3c082c02cf02b5069d405861afe0161851f8058603c20bc280acc182c02b3056300acc0c0402b309c100acc22d402b301d500acc0afc02b30e5900acc073402b3075100acc15141b3d0149817e805260eb60149861f80526056a097c8040c06cc18d5006384148018e0d8e006384298018e05f6006382ab8018e0362006384ee8366a004b01ad0012c0a7414150021801580086000200218004800860c420021830f8008601360021804e80086067200218748800861c520021819e800861a960021872c8008600420025809a800961c220025841e800960c86002585c5800960c1e0025830580096109a00258303800960c060025852280096004a006385e18018e0652006386a08018e106a006380318020602f2008180be8020603020081851f80206147a0081852180206004e0081800b80206001e0081870e80206191a0081866480206000608528031c008400c701350031c000400c7002b0031c0ce400c70d4b0031c0cf400c7061f0031c188400c70e910031c396400c700090031c384400c7083d0031c190c00c7060f0031c009400c70bc30031c350400c708350031c0ca400c70b8b0031c182c00c706070031c180c00c70a450031c213400c70e290031c27ec00c703190031c09ec00c70d230031c28f400c7025d0031c003c00c7086d0031c0c3c00c702110031c00b400c70a3f0031c018c010302b70040c059c0ee1) (ReplayFast.packedGroup 3 0x6610031c224c00c700090031c188400c7061f0031c026c00c7009d0031c027c00c703390031c3a4400c7033d0031c0cec00c701350031c35f400c70cbb0031c02e400c70e110031c20f400c706430031c158c00c7055b0031c36ac00c70b090031c2a2400c700bb0031c183c00c70b9d0031c00cc00c7060b0031c2afc00c701790031c181c00c7013f0031c0ed400c706030031c2a4c00c703cb0031c0d9c00c7034d0031c28ec00c700450031c17fc16310011800b800460056001180008004600120011830f800460c420011804e80046013e0011819c800461d220011819e8004600c60011819a800460ac6001180088024e1c220093856b8024e01fe00938049803de0aca00f7850f803de0d1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45801580116001200458708801160c3e0045819c8011600c60045800880116177600458099801161c8e0045843d8011604b60045819d80116067a0045841e801160176004585448011601360045804e80116013e004587488011601c6004580a180116148a0045855f8011602f20045809e80116008a03b68031c005c00c700010031c214400c7) (ReplayFast.packedGroup 1 0x116000200458321801160c1e00458305801160c0e004583018011610a20045831080116002e))))
def a19 : List (Nat × Nat) := [(8,0x38a0f1077035010204e), (11,0x1c507f835010204e), (16,0x10007883b81c80d006483141820ad), (18,0x8003f41e20ee06483141820ad), (25,0x1fa0f907083781a00a0), (34,0x35807141fa0e106f035010204e), (44,0xfd07c83c41dc0e106f0340182041), (46,0x4001fe0fc07c03b81da0e406f036c1980ac), (47,0x2e815501c20c105081400780380180064022004), (49,0x1c5078035010204e), (53,0x4001fa0f907883841820bb), (64,0x10007e83c41dc0e40648314182091), (71,0x2000fd07c83c41d00e407083441820b7), (164,0xc680ff07703a01ce0c605802b8110027), (172,0x197038a10007f83f41dc0d406082b815802b), (176,0x5d008003fc1fa0ee072035018201e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa03000bc3844002f0e91000bc1884002f00170013c06c4004f028f0013c2a44004f02530013c009c005709c30015c2944005701df0015c078418010027819e8009e0676002780008009e03fa002780048009e0022002785018009e109a002783058009e1c22002781018009e0402002783108009e0c3e0027804d8009e013a002780f48009e1ae20027847c8009e116a002784258009e1a9e002782638009e1c6e0027803d8009e05f60027804282b12002f033d000bc0cec002f0001000bc07f4002f0009000bc0044002f0a03000bc182c002f0607000bc15c4002f0339000bc15bc002f069f000bc2154002f061f000bc279c002f084d000bc158c002f0767000bc0c9c002f0c67000bc0ccc002f0e11000bc080c002f0201000bc15cc002f0621000bc026c002f009d000bc214c002f0a81000bc130c002f0553000bc38cc002f0d4f000bc076c002f00170013c07dc004f0c4d0013c2b14004f08b50013c021400f5001780048005e067a0017819d8005e0002001780fe8005e0022001787088005e0402001786958005e0c3e001780ed8005e0672001785e78005e0502001782b88005e0ade0017834f8005e13ce001782b18005e18ce001781998005e1406001787488005e0c42001784e18005e0352001780d98005e14a20c00800ac15b4002b0571000ac156c002b0e2b000ac38c412c10011819e80046067600118000800460402001182b7800460ae20011819c800460c420011830f800460d1e0011809a8004610f60011800a800460ac6001185378004600220017868a8005e1c620116800ac1884002b0a7d000ac2bb402950011830f8004600020011851780046067a0011809a800460676001180fe8004600120011874c800460d1e0011843d800460402001182b6800460ade001182b8800460c420011804e80046013e0011819c800461d22001182b18004618ce001183b38004614de0011834f8004606660011868a800461c62001180998004614660011840580046173e001187308004601fe00118565800460c1600118303800460c060011872680046148a0011851f8004601ba001180088005614a200158439800560e5e0015856780056061e001581558005605aa00158603800560be60ad48008c187c002300010008c28bc00230e610008c182c002306070008c180c00230a3f0008c0cf40023033b0008c07f4002300090008c18840023009b0008c027400230e910008c38a40023017d0008c060400230acf0008c2b54002304c10008c253c002300270008c0034002300510008c229410e100018004800060c420001830f8000601360001819c800061d220001819e8000600020011801580046002e0011803180046002200158194800561a7e0015800a801160d1e0045843d8011614fa0045830e801160266004582b1801160282004582ad801160b7a004585dd801161b5600458458801161bb60045856b8011601fe004582b28011601c600458035801160a8200458183801160c1600458289801160a3200458426801161a9e0045830380116109200458301801161c9a00458522801161102004580228024e0066009380fb8024e02f2009380be8024e15ee0093851f8024e159e009380138305a008b02a900474005600c60015800880056002e0015801580056000200158428800560cc20015800480056067200158310800560c3e0015870880056002a004580208011617760004800ac0024002b0001000ac3844002b0063000ac005c002b0851000ac1984002b0893000ac0ce4002b0621000ac187c002b025b000ac0054008b013b0022c156c008b02910022c099c008b0cd10022c28dc008b01f70022c371c008b072d0022c15f4008b0585068b40056001200158000800561c22001580318005604b600158321800560c1e00158305800560c0e001583018005606760015819e80056107a0015805d8005615120015836880056005600158008800561a7e0015841a8005606520015800b8005610a200158310800560c3e0015804d80056067200158748800561c52001582b1800561776001580998005610f60015872380056008a001586f080056147e0015835d8005601260015800a80336148a00cd800e80336147a00358434800d60aea003586d0800d61a2e003582a88386a003b031b000ec1854003b001d001ac1cb4006b0319001ac348c006b0d33001ac20e4006b0c85001ac00a4006b0a43001ac2464006b003503cb400760636001d818a800760aea001d8134800760c8e001d852180076003a09a8800ac180c002b0851000ac04cc002b0e47000ac3784002b0a3f000ac1aec002b031b000ac21ec002b0615000ac158c002b025b000ac026c002b009d000ac0ce4002b0e29000ac0054019b013d0066c033401ef072d007bc0c5401ef0575007bc368401ef0269007bc345c01ef0647007bc154401ef0a43007bc007401ef0e1b007bc26a4072d00cd842880336063200cd813d803361a4600cd81cb80336107200cd8007803360052095c800ac1aec002b025b000ac180c002b0851000ac38a4002b00150066c290c019b02690066c1cb4019b03190066c09ec019b0d230066c0e4c019b08390066c003c019b002904ae4005605da0015835d800560ac60015871480056181e0015844d80056002a00cd8066803de1ba600f783c3803de182a00f78429803de05ca00f78452803de072600f782ab803de199200f7814a803de036200f78173803de04f600f783ae803de0dbe00f782a681daa012700630049c00ac012700110049c34fc012700010049c20d4012706430049c183c0127060b0049c181c012706030049c2144012706210049c005c012700090049c38440127061f0049c0ce401270bbb0049c04cc01270e470049c20f401270a890049c011401270de10049c28fc012706bb0049c0c6c0127009b0049c02740127009f0049c3a440127033b0049c2afc0127017d0049c0604012701830049c04f4012703930049c290c01270a450049c003c01270c070049c03341829) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x563000bc319c002f0767000bc29bc002f0333000bc0c9c002f0d15000bc0054002f0041000bc333c002f09e7000bc34ac002f069f000bc2134002f0855000bc005c005705470015c1554005701e50015c155c005705590015c07c400570e330015c212c005708530015c130c005700270015c01bc00570b170015c2d1400570bb70015c2914005702fd0015c0634005706d90015c14e400570b6d00274009e109a002783058009e116a002785628009e010a007a800bc0cf4002f0001000bc15c4002f0339000bc15bc002f069f000bc0cec002f0201000bc34ac002f061f000bc279c002f0563000bc29bc002f0d15000bc1d9c002f0327000bc319c002f0333000bc07f4002f0009000bc0044002f) (ReplayFast.packedGroup 2 0x2f033d000bc0cec002f0001000bc07f4002f0009000bc0044002f0a03000bc182c002f0607000bc180c002f0e11000bc281c002f0661000bc080c002f0201000bc15bc002f0571000bc159c002f0621000bc187c002f009b000bc0274002f0339000bc3a44002f))))
def a20 : List (Nat × Nat) := [(0,0xe2835010204e), (8,0x358871410204e), (10,0x10007c839c1aa0c80628304082030), (11,0x1c507e838010204e), (14,0x1c08d5e5d008003f41c20df06a03401920a0048815008203e010007c03a00e), (19,0x19701740ae05601e80d804101f00f0064024), (26,0x2000fd07883841be0d405e028013a091)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x380068000e0c3e0003816b8000e0ac60003819e8000e0676000380018005e00de001780d28005e03be001785dc8005e0bb6001781028005e152a001785538005e18fa0017813d8005e0322067c8001c18840007061f0001c3324000703030001c00340007027f0001c3964000702d70001c158c000700010001c3a4400070b0f0001c1834000706090001c38a40007033d0001c0cec000700170001c163c000705910001c0c7c0007059b0001c1764000705db0001c0814000705970001c166400070c690001c2a5400070cdd0001c2e64000703330001c0c640007027b0001c348c000701f10001c07dc000701e70001c06ac0007002b0001c0c3c000702830001c0114000705150001c200c000707d70001c013c000706e30001c0ba40007052d0001c14ac00070d390001c3394000700370001c1b1400070003002bc326400af0063002bc180c00af098d002bc391400af0607002bc138400af060b002bc192c00af0a5b002bc139c00af00570042c2334010b00a10042c231c010b010f049f4018e147a006385218018e09820063827180142006f01f7001bc07c4006f0cc9001bc0c0c006f0b0f001bc1834006f0609001bc38a4006f0d4f001bc3184006f02ef001bc1f04006f0727001bc0bc4006f00370031c193400c707ff0031c28f400c704df0028400de161e00378306800de1c5200378270800de00a20037851e800de0c0600378722800de0ca60037801b8328a00a304eb0028c296400a300a700504013e0c42004f830f8013e1992004f82c78013e0b22004f819e8013e0b36004f82ed8013e0676004f81028013e0b2e004f80d58013e008a004f828a8013e0fae004f82ec8013e1006004f80f38013e03ee004f80f88013e0002004f87488013e161e004f83068013e1c52004f81808013e0a6a004f829c8013e1a72004f86728013e0006004f86a78013e19c6004f86308013e0c06004f84298013e05de004f83e08013e147e004f851e8013e09c2004f83938013e09d6004f80508013e05e2004f80538013e0162004f83c08013e16be004f80148013e189e004f84308296a0007061f0001c188400070b0f0001c183400070ce50001c06ac000701e70001c07c400070cc90001c0c0c00070aed0001c000400070e910001c1b14000702b70001c33fc00070c990001c1c3c000703070001c0ca40007004f0001c181c000708490001c180c000708530001c291400070a430001c13840007000306534013e0002004f87488013e0c3e004f83108013e161e004f83068013e0c12004f83058013e0c96004f852d8013e09ce004f864f8013e0d1e004f84668013e00f6004f86788013e10f6004f80868013e178206228022c19f4008b07d10371400ae0c3e002b82b1800ae067a002b854a800ae1a46002b813d800ae0b32002b819d800ae040a002b82ed800ae0b1e002b8436800ae0af2002b8130800ae0af6002b82bb800ae0f82002b8630800ae1a9e002b8362800ae037e002b83eb800ae0a2a002b8292800ae016a0242800bc09fc002f02d7000bc158c002f0bb9000bc079c002f01e9000bc3654002f0011000bc1594002f0e7105ae400460a260011828e800460a320af68006c187c001b027f0006c3964001b02d70006c2bb4001b05630006c0004001b0e910006c1884001b0e290006c2c3c001b033d0006c0cec001b05670006c15c4001b056f0006c07fc001b01fd0006c15b4001b02010006c080c001b0a2f0006c1a9c001b0a1d0006c1d9c001b0a6f0006c35b4001b0d250006c0c3c001b02510006c07a4001b01810006c0c9c001b06dd0006c2f3c001b0d5d0006c25a4001b0cc90006c27ac001b00090006c182c001b064b0006c280c001b04e70006c1a3c001b08c10006c2334001b00a10006c21ec001b010f0006c188c001b05c50006c1ab4001b00f5034c400260c0e00098425800260c0600098429800261986000985228002600060a428000c3a44000306210000c187c0003033d0000c0cec000303390000c0024000300010006c15c4001b056f0006c07f4001b02010006c080c001b00110006c3844001b0a030006c182c001b06070006c180c001b00170006c28bc001b000d0015c158c005707670015c29bc0057002b0022c28cc008b080b0022c3494008b06a70022c09fc008b084d0022c1b74008b02510022c2874008b0cc90022c2914008b01e90022c0604008b08530022c2f3c008b0d5d0022c212c008b097d0027400ae067a002b830f800ae0c42002b8748800ae0672002b8000800ae0676002b80fe800ae0402002b8006800ae0ac6002b82b7800ae0ae2002b8537800ae1a2a002b800a800ae18ce002b800b800ae145e002b8004800ae0022002b8501800ae0c16002b8708800ae140e002b8330800ae1126002b8101800ae0ad2002b8714800ae174a002b83e4800ae0172002b80f9800ae03d2002b80fb800ae02fa002b80c0800ae0306002b86b0800ae1a62002b8127800ae0d3e002b8548800ae051e002b82d1800ae0b3e002b808a800ae0a7e0b0c8006c187c001b00010006c005c001b0a2f0006c0cf4001b033b0006c07f4001b00090006c0044001b0a030006c182c001b06070006c180c001b0e110006c281c001b06610006c224c001b02030006c0804001b056d0006c15c4001b05670006c1884001b009d0006c0ce4001b0e910006c38a4001b002b0006c2e94001b013b0006c35f4001b01f30006c07a4001b01f70006c05f4001b01810006c060c001b06d30006c38ac001b07590006c0054001b024f0006c2a5c001b0a3d0006c290c001b0a450006c3544001b08530006c1f6c001b02990006c16bc001b05b30006c000c001b0b890006c3134001b08550006c00341919002b800b800ae0012002b819e800ae0676002b8000800ae03fa002b8008800ae1c22002b8503800ae0cc2002b8449800ae0c42002b8576800ae10160ccc800bc0004002f0a07000bc1984002f033d000bc0cec002f01fd000bc0024002f0621000bc005c005700050015c2bb40271) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe290021c2c3c00870c370021c0284008700ab0021c1834008706090021c3304008707090021c336c008702f50021c0bc4008706030021c193400870ae70021c30d400870ca30021c1944008700430563400de13c60037861b800de0c1a00378304800de022a00378325800de193e00378301800de0c9e00378328800de17be0652800bc000c002f000d000bc187c002f027f000bc3964002f02d7000bc158c002f0621000bc0cf4002f033b000bc01bc002f01df000bc0a9c002f0bb9000bc3424002f070f000bc163c002f05d9000bc176c002f0205000bc1664002f0a95000bc0af4002f0b17000bc348c002f02b7000bc1604002f0ca1000bc02d4002f0485000bc1454002f07ed000bc1f540cfd) (ReplayFast.packedGroup 2 0x870d4f0021c0cf40087033b0021c0814008705d90021c09fc00870aed0021c000400870e910021c187c008706210021c38a400870b0f0021c1d8c008705f30021c1f0400870cb30021c3184008701f30021c00dc00870b1d0021c3a44008706210021c278c008700010021c187c0087))))
def a21 : List (Nat × Nat) := [(0,0x71410204e), (1,0xe283fc1fa0f0070833c15a04e), (4,0x63405b02a013c09c04c024010004101f00e0060020), (6,0xe283fc1fa0f0070835419e04e), (8,0x3141780ba05802b815a085), (11,0xe283fc1fa0f0070833c15e04e), (21,0x1c508003f41ca0e106f03681a80d006782f81740b805702a014004e), (27,0x32f02e816c0ae05602a013c09c04c024010007a02e0104060020), (33,0x1c508003fc1e00e5070835019e0cc05f02f01740b605702b015009c04801e80b804e), (40,0x10005c02080f8070030010007402800c), (49,0xba009c04c02000b804101f00c004000c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbaf000bc272c002f0767000bc0ccc002f02bd000bc0b44002f054f000bc0cb4002f0d17000bc277c002f0ddf000bc30dc002f0c01000bc32cc002f060f000bc189c002f00a1000bc190c002f0123000bc1a3c002f08cd000bc21ec002f0b05000bc1e7c0c45000f816b8003e0ac6000f86338003e05aa0a1c8006c352c001b0e070006c27ec001b06eb0006c38040ac90003830f8000e05ae000385768000e0ac6000383108000e067a0003813f8000e001a0003800b8000e0006000f854a8003e1a4a000f86e08003e1772000f863f8003e03ce000f80f28003e03d2000f86ca8003e0bee000f83978003e125e000f82b28003e0a22000f828b8003e14ee000f83ec8003e1bf2000f837c8003e0e96000f82bc8003e0aee000f83a98003e0eb6000f815d83452000700170001c187c0007027f0001c3964000706210001c2c3c000700030007c30dc001f000d0007c0b5c001f0aed0007c158c001f00010007c3a44001f060d0007c38a4001f033d0007c0cec001f03190007c09dc001f027b0007c348c001f026f0007c003c006f0309001bc079c006f01e5001bc07a4006f01e1001bc076c006f0d95001bc1f1c006f0d4f001bc00ac006f00370021c163c0087031f0021c166c008702050021c165400870c690021c31840087096b0021c1b84008703330021c0bbc008707c10021c3004008702610021c313c00870a5b0021c298c008706330021c21840087068f0021c2304008708cd0021c0c3c008706cd0021c12d4008706230021c1394008700a10021c029c0087010f0021c0114008700850021c19a4008706990021c2124008706510021c217c008700f50021c192c008706030021c215400870e4d05ee400de0c3e0037872c800de1a9e0037818c800de0c4200378587800de186e0037816b800de15da003782b1800de000200378748800de0c1a00378304800de1c520037819e800de1a4a003782b2800de1bb600378288800de0a2600378711800de14ee00378165800de0eca003783e9800de19660037808a800de006e004383a98010e0142004383058010e1bae004382868010e0566004382c08010e021e004385018010e1bce0043864f8010e1a5e0043811e8010e0d1e004384668010e0c06004383268010e061e004384af8010e127e06508015c187c0057033d0015c387c005702510015c05441c15000f81378003e04ee000f800b8003e001a000f830f8003e04fe000f872c8003e05ae000f83108003e067a000f819d8003e1772000f81028003e001e002b80c1800ae1636002b8128800ae02a2002b80f8800ae035e002a8007c187c001f02d70007c0cf4001f05630007c0034001f0bb90007c31a4001f03330007c1664001f05950007c166c001f0d230007c0c4c001f026f0007c09ec001f02770007c0c64001f00170007c000c001f027f0007c3964001f0e910007c1884001f000f0021c14540087020d0021c1f2c008700b50021c012c00870c010021c313c00870a5b0021c01ec008701f30021c07dc008702870021c0a14008708010021c090c00870043004ec148c1a21007b8007801ee0c3e007b816b801ee067a007b82b1801ee001a007b85dc801ee18d2007b8199801ee0676007b8102801ee1a46007b813d801ee04ee007b818c801ee002e007b8001801ee04fe007b872c801ee00f6009d86a7802760086009d82ab8027618c2009d83e08027604c2009d80b180276029e0726803dc1b1400f70555003dc0adc00f70169003dc270c00f70a5d003dc061c0ec5004b80bc82b02001f061f0007c0b5c001f033d0007c158c001f000d0007c2ee4001f0c690007c0ccc001f033b0007c0814001f0d230007c09ec001f02770007c0c64001f00170007c000c001f027f0007c3964001f000f0025c012c00f7017906734012e0c3e004b816b8012e04fe004b86918012e0ac6004b872c8012e001a004b80018012e002e004b818c8012e04ee004b813d8012e1772004b819e8012e18d2004b81998012e001e004b815b8012e0e1e004b81948012e0aaa004b83628012e0b32004b82ca8012e0b2e004b819d8012e040a004b82ec8012e0b36004b82c88012e0b1e004b81378012e0c42004b85878012e186e004b85768012e0002004b87488012e0c1a004b87148012e19ca004b86008012e189e004b852d8012e0d1e004b84668012e10c2004b843d8012e0c46004b82728012e0142004b80578012e0166004b804e8012e03ee004b80c08012e18a6004b80498012e19fe004b837e8012e060e004b862f8012e0c0e004b83288012e0c96004b8025801ea013b0b0f004ec1834013b0ce5004ec1554013b0d23004ec09ec013b0319004ec270c013b0763004ec015c013b0715004ec1d84013b02fd004ec024c013b009b004ec180c013b0a43004ec00a4144d009b83068026e0c0e009b83288026e0c96009b80258172a00530a3f0014c00a414790093861b8024e0c1a009383048024e10aa009383278024e0c0e0093864f8192a010b0b0f0042c1834010b09b50042c36f4010b07910042c03cc010b0e4f0042c03e40811005782aa8015e13da005781308015e02ca005782a18288a001f033d0007c1654001f033b0007c0814001f05d90007c166c001f058f0007c1884001f061f0007c2c3c001f0c370007c2bb4001f00010007c3a44001f060d0007c1824001f06050007c38a4001f09e30007c353c001f07cf0007c010c001f05570007c1bf4001f0c610007c1d84001f01f70007c0bbc001f07c10007c0b94001f016d0007c05ac001f0d870007c298c001f0c010007c0c3c001f0c4f0007c296c001f068f0007c22f4001f08bf0007c2184001f087b0007c28e4001f06230007c1394001f00a10007c029c001f00a30007c0114001f077d0007c1e24001f04bb0007c0bac001f004f0007c334c001f07810007c003c00af064f002bc335c0809004f834d8013e0c82004f858c81b3a008b061f0022c1884008b0b0f0022c1834008b06090022c1814008b0e290022c244c008b05e50022c00a40f01) (ReplayFast.packedGroup 3 0x3784b7800de0b860037829981f2a002f09e3000bc32cc002f085b000bc158c002f0b0f000bc1834002f0e29000bc005c006f0cc9001bc1b8c006f0009001bc0c04006f060b001bc192c006f0ce3001bc23ec006f0627001bc214c006f0449001bc112c006f094901b94005e10b6001785878005e0c1a001787148005e186e001786008005e0142001783078005e0c4e001780878005e0c86001783478005e119a0017843d8005e160a09b48006c158c001b02d70006c2a54001b085b0006c38a4001b0b0f0006c0c24001b01e70006c07a4001b01df0006c0784001b01d50006c076c001b000f0006c352c001b0e070006c0034002f09fb000bc1cbc002f0231000bc095c002f022f000bc0c54002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17854a8005e0676001782e98005e03fe001786a58005e1c0e0017872c8005e0e5e001785e18005e061e001781188005e04ae001781178005e0652001786a08005e175e001784e58005e0ece001781998005e05760017815e8005e059a001782a78005e0a92001782a28005e1a2a0017868b8005e0b4e001786ef8005e0af6001785868005e002e) (ReplayFast.packedGroup 0 0x1783108005e1d22001780008005e15da001780018005e001a001782b18005e05ae))))
def a22 : List (Nat × Nat) := [(1,0x7141fe0fd078038419e04e), (6,0x1fe0fd07c03c01c20dc06703141820bf0400138082030), (7,0x7f83f41c20d5062830417e0a0), (11,0x7141fe0fd07803841b80cd062830414004e), (20,0x5d004f02700b601b), (21,0x7142000e106f035019e0cc058028012204e), (34,0x1c508e033019009e04e02400b805b02700f0028010), (37,0x3841bc0c105f027c134087), (39,0x16a038a0cc064027813801c009004401e004), (43,0xff070835c1820be05b8280132036), (66,0x35885c01980c806082b815808c04001e40e206e0320140082030), (73,0x32f02e815809e04e026010005c02080f806002c), (77,0xcbc5f909702e815c06e01f00c005a026)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1890 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1890 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1890 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1890 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1890 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1890 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1890 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1890 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1890 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1890 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1890 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1890 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1890 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1890 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1890 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1890 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1890 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1890 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1890 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1890 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1890 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1890 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1890 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1890 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1890 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1890 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1890 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1890 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1890 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1890 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1890 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1890 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1890 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1890 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1890 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1890 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1890 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1890 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1890 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1890 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1890 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1890 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1890 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1890 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1890 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1890 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1890 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1890 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1890 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1890 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1890 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1890 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1890 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1890 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1890 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1890 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1890 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1890 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1890 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1890 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1890 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1890 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1890 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1890 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1890 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1890 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1890 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1890 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1890 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1890 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1890 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1890 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1890 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1890 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1890 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1890 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1890 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1890 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1890 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1890 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1890 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1890 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1890 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1890 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1890 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1890 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1890 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1890 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1890 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1890 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1890 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1890 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1890 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1890 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1890 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1890 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1890 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1890 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1890 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1890 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1890 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1890 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1890 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1890 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1890 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1890 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1890 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1890 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1890 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1890 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1890 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1890 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1890 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1890 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1890 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1890 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1890 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1890 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1890 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1890 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1890 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1890 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1890 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1890 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1890 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1890 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1890 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1890 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1890 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1890 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1890 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1890 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1890 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1890 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1890 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1890 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1890 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1890 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1890 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1890 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1890 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1890 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1890 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1890 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1890 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1890 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1890 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1890 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1890 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1890 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1890 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1890 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1890 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1890 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1890 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 50, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1890 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9970) : outRef i%2≠0 → outRef i/2<1890 ∧ newAt (outRef i/2)=i := by
  by_cases he0_78 : i<4992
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
    · by_cases he39_58 : i<3712
      · by_cases he39_48 : i<3072
        · by_cases he39_43 : i<2752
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
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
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
        · by_cases he48_53 : i<3392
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
      · by_cases he58_68 : i<4352
        · by_cases he58_63 : i<4032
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
        · by_cases he68_73 : i<4672
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
          · by_cases he73_75 : i<4800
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
  · by_cases he78_117 : i<7488
    · by_cases he78_97 : i<6208
      · by_cases he78_87 : i<5568
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
          · by_cases he82_84 : i<5376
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
      · by_cases he97_107 : i<6848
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
          · by_cases he102_104 : i<6656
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
    · by_cases he117_136 : i<8704
      · by_cases he117_126 : i<8064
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
        · by_cases he126_131 : i<8384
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
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
      · by_cases he136_146 : i<9344
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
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
        · by_cases he146_151 : i<9664
          · by_cases he146_148 : i<9472
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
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
          · by_cases he151_153 : i<9792
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9970 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9970 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9970 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9970 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9970 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9970 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9970 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9970 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9970 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9970 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9970 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9970 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9970 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9970 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9970 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9970 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9970 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9970 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9970 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9970 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9970 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9970 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9970 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9970 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9970 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9970 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9970 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9970 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9970 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 34, newAt (1856+i.val)<9970 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1890) : newAt i<9970 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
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
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_20 : i<1280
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
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
