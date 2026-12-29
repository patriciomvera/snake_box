import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x56955a462f95a85d51753567986761995a33c694bd3bf96d23c2d4ab5fb4f1252cd6a2ad0ab41ac88a134620a2e29815b04b313e1526eb32ac82b4f4cac3be4ca43bdacfab1facc2b1e295ab1d33543af0eb8cd00eb0ccc0eac320271ca510848a4e293421117301f011d03740c941dc else (if page < 2 then 0x7059c873cb4f2a3cacf2c6f5dbd26f54e213850e1a387dc9a6c8cc5a31acc596b0cc663195ac16c79bbc6ae9ab96c65b18ad19bb916885ab169c5e71799bda6f0dbbb1209a4a0cc1a42ae16b50acb2af7064018f6926b7eade2b6ead92b56ad0eb36ac90f803e04fc93e0d5c0568159f else 0x845a2328aee2c38af623588be23788c623085de118846a03980e199566599a3665d9a4af06b8ead2eb3dacadcc4af22bc0ae3580faf1ebbfae32b515ba56f571f16f7aefab8badeab5a708d4d36fb1be66fa13f75019b32500db304bb52fc6b352f7753ebabae2ab67ad66b47ace6b27)) else (if page < 4 then 0x84ce132a6d2130823a08da74e08a6971a656991a626855a116849a136852631a02662d98f280f98be88ea0168fba3f17b05f197b65ec658559ad6838f363c28fc23c78f766fa86fe79686fa79286f278f86ee78e9bfa08782160839bd60829bd23718e1a365924a45595fe1a595de071 else (if page < 5 then 0x71fdc6070a9b336b3d8f46209765587d60553d14084cfd2fe471115b3d24e2433a4a73278489d17a84860f2c33608cc195aabaab0aba6a96abae916a48a915a486924aa46ad4a29a8afa2968aea2caa79ab228229f82655a8fa5f89822604a7c641b90564188ad5c09a6e29b787221c3 else 0x39f8e673988e563948e513910e3f364cd893614d7a35c4d6a3570d583510d4034fcd3833f0b4f2d2cb492d20b472d10b402cfcb342cb4b252c44b102c24b062c14af82bdcaec2ba8adb2b64ad72b2094624e196aa69da35783de0b77b9dea7745d8a75e1d647561d3e7321cb17295c92))) else (if page < 9 then (if page < 7 then 0x8581f2077c17d058414404e43ba078013a048abffafe5d9d73adce57375b076c01afc6a99aa06a75a9c6a1da856a11a8169f978f5e116545901468517144d512944750fd3a34e7539c4e653804dc936d4d4134f4945248491d22d488520547fd1e447750e643090c142d4eab3a3ce82 else (if page < 8 then 0xa3c67649d8e8869d726d9915e4599b4e86b9b2a17e80fe03d80e9fdf7e5e0427e31f7d772561d7701dbc4cf1d6b47091c07545a5543a1d567548ce73395c9d7264a7229c1c7671d09dc6939a4d047986e38313ec5f4975931392d85a749d462049da276161b5861146429109a2720370 else 0x1cdab07799de1779e9706e6de0a77fec06aff2bf8afdebf4afcebf2afc6bf0afbebeeafb1dfd010816e8a7a3b88a7e955a8b69fb3eacf7827d9492a7a6440395d0315591ab6ab967a09e7e7079b5a9c7a71a9c5aaea4a3928645ea70e9c2a706a73a971f7397b27cf97528f2977e7c9)) else (if page < 11 then (if page < 10 then 0x86a92c3a6f5e138f24ca12c59207aff62363b64d9f2d64b5084660187eca2ab8a6d04a00e8dc43f215658ddd3d66f850ba756abfa3cc000602e8fc3859e153004d09242288d222fc02326c568e51dd3ae49717c9740dc3771cdbb32d61d2b74a9c977259c4e7135b1576c9d68759dd66 else 0x10c02d10b3043a5ced74a629d8a913ac4f51461c10561558715c028e0a1dfd77e728c89f6e1e4984a690a5c693d92926ee9c2e226a34295ea4f293e92ca599966e0938a6a0a5824a95fa5862768a1602f9aaa9e09c5a713a84220c88221607825ffab010be0446d70e4f5e92c60d93f1) else (if page < 12 then 0xa475c3070e89e8101ccae857dffc0ed42a44f1c9822da0366625e76d85d237342b016d87820e1a43e2a20a84357725164a0d441c7a2c20177d2687e8545f043e912dc3f8cdde302ce0425e157025414c555d89763c8839e26693f980c226d0010e5b48c9cb735d055c014102f40b511d else 0x74611190bfebfe43c094c409497227561df87751b974058916f34e8e6a39a8f6f809494d182cb2395cb643c6c020a183fc0fedd172544903026dc2b252ddc2b01589aa2d9c3114c9bc9721a8a914ce8f9282268b8001d415085d2c6c59b174ec125e74097cb5a414796ac91eb733e5e4)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x4029f9d5a2100730498d96f2d2c906022b462e98bc536dbdf7474fca5628fa63ee096a2e792dd09b10810a46033285821c0e9051110ce1b798e968127acb637121da72afcd032a75475768636143cca2b53fc543501cf64142cc433b4499513cd125a559bd006157586f296c876b95b6 else (if page < 15 then 0x6c2124e2d6968b70bdcf33b20da0425d098389e0e0771026b5794f568fd65d8260dc6d2400fdd826a3b730290211458c621385577a9a8f7c6f069b0a770ba64625c6574fdbc5ab0956606618d55ecdffe63618d383b9bbf718ce0117a5691082c29f315019aa9a0dd99c4567611097e3 else 0x8032106a24dea07a3c8d47a7de155b093e63f1a0a213dd7c1a5815633f5e0261580e172652a5b9f91bb74be515c602a3d72745ccba4ed5e36d494bf90f8faa9df90c82d81db07451bed3250f8a4e7966f13d2ac0661c3ff1745a8353f00970dd4f9a70e4f2323f88fd6f8d02263398cc)) else (if page < 17 then 0x31bc9864b9a7c8a549ef02e3d11f7cbce103bb926530a69f66f225a4981d4002e8e392686a0677389de59fc1d9976698d43afdce15859ce60694ef1803dc1e85063c50839c229a0a1fea890a296890de468b166a9ba02a05e9de32793dee45f1c069841e3ae3ed1cee2d2946b4e7e7b1 else (if page < 18 then 0x62e5a07401154d778d75c6f1d02325b999f377dede810118058055ad83a67758848c920a6d87b0b96bfb734aab550f9ee8023d4944f6c8b054680fe2eccb9c4b18ee53d5d03240d10196288c503db43493e9cb629da8c10140442325696be0b06898263a95aa5652e48f7dbdd5554df5 else 0x7a36a379bdddbba8e2a4480a679da07e651a956ab2a29ec087f726bd668220da2256825888c17867a8f06f452c4632d5575e6102089b160679415b94b893d26769a180b117a80fcd9de50e95509980a6d71ad6748862a0f4b15dad27be4487184cb87d8cc0c6982957921567f255d7f3))) else (if page < 22 then (if page < 20 then 0x40715e156e1b6d57155e4756ebeb37f0bb14bd829e67255468ab200b8afa12d02fd2bf79ddd3959b5607a8d9fef02ed5aba27050e4f71e167bddf5c8aa9f3f796d1cba4da72ba5467e6a541e957d3a94f86e19e77641e977a4dcce9fedf65a0427eba065f4a745a37c87f402fa095e90 else (if page < 21 then 0x5e8d79396591d82ff51d95d04f3ca22c2fe37702345a359d7674d7b967516a103c4b960a28ccf7715cf4a2220896ef9bd8065d8379e95d3d5538f2fa3e1da573820f527b90c5402cce810b9b569a4599c67729797769b858a75e9462ed8cf7d6defd54f954a61e4f7e57c25950a655bd else 0x6e4496f07b0bfc7764c18a3cdfaf3f0129904356803050b985d767a6768c21d7b71537a7798ee6f121637ff5a5280418cd3e2d9fd62f419ba00d65a795565ea4bdbf55e995a156c48f058adc67694c9792ed52968569538a2118c67189cc661d1aec7a6e5912f1d9775f795bc7625883)) else (if page < 24 then (if page < 23 then 0x66bdcea83999aa258596d3e8d54c3e8900540d89848976674676dda65f3a80d238daa766459b1140cb5da2428a3a7c9cdfa6b9dd77771da073fdd004d2e29661d520d669500e027d1615e813d426353e40b78d5d54d4dd86a0a36f6ae10f21ae4f916e29ce94f458c98a98fae3eccb57 else 0x4171e584a212f24af461255e53b55ea59ba4acde684ee04494ec5ed87a39e877ca5cd155e17f7990408387302f453f8a3c44ac11d3e7d684805692966d42d545892a678da024860a36c58408a905a5cfd8f2829230027432ebcbdd6a363753baa7b20659fe88a8e1d955b55e2a24987c) else (if page < 25 then 0x6f008c2590b87929cef914348a5a230bba3c0cf023bbcf0434345283cb99c43bdcce33c9433f2dc5a052a800eb8efd5a28f003a18f792b40e717ac8f223c325b4e594b043b001b821a0190642086457118994d5321c97e7d452e858c8a0d58a97ab5478b702eb49e201b0bac2df89e5 else 0xb02d8893159519304d1d403c953c266586d2f69489990099c2e5cc3530e99c023883a25211518143209c7378a52)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xaacc76589556d48a194956105a06485808582407503e994858ad92755d9606651993e648cb204ef1a7c2c15f523a14c3455bd61845a49a13ff81875554c67000156a31a1f0e31dcb9c4eed641a09c0f93244b9e4b28c7b55a556b31d63135054bc02f50a0f55b1efe45752aa55b9a77 else (if page < 2 then 0x5631573566cbf768e6c8a2f64e3e2c1c0845308c4f113ec8a31b0c60b229920a5d9f6a64e5599b22ac8a31cd554b22a6ab5c7d21172a10229172c8ab22ac8a2f194cb2e85580652ac8a2fd4bae31acb7d2ffa25c31c206db22ac8ab22ac8ab229575626ec8ab22961758212612f6d2f9 else 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab2288c1b22ac8ab22ac8ab2294142c84fb3560591f3ff0c723071582b229f6931e4c1ab228c6d560d20d02219474ffec8a5810c712ebec8a58082cb9ad6c8ab228b9db228c74b2295702a98ba51861e4eb22a45b6bf98ecb22a41f)) else (if page < 4 then 0xb22a447b229af3b22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a5dedfb9b22ac8a25cec8ab22ac8ab22ac8ab22ac8a4c6ac8ab22ac8ab22ac8ab22ac8ab2298d25522c8ab22ac8ab22ac8ab229eaeb22ac8ab22ac8ab22ac8a5992c8ab22ac8a580ec8ab22ac8ab22ac8a else (if page < 5 then 0xb22ac8ab22ac8a32c2c8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a5590c6eb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab2288aeb228c6ab22ac8ab22ac8ab22ac8ab229a2ab228c69 else 0xb22ac8ab22ac8ab22ac8ab229225b22ac8a7f86c8a38f6c8ab22ac8ab22ac8ab22ac8ab22ac8a318ac8ab22ac8ab22ac8ab22ac8a3242c8ab22ac8ab22ac8a4892c8ab22ac8ab22ac8a4842c8a2cbec8ab22ac8ab22ac8ab22ac8ab228ba6b22ac8ab22ac8ab22ac8ab22ac8ab22ac8a))) else (if page < 9 then (if page < 7 then 0xb22ac8ab228c33b22ac8ab228bf3b22ac8a3186c8ab22ac8ab2298efb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab229e0cb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a1440c7cb22ac8ab22ac8ab228c81b22ac8ab22ac8ab22ac8ab22ac8a30c8f13b22ac8ab22ac8a else (if page < 8 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22a1efb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab229a40 else 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a03dac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a)) else (if page < 11 then (if page < 10 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a2fd2c8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a30c2c8ab22ac8ab22ac8ab228c6fb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab228c80b22ac8a else 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab229b18b22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a) else (if page < 12 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a03dec8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab228bdc else 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a else (if page < 15 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a else 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a)) else (if page < 17 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a else (if page < 18 then 0xb228c63b22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a else 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a3cfac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a))) else (if page < 22 then (if page < 20 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a else (if page < 21 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a4beec8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a else 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab2292cbb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a)) else (if page < 24 then (if page < 23 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a else 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a) else (if page < 25 then 0xb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a3d86c8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a else 0x2c8a322ec8a2f6ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x60810407a0318102080f40638208102080ff0408203f018e0810407e0398102080fc0730407e039018e0810407e03d8102080fc07b0407e03d018ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bcec23f3708fcdc2333605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802df80dc04e017810388104063c4082031014f102080c405b0407e031017cb423b2d08ccac24fac07602d015f602d015802f580bc05a02bbc05a02b005ca423f2908cc7c23b1f08cdf00f806c02f1d08cdb01d807c0376c03e01b005f601f00d802ed80ec03a01bec03a01b005f601f00e806fe01d00d802ec806402a009b201900b8056b80dc032017dc032017003d700f806402fb807c032017f806402e0079e02f00f803e7807c01e0079a02d00e8036680b401a00b9202900c802648064012007,0xb170ae80ab90a8a0a5b0a2c09fd09cf09a009710943091508e708b9088b085d082f080107d307a507770761074b073506d1066d060905dc05ad057f05510523050d04f704e104b304860458042b041503ff03e903d303a5038f03610333030602d802ab027e0252022401f601c8019b016d0140011400e600b8008a005c002e0000) else (if page < 2 then (0x1840ba059028e102f81740b3fc0be04f00fdf02b813c03f7c0b604f00fe102f813c03ffc0c205f027e102f815c09f840be05b027fd030817403b840ba04d00ee102e815403b840ba05b00efd03081740b7840ba05b026f902c8124033e40c205900ce102c8124033e40c2059024f902c815c033840b205700ce102c815c093c40c2051026f1030814409fc40a204f024e1028813c093c40a204f026e1028813c09b4f08fe102f814409f4e03701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d9e06f027803f3c0be04f007e781bc0be04fcf037814409f9e05f028813f6813408a00dda05d0268116c812408a009d205902481168a13fa2849e8a11ba28437140ca045002e2815408a005c502a813408b4109dd0426f41097d0425b41094d0423f4108ed0423340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e004140060020008203c01c00c00418208102080c704082039018c08104072031,0xbcd0b9f0b710b430b150ae70ab90a8b0a5d0a2f0a0109d309a509770949091b08ed08bf089108630835080707d907ab077d074f072106f306c506af0681061d05b90555052604f704c80499046a043c040e03e003b2039c03860370035a032b02fc02cd02b702a1028b0275025f02490233021d01b9015500f1008d005e002f0000) else (0xb10508244113620a104882368413e091047e782bc12208fcf04f824411f620ad04882368413a091046e682b412208dcd04e824411b5a09d04882367412208d045d882a4122089c9054824411392091044821ea4122089043c081c40c20418103c8184083020790388106040fa061020c081f40e2041bf8586fe141bf847efe11dbf8467f81ec0ee05fbe85c6fa161be8507f81ec0b603bbc85c6f2161bc8506ee127fe07702b80dff81dc0ce037fe077033815ff81e40ee037b88586e2141b884dee2129e206d0348147881bc09e02ffe071037813f881bc0ce04fe206f035813f881b409a02dfa07103680b7e81c40da04de206d03580b7881b40d604de206902480a7c81c40d2029f20710348127881a40ce029f2071034819ec214fb08506c212db084a6c211fb08476c2119,0x96c093d090e08df08b008810852082307f407c5079607670738070906da06ab067c064d061e05ef05c005aa0594057e056805520524050e04f804e204b4049e04880472045c042e040003d203a4038e03780362034c031e02f002c2029402660238020a01dc01ae01800152012400f600c8009a0084006e00580042002c00160000))) else (if page < 4 then (0x74832418a089d90648314113d20d106483172418e0c5044f3833c18e087d7067831c10fce0d7067831f3c1920c7043f2831410a045e506a831408baa0cd0628117541920c5022c041820a1020e082c4142041c105c8284083820bd05081070417e0a1020ff82fc15e09fff05f82dc15f7e0b7057827ffc17e0bb04fff82fc1760afbf05d82bc13ffe0bf05d82defc1760b7057ff830417e0bbff07d82fc1777c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f01760b20550268075f60bb055826ef81700b7059029812c036f605f02e016e0b205300db041620a9048d882b4152091c105882bc123620af0548246c415e0ad048df82bc1560a7eb05782ac117d60bb05782aeec15e0ab045f582ec15a0abbb05682ac117d60af05682aebc15a0ab045dd82bc15a0abbf05b82bc14fce0b7053821edc15e0a7043db82a414e087e705782a414f5e0a9053821edc15e0a9053e0828413a091c1050827c1234209f04e8246fc14209f04bee828413a095db05d827c1377609d04d822eec13e09d04deb82dc12e087,0xcab0c7c0c4d0c1e0bef0bc00b910b620b330b040ad50aa60a770a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b5075f070906b3065d062e05d805820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x6b815f540aba2051cd026e48126fc07f7a03db901cd980cec40635e02fad016d580aea40534e027a5012cf807e7403b3601b9700bca8056440231e00f8d006c5802e240130e00785002c041fe0f9070c041fe0fd070c041fe0fd07cfe83ec1da0dd8083fc1fa0fbff07d836c177fe0fb07582eff41f60db05dfe83ec1d60bbff07e83ec177fe0fd07d836ffc1fa0fb075ff83dc1ae0b7ff07b839c16ff20f706b82dfe41ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839ffc1de0cf057fe83b419a0adff06f833c13ffe0e106f833ff41ba0cd04efe83841ba09dfd06e836c13bf20d906b8327841a20cf048e8833c192091d10678334123dc0de068033c1940c604777834419e04fed066832c18bba0cd0658317ac1b60cb045e7833419608b,0x91308fe08e908d408bf08aa08950880086b08560841082c0817080207ed07d807c307ae07990784076f075a07450730071b070606f106dc06c7069706670637060805d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0x1e00ba04f01c007401efe05702780fc02e00f7002b813c060017007bf815809e03f00b003de00ac04f01c005801ee005602780c002c00f7f02a013c07e014007b8015009e03000a003df009c03c01cc039fc0e004e01f80c001cf007002700e006000e7f033013807e0260073f819009c03f0120039980c804e013009001cfe05d02700fc03a00e7802e813807001d0073f815c09c03f00b8039e00ae04e01c005c01ce005702700c002e00e7f02b013807e0160073f813c09c03f0078039fc0f804c01f80f0018f804c01e00e6018fe07802600fc07000c7e03c013007c0380063e01e009803c01c0031fc0e004c01f80c0018e004c01cc0c0018f007002600e006000c7f033013007e0260063f819009803f0120031980c804c0130090018f005d02600e003a00c7002e813006001d0063f816c09803f00d8031e00b604c01c006c018e005b02600c003600c7802b813007001700638015c09803000b8031e00ac04c01c0058018e005602600c002c00c7802a013007001400638015009803000a0031980a804c0130050018b604c00d8046018fe07801f80e0013e00660180098013cf062830409e045020f14189c5022404103fe07ffb03dfc81e7dc0efde06fed036f481a79c0cfca065df02fee81776c0b7b2059,0xeb50e6c0e230dda0d910d480cff0cb60c6d0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c084007f707ae0765071c06e00697064e060505bc0573052a04e10498044f040603bd0374032b02e202990250021401d8019c0153013d0127011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x4e017003ce00f003c7004801e2809400b1402a0058a00d002c500480163005d801ec00bc00bbb0db3b08d5ffc0fc07801f80f8070fe07e03800fc07c0307f03800fc0730307f03c01c007e0380183f81e00cc03f01c0099fc0e006601f80c004ce006601cc0c004cfe07803200fc0700247f038019007e0300123801900730300123c01c00c80380180091f80cc06401f0098048f806603200f004c0246603200e604c0247803301900700260123801980c80300130091f80ba03e01cc075e00e005d01c00c003afe07802d80fc07001b66032016c04c02400dbf81e00ae03f01c005de00e005701c00c002efe06602b80fc04c01778033015c07002600bbf81900ae03f012005d980c8057013009002efe07802b00fc0700167f038015807e03000b3f01c00ac03e0180059e00e005601c00c002ccc06402b00980480167002e815806001d00b3f816c0ac03f00d8059e00ae05601c005c02ce005702b00c002e0167f03c015007e03800a38015007303000a3c01c00a80380180051980c80540130090028fe05d02a00fc03a0147f02b815007e01700a38015c0a803000b8051fc0ac05401f8058028e005602a00c002c0147f03c00fc070011f802d80e0036011f002d80c0036011f802b80e002e011f8038013c070030007b3019009e026012003dfc0ba04f01f807401e,0xf630f430f230f020ee10ec00e9f0e7e0e6b0e5a0e490e390e210e090dc00d770d3b0cf20ca90c600c240bdb0b920b560b0d0ac40a7b0a3f09f609ad0971092808df0896084d080407bb0772072906e00697064e060505bc0573052a04e10498044f040603ca0381033802ef02a6025d021401cb018f0153011700db009200490000) else (if page < 8 then (0x30417a0bbf905c82a7041720a9f905c82dee416e0a9f5052d28256cc12b660a5bb05b82ceb41520a5ab046822f1c112087a7044821e5c112087c505282171411a0858b043c582161c10bf40f2075e6033f6073ea073da06b015fb03681afb819c04fa40ce027ee069033ed03281179808f9819f5819fd816c037740b601bf605d02ddf02e816fb815c02f640ae017ee05902bdf02c815ea811402b740aa045b2055022d100c8054026012008a004fa04101ec101e8076080f405b0407a03bf204101cc101c8066080e4053040720379402bd407be8057300afa033ec06e033b4052025ac0473808fa01900aec01a00b,0x77a07580736071406f206d006bb06a60691067c065a0638061605f405d205b0058e056c05570542052d050c04f804e404d004af048e046d044c042b040a03f603e203ce03ad038c036b034a0329030802e702c602a502840263020c01eb01ca01a90188016701460125010400f100dd00ca00b700a4008400640051003e001f0000) else (0xaa808a0420028009a20cba0c802476907f03e00fc078ed20fc07c01f00f1dac1f0078e28338181c5060013bb583f80fddac1f807ce7c717db06b1d60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57fed20fe07e01f80f955010c08400300123804501e008003a01a002f702ec1600af053023bb819e0be05782a414c091ee05f02c015e0a60474001fe0f6073838419e0bee2839419bc50728326800c0040010407c03001050018008002080f007002f01047809e03e010007c034016b802000e206c030813c06002fe28334193e80c105d82dc148094e282b013c085016007ac008003081780b80500105c010007103701b009e04d01871409a049fd07c83d7ec1d60abef07582afa41ce0a7e50628297d41ca0c5ed0728317a41ca0c5eb072fb835c12fb20d704bea831412bea0d5062ee835418bb20d5062ed835f5c1abc80d4066032018a084fd05e8277f417a0adbd0568277f417a0bbbd05d8276f41760ad,0xb580b190ae70aa80a690a440a2109fe09d909b4099c0984096c0954093c0924090c08f408dc08c408ac08940855081607bf0776072006d70680065d063a05e3057f052804c404a10458040e03b703530330030e02ec02ca02a80286026402420220020b01e901c701a501830161013f012a011500cc00aa00880066004400220000))) else (if page < 11 then (if page < 10 then (0x7702f81600af04d822fab1c0c2e0080038819009e04d01800a6000ff07083541a00cf062e402a01300890430213b819e0be05b82bc1520919d02e80f403e01d80a8035980c805d0260074018e283301900ae05400b8051c08d63d40da06582b412208db002000c2058027812404001fb4c09c00e5a604c00638a0f8066032013007800c7203501980c50548244113ac09e04c025c10d6e0af054824410bdc0be05802bc15408eee05f02bc1540a60477003781800be04f827013409804b0082aa002800c0048e01840aa03b00f8076800c0038810407c03c01c0082e008003f81c40d804f02680c2e41600ad05502741237004001c40dc04f02680c005bd58e06071037819009f2e03700f806002f011f5638183900f207103501a7761abf761b0c0be04f00fcc0160088024010006802800c004aa8084027807c01e004a0030010007f02080f006e020ea06d033019608ada05d027813608ae406a033019004401200500180096903901a80cc0640114ac0e406a03301900457b03901680ac0540094240e405a02b01500255d01100480140060025040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04eb5057f04c0063961c0c1c8064e2c6ed0720193811b641b405add86c306d016b6d1ac41a8054db06af06a0153581a1c19804ceac74107801c3ab1cb41d406ae8071707501ab9f1c541d406a,0x113310ea106a10130fca0f740f1d0ed40e7d0e650e1c0db80d930d6e0d170cc10c850c490c000bb70b3a0b080abe0a5a09f609ad094908fd08b3085a084208030794074806e406a8066c05fd05b30569051f04d5048b0434040203d0039e036c033a030802bc028a0258022601f401c20190015e012c00fa00c80096006400320000) else (0x12c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00a17004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e8c016007002000c80500111801c008003201600a00237018a0bc04e826810ba00c5050024411c0858003e41ec0f406482e2000fd07a037019a0addc05e02741340940467f030017e0ba05b027a000e106f03701a00a08083f01f00f00700302000fd07a03b01b80bce0060028413c09c04c7b03b81d00e7063029bc01800b105702b0151d80dc068033419408cf907b03d01d00d805c7f83e81ec0ee06f02fbf41f40f407603701790007e83e81e80dc05e7003641ac0d40640263801ba0da06a0330139f80e006e835019809cd0058024411c08c0447702c015e0aa053023b401600a00488238111a00a004882381180888003fc1ec0ee06f02fa000ff07d03b81bc0bede05f028013e0960476f02f814009f04d023b1814c096047022010fd00b805802a414c0a4f807803a41cc0e40647c03c01d20e406402a3c01d20e60720320151f80f007683a81c80ccec05e02c015a0a40467602f015a0aa0520233a81740ac055822bb584001f40f607703780fdc50648217a01c0ff81e40c205001b807c0332c02680f006002d01500938a0b701bdc00e206b034014009e030016c001fa0fa07a033418a0bce282ec077d58e06071036819808a02d,0x12e91292123b11e4118d113610df108810310fda0f830f2c0ed50e7e0e270dd00d790d220cd90c900c460bfc0bb30b6a0b200ad60a8c0a4309fa09b10968091f08d6088d084307fa07b10768071f06d6068d064405fa05b00567051e04d5048c044303fa03b10368031f02d6029a0241021e020601b1015a013700d3007c00590000)) else (if page < 12 then (0x7f83f41f20dc05df0235781680ac054e046af06b81680a91802c00dc04001d00c805a3803c010007403401900671427407a01f00f007603700d7682b81580ab04571419a085a080ec06002d01000740171802c00dc04001f00c8022e0080038813c09a02f016c7009a03c01000740340148f013c08203700f80680334102500a803400e006002efc07f03b01c40c204f01f4001f20f406c0324153780af05682a411808bec05782b414809d048cb00d803c01800b40471c016808003a01a002f602f015a0a904882339c1700b005482901110007e83e81f20cd05df702f815e0aa054823a3005802080740320089501a807402e015802af407e03e01ec0d405abb01e00ee06602b00da3405a01d007003600a93019806c02e013801bfc1fa0f907402ded813c09804b821b901580a80528213e01ee0e606b02db6817409c04d822b5013809804a82130010006102f01700a004101f00c00418008003881b80a004902080f8078029fa07a03881840bc04d01e0082c008003881840bc04d0100076c0080030817809e0490100066740ba03f816c07c03b019007630069024811407002000c8052e00cf04001c40d805f02780c23004901c008003201600a5c00e2068030813c08202fb802000e206c034013c06118030815c06e02000c8052c007d030813c09a04100fc700b803c010007402800b8e01ec0b603c01000740297c03e81e80e807103080b73c1920a604b0238110087ff06782f813e09a04b023a1004801400400120060024f80fc03f01d00d805c01eb401e00d206603201200517e04001fc0f4076037017ab807c02e81680a804c00e4b80dc03e01800bc04c00e86013003801000680280096004001840bc0580280082c008003081700b00500104b00d803c01800b4054024,0x145f142313e413a5134e12f712931257123411dd1186112f10d81081102a0fd30f890f400ef70ead0e630e1a0dd10d870d3e0cf40caa0c600c160bcc0b820b460b0a0ace0a920a560a1a099d092008be085a07f60792072e06ca0673061c05c5056e051704c00469041203bc0366030f02b80261020a01b3015c010500ae00570000) else (0xd6206a033019250071033810406e0290125540148064014009eae6b1d62023d62013b002000e206102e016c09e0208003081780ae05001b8080032014fe056027013007e0160056f015a0aa0548244119760af056829012208cc6c5d105702a006e027d620e00305f810007f033815c09e03ed5e0e003f817c0a804fe283c013c070026012003dac0cba1c50260123570714098048ed46af03881bc0c804faa8013cb80ec05480e805c02c9400e006002901180223005801c0080032013bf02000fe073037017ba01bb4047cf8ddb1801c00800320130044700c204d01e008003a0140064001840bc05002680f004001d00a0033b51abc0d40660324001840bc05802800e004001900b00526c0b601f00e006e026009f56381955025c06e03200f806002f0168038009abc1c006002d01580a9c08d5e013e046af039f6a381df810007f039813c07df20f6074035418a0b8d6205a02b01523c05b02780f807602000f803b811abc0c205f02a013f811abc0f206102d0167fc1fa0f906c02de3c06102d80f807602000f803bfc1fa0f907b037817c0bb8f01840b603e01d808003e016ff07083701b00d00506ae0e282175707140cb8d816c0ae01b00bb8a03900c9a2419804cd5c0cc0265f805600b2fc02a0051b6c1c0060cb80ba01d63405b00db1a02b805da18190048bf40ac05400b0051c581c80e00320182000fd07a036c17609d,0x10200fee0f970f580f400f280f100eac0e3c0de60d9d0d540d080ce30c8c0c400be90baa0b780b2c0b140ac80a7e0a3409ea09c509ad096308ff0882084307c6076f06d506890664063f062705dd0594056204fe04b20466042a03c60370030c02c3029e0279023a021501f001cb01a60181015c0137011200ed00c80089004a0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x16004001840bc05502280834018a0b0048823810bf20e705f02dc1640a901b58010006102a814008a020e046af0b002000fa061028013c040019c680b6057010407fbb00c205f02a013fab1c0c2e008003e81c40dc05001800a65004501c00c0052026002fb839c17c0b0057823bf81c00b6057018008203fc6c0b605701fc08203fd5e0fe03881bc0c802fd5e0fe03881bc0c804feac70307303900cc064c003e81840bc050026810407c03801075638185c01c807d03c81c40dc0500186001fc0e206702f014008203e01800828208003881b80c205e0268114060020e046af08c01840b403700f80640298007402080f806403001200740338007903881b80a004101f00f0053780b003e010007c0320160070023e01e00ea06a03301900a8022c002080f806001d00c80580119e0c905b82bc12c088043cd816c04101d80dc04c0169400dc060029012006400f1c02680ec04001d00c802e3c05e02080dc03e0190074b00d804101780b404800ceb06682c015a0a4045fc835c19e0c905b827fe41ae0bb05b827c06d1802c010403a01900b4700b804100e80680334503e01e00ea06402a73f07f03c00fc070ba409e04c007803174813c09c00f0072e9027013001c00c55507f02b80fc02ee7e0fc07801f00e1fa0d504e8268123c0c0476c08003f81d80dc05e01f00e006e03200b6002000e206e036014008203e01e00e006180080037010407c030017809804000eeac72d0be03fc1f60bb04001f40e802dba04001e808203b01b80c00540208f015c09e03e010007c03200efa07903881b80a0049018006680080038810406e02d010007e3806102d80ec04001d00a4780bc03b010007c02c00e9601c40d603b01800b4049fe0f907b03b81c20cf05f6ec03f817c0a804f9601b008a03c01800b400be00b604c01c0082039d6206102f815009f7e04001fc0e206702f00f806fac41e0070bf40ac05401c4082031,0x15f915a21559150314ac142c13ed13ae132e12d7128e123811ec11a011541108108b100b0f8e0f100e9d0e2d0dbd0d4e0cec0c890c330bdc0b850b2e0ad70a800a3709ee09a5095b091108c708880849080a07cb078c074d071106f9066f05e5056804e80478041403b2034e02f702a0024901f301b4015d011400d50071004c0000) else (if page < 15 then (0x55507803300e004caaa0e005401800517401300188003e41d40e807202f816e0af01b76a2d381680ac054aaa0fe07001f80c174013c01eba009c00e5d02d3808ae916a4045748b4e09e011007be01e00e406402e01600a905202235881cef00f807002000f806402c0140070022fc02b0150041018d80258080030817809a04501e00c005a0290107f83781a00cf065031815e0918003f41e80cd0568276000c205e02e014007802000e8068029bb038a05a02b4780bc03e010007c0274006001e40c204101f00f0041a00cf05782b412208c0447f833c1760af05482981236004001840b804f02480800336004001840b805802780823c06102780f804001f00d003ac008003081780b805000cc7807c02000f804c01dab838a17004001c40dc06c02780c35707141ab40060010407c03c01b80c0041ab838a061028813e000f907b03d01d00e006b032018bac0cba1c50660322000c205e028013405a01d00ccd816c07601f00ec0700370136ae0e2815758197438a065d6065d0e281c40a204fd5c1c5072f5638185c01c808003c81c40dc04f02680c358197438a005d505b02b808203ffa05f02ec15409a01d6b032e871410b8d8bf20b6057010407f740b6057010407fd00b805802b4152088d6065d0e281840a204fd6065d0e2815680080030810407c03801800778a0c0028803e000f9074035c17c0b805b80da3005801c0080032014003e0016008203e0180074032008f207403401840bc050020806757071400bac0cba1c506aeb10b002000c2054027812408a02000ef142000f907803541700a8ff07c82f81700b7059025806d2c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03b,0x138b134c130d12e81277123811f911d411af118a1165112610b6109e10220fe30f4b0ee80e9e0e210def0da50d410ceb0c950c310bda0b760b1f0ad50a620a3d09d9099a092908ea0887082307fe07cc0780075b06ce069c0660061705e50599055d051404c8049604320402039e034702e40282025d022b01ab015400f1009a0000) else (0x2b412208d0436282a412208a044c001fe0e406a033c17c0b7cf048823c109dc0be05782b415208e04257e2aa804abc12208f042450218109ac42fc08003f81b80c805e02a00f806f8008003881b80a004d02080f807002da0030010007f02080ec070020f0068030015c0a8050024411c0888f01840bc04101f007c02c00efd06d82f81760b204f80ebfc1f40f9077037817d7004001c40d604f02680c35702d813c09c04c017809e04101d8083dc16c0a8053821a5c06e01f00bc05402900758010006102f01600a001d8003081780b605001d808003a014d841c506a7f83f41f20ec06e02b78a0ff07c813ba01bb40e206a03480a6fd17441580a8012c701fc0f004e02600fc070030816c077fe0cf05f02c015e0aa048dd204f027013001e00aeaf07001a80cc0640304001fa0f90758370179c507803941580a802080c78a0fe06702840fc04ecb80b302080fc05ffa0f905d82e01640a404a6002000fe076037017808203e01800839418a0bc05802b41553a05d01e807c03c01d808e3804d01d808003a01a00cf0307801c38181c80d4066032756381871415c08503881bc09f3a05d00f807803b011806a800c003e81c408203801800838017e0b10560180059ec0be05b829812c036d5e11e07003500a804f01f008003e0160076b032e87141cb800bf03081540831c02e010404001d00a0032c00cf03081700b004f010003f8a0f007281c0098048a003000c204101f00ec070030eac7032aa04b80dc06402080f805e0290070012740ba01f00f0076032006802f0010006102a814008a04101f00c0041ac41f006102d01640a97e04001fc0f406e027810403f80080027810407c03c01c008003e013c0027810407c03c01c00c004001f009f5635783c00fe06f032013f58197438a16004001840bc05802780831a02d813c04101fe34057027808203f,0x1542151314d71480145113fb13d613a7138513051288122411b4115010fa10b1105a0fda0f9e0f470ef00e800e5b0e120de20d960d570cd90c830c370beb0ba10b4a0b000ac10a6b09ee09a5094e08f708d20893082d07d60772072906e00653062105e5058e052a04e0047c03e2037e030102b5025101d4015700fe007e003f0000))) else (if page < 17 then (0xbc02000f207603a01840331c03e818404001d00d0052e007903881b80a0041014f141fe0eb05f02ec1640ad8003fc1fa0e406a033c17dfe0e406082bc1520910424700c204d016808003a0199601f40d603001780b4049bc0cf05d82dc14009f0425f00fa074038813408201d9701c409e03701780a403f2c03e81c407802d01500a65007102480c005a02900cff83f41f20e706c03275783f80c205f02a013f5418a0bb050027c13b0007f83f41e80db04eeaf07e01c40da066016c600c20490148074033c20dc06c033c13e091fa06082ec16e0aa020e7832415e0a904b021fa083c01c007003073f07f03e00fc078ff07e83e41d60adaaa0f807801e00e1cfc1f00f003c01c2e816c0ae02080ffa083e013c07800f55507803800e0060a282c8074036019eaf07001cc0c174005a025009002800d3a035816c07c03c01d80a803ffe0d606782f816c09f04d023810dac0cba1c503881840a3dc0ea05802bc1580a6047022bf419a0ad0548246300610248080032016003eb032e8714180061028ff83f41c20de0680334141aa0c505e028013a08c8003f41d60db066f1418008003b0104076037018005bfc1fa0f9066830417c041d6216007c02000c205e028008003b97c38a041f9077039c19e0b705802a414c09e04880db8a0f907382f81700b7059029a30061024810403a01900475836c17c0bb04580eb3c1920ad050027412208804274031416e0b00548244114084e406a033c18a0b00548280122084ee06282f81760b005782b4075740130037011005c014004c90488228113d00bb05c02b41520a4048fe03e41e00c102080c00415541f80e003e0182e915541e009803800631b15541e00ae03800baaa838015806001677033c18a0bb05b82c015e0ad,0x142013c91372131b12c4126d121711c01169111310bc1065100e0fb70f6e0f220ed90e8f0e430df90db00d670d1e0cdf0ca00c640c250be60baa0b6b0b2c0aef0abd0a710a0d099d095108ee08b2085b080f07b90770073306c2066c05f905d4054a04e6048f044603e30380031002ad0254022501cf0179013a00ee00a200630000) else (if page < 18 then (0xe005d02780fe06002080ff8a0cd05d82bc15a091020eaf0b003f810006102c014009e0450105c0100071032813c08a030ed610007703901bc0d405f01f80f18d8ba20ee06782f815e09102080e7f81e0070030817c0a804fb0033c10006f030816009e020b80460100071027812408a03801800bc04001900a7141fc0fc07803901c008103801980836003e81c40c2058027808003bfe0e406782bc15a09f04882139c18c0c5054825812208e045021e5c0cf028813c07c030017809b8a0cd04f8244063e00e005702b00c0041018f402c01520a60447c83d81e80e806c02a7b01600ad0550232e8027013008003081780b605001e008003574023009c04c00e004001600465e05d02b008203de284a01f007103501a409803801780a4011da8e826afcba1c507001a80cc060e2c6b032e87141c9c505702140980480177203501a00cf06282c015a0a00488212aa04780bc03b01b808003e00e0027563819ac0cba1c50b802000f2071037014006002feac703358197438a17004001c40dc04f01800b6fc08003f81f40dc06402f015006e02200f804b0010007903881b80c2050024810407c030d6255408f02100a804f01f00dc04001f0026b032e87140fa07903081780a003c00e8066aa04b025006801d80c005a0290120074033d58e066b032e87142e0080038813c060029c004001b80c204f02080c005e02600fc001840bc04d022810407c02d0148083811abc2c008003d81dc0c205e028008381197438a16004001f40c205e028008358858010007903881840bc0500268083a01abc2fc07f03e81b80c806102a00fb0010006102f013c09204101f00f00338008003881b809e04d02080e005a020aa811801800a404c02000c805802800ac003f81c40d605e028010407c03001040017008203e01e00c003a01a00cc001fe0fd07c83b81bc0d706282a776058010006102f014009a02000cd802b813c08203e00f807403200e8003081540a004501e008003a00c9802c013c08203700f8068032014bf02000fe07102b813c07c037c004001a008202d01480800110007f83f41dc0e406f02f816ff40f204d02080b404001d00a4001fe0fd07703901bc0d405f4001fe0f907703901bc0d405f5c01e00710370184092041014e7832418e0c505782b4123c507f03c01c006f030013ee0080038819c09e0490184b00d804d01800b405201d,0x1b1c1ac61a6f19ef1998192518b2185c17f8175316d51671160e159e153a14fd14a7146b142213e6135912f312b41229120411b81179112f10b2103f0f980efe0e660ddc0d4f0cc20c350ba80b2b0aae0a2e09ae092e08ae083107b4073406b7064705d6056304f40484041403b0034d02e90287022301bf015b010500ae00570000) else (0x77039017c0af054829c11c084e106f835019fd40e405b82a414fd5c0e5fe0df06a033ffc1de0e4067f141cc0cd05782ac10dde0e907202afbc1c80cf057ef835019e09fda06b0353a81cc0e4ff07c83d01d00d805bf6839fdd82c015e0ad04e8217f41cc0e405d82c015a0a4eac7030be02000fa07a03c81c40cc041ec06082c015a0a40467f83ac1c80d706782f81760b7e2835c17c0b805b82c814c036cbc5f906282bc1560a702280e806dac42c008003f81840bc05a0280080033b80bc05d82b413a094045ff83f41e80ec06e02f0177ac4ba016007f83e01a80cf06002f81720a804f8210100071030815009fabc2e00f804001c40dc04f02680c0053978c6c0ba057027808203fb802000f2071037013c092030ff07d03781a80bb05c827c12e08e04200eb2e87142c00fc07c03941c0098040014009e020ff06f02ec13e09a04b023bfc1de0cf018ef033c17c0b704f8268114084c6c0ae05601c4082031b802000e206e0278124082029eac7030b80390100071037013c092030016eed07c03c01c0081020e082b4152041ba009e04e026010004101f00e006e0300100023901820bb05802bc15a08e01d4001e40c205002680f004001d00c8050019da8dda0f00700204083fc0f007002b810207e02080bae00fe06702b8100071036014008a030ff07083041780bb05c02c014174013c09801b805f81197438a05a02b7382f81700b7059025806dca0c505e02c015a08c8083ec1c00dd06a03335785c01f008003881b80da04d01800a7b51abc1e00708003081780aa05001c0080032016e506282f01700b204a65d0e283940ab7402380c105082440b804100d72033c17c0b705802bc1096003081780b805002480800330007f83f41e00e4067831417c0bc05601175707142000ff07e833c17dac0b6053826012fc507c83d81d40be05d82e016e0af04f80db081780ae03e01c008003e01a00c8053901820af0540284122084038013408203b,0x1663160015d11595157d154e151f14d514a6147714481426140413bb13a3135a13041284123b11d8117411011081102b0fd50eed0e6d0e140db00d260c8c0c360c070ba40b580af40a670a1b09ec095208ef0865081907b6073806d506960657060105b8056e04ee04bc044c040303d1036b031502b1022601cd01910106008a0000)))) else (if page < 22 then (if page < 20 then (0x2c008003e81c40c205e02680831b02b81580a802080c71b02b815007102080c7b819e0c906282c0140091047013afc03fc1c80c10578210082031bf45d105602a0082031d6207903881a80d3ac4ba0555be02000fa079038818407802d00eeb108e01840b203b00e80675783e00e206a0348198053e40c204101f00f006002000e8064011e00e006a8304150081020fc83541820a902080c38a0e406082ec1600af056823b1413a091046821b3c18a0b0050024411ff00f00748314150089e004f018009e02f00780135707142e008003881b80d605002080c0053f80f807703901a80c506082f81780b805b02c015e09404702132e871410a065c6c5f905f02e01640a604b00db5884d816c05a02c811407c03801b80ca000ff07e83e41dc0eb06b835019fc507e03e01a80bc05c02c810b55009e01f0078012fc0c103f81d80dc05e02080c6000ff072035019e0c105beec2aa071423c05e01f008003e0190076b10b802000f207103701900a0030016f203601a80d006783181600af054028413e08e0458218109c80de06a033c1940c8063031415e09104272033c17c0b005782b4109fe0e405f02c015e0aa04772033c1760b0057827c109c80de068033c1940c905782a813408c0426362e8839019e0be047021005c02c0144001fa0f406f83641a80bcfd07c839015e0ad054ff83f41f20e406a033c17ddac2000ff07e83e81f20ee06f02b7fc1f40f6072035019e0beee07202f816e0b00578238109c80b705782ac14e084ff07c83901c20d406782fb9019e0b005782b414c08be7e0fe07e03c0102041ed071507801c80e1dc0e405f02ec1600af0470213b81c80c105f02bc15a08e04270033815c07103781900c1c5067833417c0b705802bf9019e0be05d82c015e0848003fc1f20d406782ec15ffa0ed07302b7fc1f20e406f03501820afe406782f815e0aa0530213819740aaa06a0330192000e106682ec13a091e106b02ec14009d0467801c80e005a02b015002400a0030013fc1de0e4057f7039017c0b005782a411c084,0x1766170216b6166a15fa15941548150914e41473141a13c1134512ef12a61242120611bd1174111e10910fc60f940f2e0eae0e3d0dd90d9a0d360cdf0c5f0bdf0b210a970a4109eb0995090b088b083407eb0795072206cc0669062005ca0574052804e90486042303cd0376032002c9029a024401ee01a20158010f009200630000) else (if page < 21 then (0xbe05e02ec1640ad04e822c075dac38a0d406082f817609c03f01f0075c508003f41ca0e006a02f01397e8ba20c102080b005140040010407c03c01800800337e018204101600a2f008003c81cc0b0038e046af070017c0a801f8003fc1dc0e406f02f81760b7aa804500b80280136003081780b0050026808003b740aaa0078003fc1dc0d705f02e016e0b201b73f07e03c0182081020eed07f83f41c80e006f035017c0bc05c0204083f40df05f02f01760b204f0270075bb41fa0f007703901c00d405f02f0170081020f030bf02000fe07203701900bc03e01d80df811abcaa808003c81840bc054028013404001d00c8013811abc2c008003f81840bc050022808003a0198c00dc04001f00c8050011e00e406002c81580a804801d8074037bb00e7d041fc0e003f0183fc1ce0e406d835019e0be05d82df8a0f607382f81700b7059021fc01980c8030814409fc506a82780c205f027eb00e28330190005d620fc07c03c01c80c105702000a004502080f80790007e83d01e00e406e03301780accba1c506603200cbac4cba170066032010007903881b809e04501870236183800be04f00fc001fe0fd077037817c0bbe283f81e00cc06401f80e1c507803801980c803801839418a0b805802a41111802a811407002000c805b2f05042000ff07703781740b604f026007c03c01d80e006e023cba160066032010007103081780b80450105d004f02700b601bba009c04c02000b804101f00c004000ce2820409dfa0f907083781a00a0fc07c03c01c80e00408190083bb41fc0f007002040830007e83e41de0e40668314183dac1de0e406483040f8078e282bc12204ee283f81f00be05c02dc1640b0057829811ddc0be05d82dc1600af04702138a0cc06402e813c07f02080ff2e02e813c04101ffb03a01c80cf05f82bc15a0ab0427203501a20cf06282441090007c83c01c80e0064830417c0b8057827012208402080c3e41e00e806c0304082030cb85f805782ac08203dba011806e02f01600a004f026012208e046020008203e01b80c0041c502700c6000fd07283801a80cc06282f013974016c09c04c00f807003701900980400160045f806081c4082031,0x190818a5182517c11775171116d21688163c15d8159915351510149f145313b9134912af1222116e10d4107d10010fe90faa0f3a0ed60e8d0e430e040d5d0cec0cad0c130bc70b700b190ac20a790a22095408c70888080807e5079c073906ed0689063006000575051204ae046f03ff03a902ea02940248016d014a00d9003f0000) else (0xe2827c09d4104001c40dc050024811407003001000640291801c0080032014007801e000c205e028012408203e01e00c0040019ed60df06a030417007c03c6b10b002000fe07b03081780a002000cc001fe0e406f035019e0be05de783141600a00488217e01e00e006402a01300800380180060020aa813609704a016c06e02280f807003701800bc05355026c12e09402d80dc03e01c00dc06002f0148013fc1ae0be05c02dc16409f01b6b132e85801980c804001fc0c205e02a0140040019b0033019008003081780a805001000740337e815009802080e78a0ff07e83c01c80cf06082f8159cfc1de0cf05781f80e13605b00f807003701900a4032007ff072035019e0c505f028013e09104276b07f83c01ca0d4062830413807802080c35707141980c8c1057821407f74016008e04602200e2051027f141f20ea07202f81700b705902bc115c506a82172e83301900c502a8117fc1f80fb07703a81c80de06782f81740b604f823810d9781740b604f010407fd58e0665d0e283381980c803e81e40e206403080e0060020c105f02ec1640aa04f0270114041c103f810407f74025011804e02600ac03801b00c005c029012008003c0080037141f60ef07202f81700b705902bffc1c80de06a034019e0cd06302ec16e08e04200dbb81a00cf06402bc15a0aa04e826012208e0460213901a80cf066832c17c0b704200da000fd07a03981b80c505e68033c17c0af05682a012208b027f141f40be05e02ec16408b01d65e31b02b811607102080e80638d816e0ae056821c0e2041018c700b803c01000740279701f40f60608210074036d6065d0e281c80d406602d015b5881f40c205d02b01163005702380e004001900a4700b604b0208074033d58e060e403881b40d202d014f141d40b7057829c115dac1e00ec06e03040f00410184001fe0f907283141700b7cbc6350e283f817408502080ff5807141ca055d5e1c507f03801980c804f017efd02b013804101eff83381820980270132000ff07e03e01c80be05802bc11c084e283fc1fa0e006082f817609e04e6b10b0038010007102a012404001f00cc001fc0f9078033c1920c10270106fc08003f81ac0bc04f01f00eefd174418207102080c758197438a0fe07803380df9c03d,0x19ec19c9193118da185017f71777171316ca1640159914f2148f13e8135d131e12ad126111f0117310e610b41085101f0fa10f7e0f320e810e350d740d040cd50c070b960af20a4e09de0987091708b3084d07e7079d074406de0692063b05f1058b054104db0484041e03ec0386034702fe0280020f018f011e00ba006e00150000))) else (if page < 24 then (if page < 23 then (0x1fc0f8078038010207e020f4107c03800f0060b805782b41520a604473f07c03901a80cf05f02dc102078020f0235782000c205e02d0140070037010007c032014e283e41e00cc06002ec1020700308130083c08d5e0f006002000fe064030814009e04101f00c0041abc2e00fe07802000fc06c028013c08a030d5e0f006002000fe06d03201840bc050027810407c0300106af0b003f810006102e014009e0450105801fa0f9062830417008003081780a00208003e81840bc05001e008003a01a00a7f83901bc0d906a034019e0cc06282801380910474001fe0e106c034018a0a0dda0fc0780380102041aaa1c507f03c01c807e0385d02aa84e817407a01f00f00770007f83b81c80de06a02dc15f780b003e01c008003e019009dd02aa83c01900700245540e283f01e009d04081f00e005e020c081fc083ab8ba01c50a7047023009e04e01b80bc05b027810404001d00c803ae013c08203700f8074034019e284001fa0f9073835c1760b78003f41f20d806b82de000f9073835c193c5078034419e0910380182000f907a039c1c00cf06383178a10007e03841a80d0067833014009d03e01e3b59ac0cba1c508003f41f20ef06081f00f1740aaa0fc07801f00e1abcba05550700183b51740aaa0e00307141fe0f907703901a80cf05802bc152091045821010004f02080b80590007f83e01dc0e406f03501740b605802bc13e08ee283301900ba04e010407bc50b803e01980c805402000e204f02080c0051c507c03c01c00cf057827c102071020eaf0b003e01c00cf04001c40de066032014009e0490106b12e804b813c06e03200dc06002f00700138a0c003c81c408203801b80c005e0290137e03141760b605782b413a09104300eb5885c0100071032013c09a030016cb023804d022810406002d015008003a014dda5fa07803901a80cf064830017c0bb05b82c415e0aa047021009a04101d00d805b7e8ba212805602a007003001300239f98d81c80d4064830416e0b0050827012208403601500a004101f8073b584781e00e4060828413c07e03c01c00c204101870235785800f206102f014008202000ef141e00d50380130091c80d406783141600a004e82478a04e024f6a376808f8a10007f839019e0cd02700fc021e40c205e028012408203e01e00c0041c507f833c19a0910275d02aa83e01c007803076a35785c0100071037014009204501800b71b02d815c09e02080ff8a0c105b82bc15208eed46af07f03e01e00e006082000dc06402a012408a0410180082000f9078037c1a80c105c0104060020ed46af2e91554130018,0x1da91d531d141ccb1c4b1ba41b191a6519d819171897180c178f16eb1694164815ef1589152514c3147713f713d512fa1298123411ea11ad115610f2105a0fcd0f810f420f030e1d0d780d210c890c0b0b570aca0a3f09c2094f08c407b50742065a05b3053304e904860463043e03cd0351030702bb022e01e2019800ca004c0000) else (0x208087c01c20cf06002b81580a00488230109ac42e008003881b80a004501800b4053c00c803881a80d206403000a7ab1c0ccba1700660320100071037019009e04101800a6f012804001e40e2064026012008a03801800a40480180086b132e87142e008504001e40e206e02780c35887142820e106f03401800a004001e40e203e01800bc05bc20de06b035017c0bb05b82c415c0ac050027412203aed60e106a033c14009d0488204083d58e060e0066032018008003881900c004f02080f807803801800a758197438a0f807803b81c20cf06402a014009d04c024411c084d6065d0e285c0100079038813c06002f016f6b0be04b01f20e106f0340140080038810405e02d0066b131a8714180079038810407c03701800bc05b0007203841a80cf062828013a09104272033c1960ba05802bc1580a90470213e41dc0b005782b415209d0470212000ff07203841bc0d4067831414009d0427141e00e003801a80cc060d6065d0e285c010007d03c81c40dc04f0185f810007f038816c09e04101dff83e41dc0de06d82ec13fd58e066362e884b815c0ac039019009e03e01b80c002400e0026802a414009104702331b17442500ae05602a006e0300046af07f030010007103601900a004f02080f807803801865c0e284d81740b603b010402d2c03d81ac07803001680933019007203201680ac054026012008a004d5e0e006001fc0e407103201800a8050027810407c0300107b03041760b705300dbb01760b0056824410d0007e83e41b80d70648314179cfc1f80f007203841a80cf0628280108081020e350e283f019e0c004001c40dc04f026010407c03001780a404c008d6265e31a83f019e0c004001c40dc04f02080f806002f014809b2e87141fe0e1068033c1900c6056829814009e04e825812208a042010405e029e2833c1760ad050027412208b0448213bc15c0a8053821bfc1c80de06c03501a00cf063025811c08bcf06282c015a0a004e8246740ba03681ac07c03c01d80cb8a14103901680ac04c02080dc03e01900946008a037010007c032005d5e5550e283801980c80306082dc15e0a9048e002d810004101f00f0070037013008003e01900b0022e8030013c09804001840a004f024810407c03801b8080033ca0c505b82c015e0a9d620c004001840a004f02080f807001d00ceb1070030010007102a012408203700f8066aa833019004c0246783301920af054827412397038a14007f83b81800b005782b412208e040010407c038014007f8a0ff07702ec1600af056e5d0e28330190005e806282e01600a9042ff83b81c80be05802bc15a0a904772033c18a0bc058028013a09104675638185c01980c805602000fa07103701900a004f0185fa0e283c01980c805602a0082031ff07e03e81e00ee07003781800be05bf141f80cc06402b008203d,0x206620521fd51f551ef21e3e1d7f1cf21c311b801b0d1a32196418d718231789170b168e161e1593153c14af144b13f5132712de126b11b7115110fa10700faf0f660f1d0eb90e1f0d440c760b740af60aba0a3009da097608eb0894083b07ff074e068d064405b7052a04eb049503ba0363032402db026b01fb014700d400570000)) else (if page < 25 then (0x5540e284700c204d01e008003a01400371425c0f007002780c003e01800bc05a01e00700132e87142300d403081680a804c02400e004001f00c80523806102d810403e01d00cf141ca0bc05c02c8138098d6065d0e284001c00c105d82b80be02e00fe5d2e8071423c09c02f00f804001f00c803b2e974038a09c00f806c0320170097142000ff077037817c0bb05bf142820f007003001760ae054027810004101f00e006001e00cf141e00e006002ec15c0a804f0274130091046010407c03000fe352fc87142820f007002f01760ae054027813004f02080f806001fcba5d00e285041e00e006002ec15c09e04e826011804101f00e006002900fe340e283c01c00c005d82b815009d04c024408203e018007f1a050419e0b6057026009e04502080f807403000f80732e87141e00e0060027813008002080f806002f01680a003c00ecba1c5070017c09e01fdda0f0070033c18a0bb0548274102041cba5d00e283c01c00c005d82b815209e04c010407c030016807f5885801c007102b015009e04100deaf070017c0ac054027807f57955038a11e08c038010a04f01f00e004001f00c803801541067813c08a04101f00e806e030017807c038019e283c01c20a104c024408397438a0f005d02d8130070027810407c02d00f8074031c50a082d80a804101f00ec06e01d00d806402c004cf06282dc1600af05682a412374438a0f006002ec15e0a9048821008203e01e00c73c18a0bb05802bc15a0a9048f6030016809004001d00c802f901a00cf06282f815e0ad048e5d0e283c01ca0c002080f0070030014cb023803c01800b404802000e80500179e0c505f02ec15e0ad04880eb3c18a0bb05b82bc152091c505d82dc15a0a9048eb032e87142e011804001c409e03801800bc05a02000c80532e87142e00f004f021410006e02780c005a01ecba1c50b803c01ca0c002080c00532c01e00c005a02400d802f57955023c11807f013c08a03b01c008003e01900500130016c04101f00ec06e03000e806400f550230038014808003e01900a00280097e438a0f007083401800a904f027013004101f00f006002f01680740218004101f00c004e01d00c801f2e955038a12e03700f806e03001780b401d40097830016c04f022810407c03701800bc05001f00c80432e87141e006f02780bf2e97e0ba01c50a083c01580a804e0260078038018008003e01a8c0300100049022810405a02900c80533c18a0be05b82c015e0a90426b10e283c018008102080a72e033c18a0b005782b40740369b02d807c03801b808c02d97019e0c505802bc15208401d00db2e033c18a0af05682a412203aba01c507803841a00c005702b415009e04e026012204101f00c2e807141e00e1068030015c0ac054827813809102080f806001b00ceb12e807141800ae04f010407c03000e806758197438a14101e00e004001d00d006402d74019e0c0027810407c030017807c03a019005001358974038a0c005702a013c04101f00c003a019d606342e807141e00c005b82b815006002080f806001f00e8066aa047823004f01f00e005202000f8074032016,0x23932313226e21ba2163210c207f1ff21f7f1f1b1e4f1d831ca81bb31af21a3e1970192418a417d61763170a164915a4154d149913f4139112ea1287122611c3114310c51062100c0fc30f020e680df50d9e0cea0c6d0bed0b050aa20a150956090a083c07be075b0702069c064505d2056c049e03c3033602a902020168009a0000) else (0xc685540e284601c00cf06602bc11c06002c015407002000f806402e0140027141e00ae050826012204101f70235781840b405902280672e87142820f006002dc10007803881b80c205e02b012008203e018702358197438a16004001840a004f0100067e41d00e407003781a80cf06282e813009104702100c003a01600a2aa030010006e027810407c0300178074032004d6065d0e284001e00e006082f81780b804081040611c036818409a04501e008003a014e005d02700c004101ee5d0e285041c008003881840a804f02080f806002f00f80672e87142e012e0700278100071030013c07c030017c001fe0e406a033c17609fb004701e00cc058024411c08804001c00c2056028813c08a04100e8053811abc2c008003081580a004f010007403397438a0f006002ec10006102f014009e04101f00c005e019ba01c507803801800bb04f827010204101f00c005e019dda0f0070033c18a0bb04f8270102041d5c1c508e046007803801000740320138e00f005602000e80640178d0bf01c507803001760ae04f827013009104001c40c204101f00c005fab8ba01c50b8027013008003881b809e04802080f8061c08d6065d2aa071428208003081780a003e010007c03200ed6065d0e2839019e0b00488230111c5078038019e0b00488230110070030702358197438a16004001840bc04f010007c036017,0xfe00eeb0e870e2e0d530cc60bee0b540aad0a3c09f30932088b0834074e06c10600054c04cc044c03f5030d02590198012500a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1626 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11275 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000100009000000080000000400000000001012000000100000182900010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11276 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11276 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11276 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11276 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11276 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11276 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11276 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11276 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11276 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11276 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11276 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11276 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11276 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11276 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11276 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11276 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11276 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11276 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11276 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11276 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11276 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11276 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11276 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11276 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11276 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 26, refAt (1600+i.val)<11276 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1626) : refAt i<11276 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11276, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1626) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11276, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1626
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80f03dbc067c134506a3823a81a8e12de06a3850e81a8e108206a384bc81a8e17fe06a3822181a8e026206a3814e81a8e11f206a3826281a8e093e06a3826581a8e08ba06a3822c81a8e167e06a381cf81a8e073606a383c481a8e012e06a3804981a8e011e06a380bc81a8e053e06a380da81a8e0d4607b7830981ede114e07b7849c81ede0f6e09c582f882716041a09c584c0827160a6a09c583fe82716049e09c5807b8271601f209c5830582716032609c580ed827160a6609c586178271604ce09c581ba8271606f2057e807cc024c01f3008f007cc2ffc01f30ba7007cc12fc0d8900f78262803de093e00f78287803de108200f7807b803e601f209c5807d82716175209c585288271603b6060a83dbc2e54068d06a380da81a8e080e06a382eb81a8e0bbe06a3814781a8e0ffa06a3856981a8a06c3047501b0c32c406c30a1d01b0c314406c30bff01b0c0d840f6f07b103dbc0c140f6f084503dbc127c0f6f058103dbc13140f6f009303dbc1cbc0f6f074303dbc110c0f6f029b03dbc2d540f6f035f03dbc07540f6f0977057940d860a060361862880d860cce0361865880d8608ea036180bc80d86143a0361814f80d8617fe036181b081ede08ca07b783d081ede0e4a07b7838d81ede0e6607b7839881ede08ce07b784b781ede098a07b7842081ede093e07b781c081ede12f207b785e181ede0a1e07b7826581ede088607b7852881ede026207b780ea81ede116e07b7846181ede187a07b784ce81ede036a030e81b0c0e6c06c30c5101b0c152c06c3017301b0c11d406c30cb101b0c287406c3029f01b0c2ffc06c3046101b0c117406c3045901b0c1dcc06c3036103dbc0a6c0f6f0b5503dbc05640f6f038103dbc13140f6f072f03dbc1d0c0f6f061f03dbc25bc0f6f0a1103dbc1edc138b058104e2c024c138b003304e2c022c138b03a104e2c184c138b01b304e2c311c138b0a47030841ede101207b783ba81ede03aa090882c0c13140b03074302c0c1f540b0304c302c0c187c0b03070d02c0c12fc13890381814d80e06126e0381851180e0616c6038184c980e06082a05fe81b0c118406c3045d01b0c314406c3054b01b0c100c06c3050301b0c0e6c06c3017301b0c11d406c30cb101b0c287406c3029f01b0c2ffc06c3044301b0c025406c3013101b0c0d84070303a101c0c282c0703061301c0c06cc07030c4701c0c30f4070307b701c0c236c0703061101c0c07540703096f01c0c0a3c07030a4701c0c22140703027b02b240d8617fe0361822180d86012a0361823080d8608ba0361822c80d860ee60361828180d860736036182a580d8602e60361823a80d86053e0361847e80d860e5e036183a180d860c3e036184b780d8614220361865b80d860c220361852380d860c26036181b080e0610ce0381813c8197206c3038901b0c187c06c3072f01b0c1c3406c3039b01b0c2ffc06c30a1d01b0c1e2406c3029d01b0c110c06c3013101b0c23e406c3015501b0c025c06c3009301b0c117406c3050301b0c11d406c3026b01b0c185406c30ad701b0c1f8406c3096301b0c0d840703049f01c0c294c070308a701c0c04840703012501c0c02f4070305db01c0c1c0c0703058101c0c12cc0703056b01c0c0e040b990a4780bc8291e03660a4783358291e0ea60a4782278291e04c20a4781268291e04c6057a81b0c25bc06c3045d01b0c116406c3017901b0c2ffc06c306a701b0c13f406c3076f01b0c25e406c3045701b0c18d406c303610523c1fd4148f01d50523c12fc148f099d0523c1b14148f056d0523c05fc148f060b0523c0964148f000d0523c1b3408a5096383a18258e0faa096383978258e12de0963850e8258e01f60963851e8258e0b52096382878258e0242096385288258e0c26096380d982e4211fb0a1d047ec0a7411fb0bff047ec110c11fb0131047ec23e411fb0093047ec118411fb045d047ec116411fb0773047ec140c11fb0667047ec0e6c11fb0475047ec0a7c11fb04c5047ec210411fb0b3f047ec127c11fb0979047ec23f412c7044704b1c111412c701ef04b1c2a5c12c70beb04b1c291c12c70c5704b1c184412c704bf04b1c06d412c706c50609423f6143a08fd814e823f617fe08fd8221823f6026208fd847c823f6098a08fd824f823f6108208fd84bc823f6099608fd8230823f608ba08fd822c823f6167e08fd83b9823f6073608fd83c4823f6012e08fd8049823f6080608fd8281823f608ea08fd814f823f612de08fd84b1823f604f208fd82f8823f611fa0cb98106832e60c260cb9865a832e6196e0cb98308832e607120cb98550832e60e2e0cb98362832e60ada0cb982b5832e60c160cb98006832e604b60cb98618832e6039e0cb981f6832e609ae0cb980e4832e606ea0cb98133815fa196f0461065bc1174196f0459065bc1dcc196f039b065bc05e4196f0bff065bc06d4196f0c3b065bc113c196f0c13065bc14d4196f0263065bc2494196f024d05d0432d6143a0cb5814e832d602620cb5847c832d612f20cb58265832d608ba0cb5814f832d601ee0cb5807c832d6016a0cb585d4832d615420cb58305832d61876061084b1c287412c7029d04b1c2ffc12c7044304b1c04c412c708f904b1c131412c7049f04b1c210412c7097904b1c132c12c7046104b1c117412c7045904b1c2cfc12c7009704b1c024c12c7008f04b1c100c12c7050304b1c0e6c12c7047504b1c05e412c70cb304b1c315c12c70963065ac184c196b08a7065ac24e4196b0347065ac2e54196b0611065ac0e24196b0aa1065ac1c5c196b069b065ac1b14196b056d065ac15ac196b063d065ac182c196b000d065ac096c196b0025065ac073c196b03ed065ac135c196b01c9065ac0dd4196b026702bf42a860aca0aa185508159a12c7009304b1c023c12c7050304b1c287412c7029f04b1c0a7412c70bff04b1c06cc12c70963065ac305c196b0ba7065ac12fc0d890c57807c8315a1967029f0659c0a7419670a330659c0ea4196703ad0659c02841965) (ReplayFast.packedGroup 3 0xf78262803de093e00f785ff803de088600f78098803de053a00f7847c803de08ba00f78351803de0c2200f7827e803de092a00f7823a803de12de00f78287803de08b200f7859f803de073e00f781cd803de0f1200f780aa803de02f200f780d9803de0f6e00f7821d803de0be200f78106803de157600f784de803de034a00f7807b81216090a09c5807c82716150e09c583058271603b60a5083dbc06cc0f6f084103dbc25e40f6f04c503dbc127c0f6f045d03dbc11640f6f0b3f03dbc2ffc0f6f044303dbc04c40f6f0a1d03dbc0a740f6f08f903dbc023c0f6f039b03dbc11d40f6f017903dbc32cc0f6f0beb03dbc315c0f6f051103dbc083c0f6f00f903dbc26f40f6f053503dbc182c0f6f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x443007bc04c401ef029d007bc23e401ef04c5007bc127c01ef04cb007bc117401ef0459007bc2cfc01ef0093007bc023c01ef039b007bc11d401ef029f007bc1a8c01ef0611007bc03dc075b061301d6c2a84075b071701d6c02d4075b069b01d6c18bc075b056b01d6c18f4075b002301d6c0eb4090b00a10615403de108200f784bc803de143a) (ReplayFast.packedGroup 0 0x1ef0a1d007bc210401ef0979007bc2ffc01ef))))
def a0 : List (Nat × Nat) := [(123,0x35798d038a0e4070030015e09d04c0244118080038818008203e01d80c003e019), (124,0xaa8141042017809e04502080dc03e019), (432,0x1c507803001760a104f026012206002080f8060019), (448,0x6ed078038019e0c505d82bc102041), (704,0x6ec2aa071423c04f01f008003e019), (1150,0x357997038a0e006002ec15e09e04e826012208c04001c40c004101f00f0060019), (1201,0x35717e038a170070033c1760af04882000e206002f813406001f), (1315,0x9403b81a00cf05d82bc15a09104600e0060029), (1360,0x1d58e0617007202000e206e02800c005a029), (1579,0xd5e0e002f815009e01f), (1625,0x18d0aa81c508c038019e0cc05782380c005501c008003e019), (1626,0x38198d038a141072033c1760af04882000e407102f8130082030016807c032012), (1627,0x32e03b81a00cf06283001760af0548278130091046021010004101f00f0074019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b0052c2874014b045d0052c1164014b07730052c03d4014b05af0052c024c014b07570052c04c4014b039b0052c11d4014b029d0052c0344014b05b70052c0294014f060b0053c0864014f06c50053c1974014f00bd0053c02c4086500a585ff80296143a00a5807a8029601a200a582db80296088600a5809880296053a00a5847c802960a0600a58085802960dfe00a58049802960eae00a5822c80296012e00a5804a8029608ea00a5813580296053e00a5812a802960a1200a5861d80296039e00a5830880296187a00a5830980296074200a5845980296071200a5801e80296074e00a5805380296014a036183fa80d8608ae036183b780d8606e2036181c380d860b0e057e801ec0e24007b03a1001ec2ffc007b036b001ec0db4007b0375001ec0dcc007b068b001ec1bbc007b057f001ec224c007b011b001ec1734007b0111001ec00f40b8900a7804b8029e012600a784e58029e074e00a783a58029e014e036181dd80d86186205c68184c09240613055d0184c272c0613025b03a54086608ba0219822c8086601360219804980866011e021981cd808660c160219849280866090a0219860a808660fea021983b78115a040f039b0103c3144040f054b0103c05cc040f04750103c32c4040f0a1d0103c2ffc040f06670103c0d84040f02150103c0814040f060d0103c0804040f039f0103c1ec4040f03050103c2114040f008b0103c127c040f009302c04081605360205814f8081608ca020583d0808160e16020583928081608ce020584b78081614220205826280816126e020585118081616c6020584bb808160816020582178081610be020584b580816139e020584b480816168e020585a5808160ebe0205820680816040a0207810381532040302150100c056404030b550100c0a6c0403039b0100c11d404030a1d0100c208c04030bff0100c11840403060d0100c11740403039f0100c11640403008b0100c1dcc0403008f0100c024c0403009b0100c0274040307890100c12fc0403070d0100c1cbc040307430100c187c0403096f0100c080404330611010cc0864061307f50184c1dd4061308090184c115c061309770184c21dc061301db0184c1dbc06130a310184408660536021981cd8086617fe021982c0808661446021985b18086610ee021980ed808660c16021981c5808660bce0219856e80866004604d68100c0a7c04030a110100c0e7c0403015d0100c05640403029b0100c05e4040301b50100c14d4040301630100c1ff4040304e30100c08040433062f010cc2d7c04330809010cc2c3404330297010cc102c0433042f010cc08640a79062f814d818be143a062f814f818be17fe062f82c0818be0bbe062f849b818be1446062f85b1818be050e062f83af818be0816062f8217818be0432062f85a382ada097f045d025fc1164097f029b025fc2874097f029d025fc1314097f0b3f025fc24dc097f0a23025fc2d8c097f0221025fc102c097f042f025fc1214097f060b025fc076c097f0227025fc0fe4097f0629025fc13dc097f052d025fc1c1c1365048583b9812160736048585ff81216124a048585d3812161466048584e58121618ae06c4810ac2874042b0bff010ac110c042b0093010ac00e4042b07b1010ac0c14042b0845010ac127c0b01003985ff800e6088600398098800e60cce0039823a800e6143a00398411800e608c60039822f800e6053a0039847c800e6007202158232808560f4202158392808560e36021583988085608ce021582628085610820215824f8085612f2021585e1808560a1e0215845b808560996021585288085611860215807b808560c2202158178808560efa021583028085618be0215807c808560366021584de8085603b604a8807bc119401ef0467007bc131401ef049f007bc199c01ef0a1d007bc210401ef0979007bc0a7401ef08f9007bc132c01ef08c3007bc143c01ef07a1007bc25bc01ef0725007bc1c2c01ef0469007bc09ac01ef029f007bc06d401ef0c85007bc059c01ef07fd007bc11f401ef0b3b007bc252416f9003985ff800e6088600398098800e6143a0039814e800e611f20039804e800e6012e0039804a800e60126003981cd800e608ea0039814f800e608c200398306800e608ba003981cf800e608b2003983b9800e60f120039807b800e608ce00398386800e60e5e003983a1800e60c3e003983ea800e6042a00398308800e6090a00398309800e610ce003981c4800e60cba00398285800e6114e003981c3800e6007204bf805c812fe017a04bf83b7812fe0d2604bf822b812fe001a04bf83fa8135a090b029f0242c187c090b072f0242c1d0c090b0a110242c1c34090b039b0242c2874090b0bff0242c1d4c090b024d0242c1954090b076f0242c115c090b07f50242c12fc090b04850317c177c0c5f056b0317c092c0c5f0023026b41216053e0485830f812160e5e048583a1812161422048583a98121603660485850e81216053a0485847c812160b520485805a812160172048581478121613b2048582b38121611b6048585fc812160346080e810ac2844042b0459010ac05e4042b01b5010ac14d4042b0167010ac058c042b07fd010ac138c042b0607010ac093c042b0201010ac220c042b03ad010ac184c042b0485010ac177c042b0b3d010ac1fd4042b0a69010ac2d7c042b0457010ac20fc042b03d3010ac2f1c042b076f010ac1ebc042b07ab010ac176c042b049f010ac009c042b028f010ac047c042b048f010ac1514042b021502374177e097e05df82298177e001a06928242c28f4090b05a90242c18dc090b028f0242c047c090b05450242c086408dd03ad82038177a01ef045d007bc116401ef039f007bc2ffc01ef0443007bc04c401ef0a1d007bc0a7401ef08f9007bc199c01ef039b007bc0a7c01ef04c5007bc210401ef0b3f007bc127c01ef0979007bc03dc075b044701d6c1114075b01ef01d6c2a5c075b0beb01d6c315c075b061101d6c03e4075b01b501d6c2e740c15) (ReplayFast.packedGroup 3 0x361830380d8612de0361850880d8604f2036185ca80d860c220361845980d86148e06128053c1ec4014f05030053c042c014f0bff0053c2874014f045d0053c1164014f07730053c03d4014f05af0053c0a74014f06ff0053c024c014f07570053c025c014f00950053c0e6c014f029f0053c1314014f02190053c18e4014f0c3b0053c073c014f09790053c1844014f0c3d0053c121c014f06130053c193c014f03a10053c22cc014f03890053c1dbc014f07990053c115c014f07f50053c0094014f02490053c0dd4014f06ef0053c15fc014f02630053c099c13190025807a8009617fe002584e5800960d36002583f3800960e96002582fe80096001a002580128135a014b0bff0052c110c014b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbcb00d7c14cc035f056700d7c046c035f0b6f00d7c0a34035f047100d7c205c035f08d100d7c06bc0905036185ff80d8608860361808580d86143a0361822e80d8608b2036183b980d8601ea036182d780d86012a036181cd80d8604ba0361823a80d86053e0361814e80d86014a0361805380d8608ce0361839780d860e860361830f80d860cba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd100d7c2ffc035f044300d7c04c4035f017900d7c06d4035f04df00d7c064c035f0c4b00d7c306c035f0b9d00d7c184c035f01db00d7c25bc035f049300d7c1b94035f) (ReplayFast.packedGroup 0 0xd7c1314035f))))))
def a1 : List (Nat × Nat) := [(18,0x3811abcaa811e030815009e04101f007c032004), (28,0x1c507003001740af04f027413009104602000e206002080f8060019), (30,0x4b02500c004001c408a04101d00e006c03001700b4052005), (82,0x6340e283801800bb057827813009104001c40c204101f00c0038019), (83,0x1abcc681c50a083c01c00cf05d82bc13c09804882000e006102080f8060019), (123,0x197438a17007f838019e0af05482441180800388180082030), (215,0x6af2fc03c019e0c506002dc15e0a904882000e2064030817809e04101f00f0070030), (256,0xcb81c507803801800ba057827813a09804882300e206002080f8060019), (258,0x1ac0cba1c5078038019e0af04e8244102041), (259,0xe283c01800a104f026012206002080f8060019), (266,0x1c507803801800ba057827813a098048823010006002080f8060019), (268,0x6af31a05041c00b604f026009e04502080f8032012), (388,0x2aa04781b80c505e027410a06102780f804001f), (432,0xc681c507803801800bb057827813a098048823010006102080f8060019), (470,0x15e0ad054827411808b), (578,0x6af2e8155023c118070027813004f022810406e019), (751,0x155023c086042017809e03b010007c032004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x545825081516073e0545814e8151617fe0545850e8151601a2054583c88151608ca05458233815160886054580988151602160545823a8151602f2054582318151608be0545814f81516149205458316815160b520545834381516017205458431815160a1e05458147815160f420545839281516044205458508815160a7a0545813b815160b6a054583a781516117e054582068151609460545814281516108e054580da8151617ba054585ef815120a7b0469029ec0a3c0a7b065f029ec11f40a7b0121029ec12940a7b01b3029ec1d4c0a7b08db029ec068c101d0345814e80d1617fe0345822180d160216034581bc80d1601a2034583c880d1602620345847c80d1601260345841180d1608c60345862f80d160eae034582d780d160b6e034582c280d1605020345806f80d1601ae034581a2814f60fea053d822b814f6097e053d822c814f609be053d8277814f60cf2053d862c814f60996053d82f3814f6195a04a8826fc0a1409bf0bff026fc0de409bf00d1026fc119409bf0467026fc0a7c09bf029d026fc11a409bf0cab026fc197c09bf047d026fc18dc09bf059f026fc02c409bf0477026fc11bc09bf04d1026fc2dc409bf0865026fc102c09bf042f026fc090c156d04bf84f8812fe195604bf835381dba068b0bff01a2c110c068b010b01a2c0de4068b00d101a2c317c068b058501a2c035c068b00df01a2c16dc068b028501a2c0a74068b079101a2c04c4068b08f901a2c1194068b046701a2c0554068b009301a2c0e6c068b0345025fc0db4097f0433025fc1cac097f04ef025fc19e4097f0631025fc2a9c097f0637025fc132c097f0bd5025fc11bc097f0477025fc1594097f0471025fc102c097f042f025fc090c097f028f02a640d1617fe0345822180d160216034581bc80d1601a20345862f80d160b0a0345806b80d1601be034582d780d160126034583ab80d1602620345814e80d1611f20345823280d1608ce0345823a80d1610460345825080d1604320345865680d1602460345809280d16017a0345837280d160cb60345833f80d16190e034580ed80d1608ee034583d080d160e160345832f80d160f5e034584d780d160b3e03448258c0a7409630bff0258c2874096304430258c042c096303790258c0344096307910258c04c4096308f90258c1194096304670258c05540963039b0258c11d4096303710258c1dcc096304930258c16bc096305b70258c1614096300df0258c035c096303610258c32ac0963070b0258c197c0963050f0258c18dc096300b10258c1b84096308470258c134409630b710258c11bc0963024304c94124e0a06049382328124e08ce0493823a8124e02f20493850e8124e1046049382318124e08be0493814f8124e17fe049383438124e0172049384318124e0f42049383928124e0442049380ea8124e187a049384ce8124e094a049380da8124e114e049382518124e1112065e81b8c2ffc06e3044301b8c042c06e3037901b8c317c06e1037983d880de60d060379838e832aa06e30bff01b8c110c06e3010b01b8c16bc06e3029d01b8c1bfc06e3046501b8c119c06e3015501b8c04c406e300d101b8c23e406e305b701b8c161406e3028501b8c037c06e300d701b8c0d8406e30cab01b8c197c06e3063701b8c167c06e300b101b8c11dc06e3046f01b8c134406e305ff05b840d86050a0361827780d860cf20361831880d86154e0361831b80d860996036181dc80d8608de0361823b80d860ae2036182ff811c2027b0bff009ec110c027b010b009ec0274027b0093009ec2874027b029d009ec1184027b045d009ec1164027b0773009ec03d4027b0757009ec1bfc027b05af009ec0d84027b060d009ec0e7c027b013d01b8c0dac06e3070d01b8c187c06e3073f01b8c197406e3043301b8c16dc06e3058501b8c038c06e307f501b8c29a406e30b5f01b8c035c06e3045701b8c0f4c06e3076f01b8c0dc41309036b83d880dae17fe036b822180dae0216036b814e80dae08ba036b822c80dae0ee6036b807a80dae0dfe036b804980dae0eae036b804780dae0736036b814f80dae098a036b810c80dae0c72036b832680dae12f2036b824380dae0c9e036b83b780dae08ae036b83fa80dae004a036b81b980dae0146036b81bb80dae0ac2036b814080dae01be036b865780dae1096036b831380dae0e2e036b85b980dae0dee036b835a80dae0c5206aa809ec1184027b0361009ec1834027b039f009ec2ffc027b0443009ec042c027b0a1d009ec1174027b0459009ec1dcc027b00f5009ec16bc027b029d009ec1bfc027b0093009ec1d5c027b0131009ec0274027b00d1009ec16dc027b0585009ec035c027b013d01b5c1c3406d7061f01b5c197406d7043301b5c167c06d707e101b5c02c406d700e301b5c2d7c06d704d101b5c0f4c06d704b102e5404f617fe013d8221804f60216013d850e804f608c2013d822e804f608b2013d83b9804f601ea013d8068804f60b0a013d806b804f601be013d8140804f60b6e013d8098804f6053a013d847c804f606c2013d8306804f6073e013d8049804f60eae013d804e804f60736013d823a804f6053e013d810c804f6035e013d8308804f6027a036b83fa80dae16be036b822b80dae0772036b83b780dae0d4e0cae809ec1424027b04c5009ec1934027b0155009ec025c027b0095009ec024c027b0a1d009ec09ac027b029f009ec0a74027b036d009ec10cc027b036b009ec0dd4027b0379009ec0dcc027b06ef009ec15f4027b0263009ec0f24027b028d009ec1714027b013d0249c1724092705e30249c12fc092706130249c06cc092704070249c247c092504bf8381812fe0d2204bf842e812fe0c8a04bf84f5812fe0c5204708249c25bc092701790249c06cc092709bd0249c14cc092701db0249c069409270a130249c21440927022904b4410ce01ea043382ef810ce139604338125810ce0e96043380118135a06db009301b6c023c06db024901b6c272c06db074b01b6c008c18a9) (ReplayFast.packedGroup 3 0x34581bc80d1601a20345847c80d160f220345825880d16068a04d183b98134608b204d1822e81346094204d181cf813460a8a04d182d7813460b6e04d182c28134601be04d1806b8134609a2054d8277815360cf2054d83188153618b2054d8265815360772054d82fa81536195a04a88268c2ffc09a304430268c042c09a303790268c034409a305850268c037c09a302810268c16dc09a302850268c16bc09a304650268c119c09a301310268c0e6c09a3029f0268c0a7409a304690268c32ac09a3065f0268c11f409a3050f0268c18dc09a300b10268c1b8409a308470268c13440a9b0b7102a6c11bc0a9b086502a6c102c0a9b042f02a6c090c156d05458411815160ee60545822c8151608ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33814f800ce17fe003381c0800ce098a00338397800ce0e860033830f800ce12de00338508800ce068a003382c0800ce01260033801981346011604d181d0813460c2604d180d981346188e04d1852381842068b084d01a2c264c16c1013d850e804f61046013d8231804f6053a013d85ff804f60886013d804e804f60216013d8098804f6027a) (ReplayFast.packedGroup 0 0xce16aa0033814d800ce07360033823a800ce143a))))
def a2 : List (Nat × Nat) := [(25,0x5f80e283c01c00c005d82bc12208c04081e00e004101f00c003e019), (158,0xe283c01c00c0057827813a098048823010006102080f8060019), (418,0x2aa87142000f0072035019e0bb05781f80f0070), (432,0x1ac42fc0bb04001e00e206403081780ba05602a013c08a03e), (437,0x6af31a07141e00e00600278130080038018409e04101f00ec060019), (438,0xd5e5540e285041c0085030813c07c03b01c008003e019), (440,0xcba1c507803801800bb040018409e04101f00c003e019), (444,0xcba1c50b003c0100070030813c040019), (537,0x155023c084030813c07c03b010007c032004), (585,0x32e974438a17007803001760af04882000e206102f8150082038), (600,0x197438a0f007003001760af04f024410006102080f8060019), (607,0x32e9740b4e5550e28580100061028013c040019), (623,0xd6065d0e285c02c00f006c0274100078030817409e04802080c003e019), (670,0x6b032e97e8ba21c5068033c15e09104601c40da048)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33824f800ce12f200338265800ce0aca003380198159a038b046100e2c1174038b045900e2c1dc4038b038300e2c0e8c038b0bff00e2c110c038b013100e2c2874038b029d00e2c23e4038b009b00e2c023c038b009100e2c0e6c038b047500e2c16a4038b00b500e2c02e4038b056700e2c2bf4038b0c8900e2c1314038b084100e2c2cfc038b049f00e2c25e4038b050f00e2c00cc038b060d00e2c0714040f0a510103c198c040f0a330103c0ea4040f03ab0103c1c44040f059d053640716098a01c5824f807160a1e01c5822e8071608b201c5859f80716070601c585ff80716073601c582218071615fa01c58098807160ace01c5814380716074601c5804e80716011e01c580488071603ba01c5811080716009e01c585be807160fc601c5814b80716038a020783888081e0d76020785368081e003e02078646813d2038b084100e2c0e8c038b03a900e2c0ebc038b063d00e2c2954038b03b704504013e08ba004f836a8013e021e004f83088013e0f8a004f827b8013e1756004f81c58182a006706370019c143c0067028d0019c11740067029f0019c0a74006705030019c074c00670c3d0019c184c0067011f0019c14040067046f0019c0f1c006701110019c0f240067010f0019c1014006706110019c2df4006701b50019c30ec006703fd0019c2e340067060b0019c26e40067004f0019c09bc18ed0023823a8008e19620023850e8008e18a2002384118008e08c60023822f8008e08b6002382a58008e02e6002380198008e0ef6002383598008e08b20023822e8008e08c20023862f8008e040e002380118071602c201c58341808120047077b0011c11640047045d0011c118400470a1d0011c208c004704630011c117c0047045b0011c2ffc004704430011c024c0047010b0011c008c038b07b100e2c1a0c038b080700e2c1cac038b09cb00e2c1f9c038b0c8103a54008e17fe0023814e8008e0886002380858008e0dfe002380988008e013a002383bd8008e08b20023822e8008e08c2002382328008e08ce0023850e8008e1046002382318008e08be0023814f8008e01a20023847c8008e0b6e002382c28008e050a002380e28008e0942002381cf8008e00460295827780a560cf20295831b80a560996029582b280a560ace029585b780a5608e20295814a80c2e08ee030b818580f3e094a03cf808f80f3e0a0203cf823780f3e051603cf820580f3e085e03cf812182ada061705650185c0a3c061706370185c101c061705d70185c1f4c061704a30185c1bc408dd02a782f880a9e0a2202c0814ac0a54054f09f30153c1e3c054f03cf041e4008e17fe002382218008e02160023850e8008e01a2002382c28008e02620023814e8008e11f2002383bd8008e08b20023822e8008e08c2002382328008e08ce0023801180a9e0dca02a7836d80a9e0ace02a780568197a0047077b0011c11640047045d0011c208c004704a10011c0e7c00470bff0011c110c0047010b0011c1614004702810011c024c004707570011c0274004704610011c1194004704670011c11d400470a1d0011c118c0047045f0011c116c004700230153c2c04054f07f50153c125c054f076d0153c1a9c054f07ab0153c1ed4054f08af0153c009c054f0c810153c22c4054f046f0153c18ac054f08290153c11dc054f062901534008e053e0023822c8008e08ba002382308008e0e4a002383d08008e0e16002385088008e12de002383958008e012a002380498008e143a002384118008e08c60023822f8008e053a002385ff8008e1396002383f38008e0e96002384638008e0046030b825480c2e09ae030b823f80c2e14da030b80ed80c2e09ee030b81bf80c2e156a030b847a82c8a038b0bff00e2c2874038b00d100e2c16dc038b028500e2c110c038b013100e2c0a74038b08f900e2c1164038b045d00e2c1184038b046500e2c119c038b047500e2c208c038b046300e2c117c038b029f00e2c140c038b01c50185c13bc061706790185c18dc061704cb0185c159406170b6f0185c11c4061701d50185c30f4061704a50185c270c0617011f0185c11dc061705ff02374071617fe01c5822180716021601c5850e8071601a201c582c280716026201c5822c8071608ba01c582308071608ea01c5814e80716038a030b805e80c2e0db6030b82b380c2e015a065e80e2c11d4038b045900e2c1174038b046100e2c1e84038b096f00e2c1c94038b040300e2c140c038b0bff00e2c2874038b00d100e2c16dc038b028500e2c110c038b013100e2c0a74038b08f900e2c042c038b009700e2c024c038b046500e2c119c038b017900e2c208c038b046300e2c117c038b07e700e2c1d2c038b025b00e2c3204038b055500e2c18dc038b03f300e2c0fc4038b066b00e2c1294038b03a100e2c0714061706e50185c11c406170b6f02b24071603aa01c584ce80716039201c580e280c2e036a030b813380c2e046a030b825180c2e10d2046e8103c1dec040f04590103c1174040f04610103c1194040f04670103c1314040f04750103c2874040f0bff0103c199c040f02c70103c0b24040f049f0103c0814040f071b0103c1ccc040f07310103c25e4040f06370103c110c040f0bc30103c11c4040f01310103c03dc040f08b70155400ce18a2003382a5800ce02e60033823a800ce19620033850e800ce1046003385ff800ce073600338103800ce027a0033814d800ce16aa003380b0800ce02b6003380af800ce0d0600338102800ce08c20033822e800ce08b2003383b9800ce0066030b830680c2e073e030b83cb80c2e0f12030b804980c2e09a2030b838680c2e0e5e030b83a180c2e0c3e030b84b780c2e0866030b83fa80c2e1682030b842680c2e16c2030b822b80c2e135e030b84bb80c2e0ede030b80ed80c2e1462030a8268c2d5409a3029b0268c0a7c09a3029d0268c131409a302190268c193409a309370268c288c09a30b630268c18a409a303f90268c076c09a30adf0268c102c09a304130268c2a6c14bd) (ReplayFast.packedGroup 3 0x29580bc80a56143a0295814f80a56053a0295828180a5603a60295861e80a560c260295810380a56167e0295801980a5604f60295806580a56019e0295809580a560c22029580da80a5604de0295829a80a5612de029580b380a56088e03468095c0e0c025703a30095c2ffc025704430095c025c025700950095c02440257039b0095c0e2402570c3f0095c19ec0257057b0095c309c025708930095c135c0257012b0345409be036a026f82e8809be0a6a026f80d581ff2040f029f0103c140c040f01d30103c30f4040f06130103c025c040f00950103c1cbc040f061f0103c26e4040f01b50103c1844040f08670103c1974040f01210440400ce143a0033814e800ce11f200338262800ce1082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f810e8013e03ba004f81108013e009e03cf85be80f3e0fc603cf814b80f3e061603cf830880f3e0de203cf808880f3e08de03cf83e280f3e0b8603cf85d580f3e0716060a8185c05e406170bff0185c13dc061705d10185c182c06170267034e40a5608ba0295822c80a560ee2029585ff80a5608860295809880a560136029581cd80a5608ea) (ReplayFast.packedGroup 1 0x4f85ff8013e0886004f80988013e0ace004f81468013e0aca004f82628013e093e004f831b8013e0a1e004f84208013e12f2004f822e8013e013a))))
def a3 : List (Nat × Nat) := [(17,0x38a0f0060028413c098048810407c030), (25,0x35798d038a17009b038019e0bb057827c13809804882000e206002800f8070030), (39,0x6af31a03fc1c00cf06002e815e09f04882000e206e03201800a004101f00f0076030), (149,0x55406002000e2051022810407c03001680a403a019), (226,0x65c0e283801800af04f827013009104001c40c005f02080f8060019), (259,0x6ae2fc07142820cf05d82bc13e09103880c003a019), (311,0x1dc0d006282f81760af054824411c08c), (330,0xc681c507003001760af04f827013009104602000e206002080f8060019), (339,0x38a0980428130090018), (389,0x634077033c17c0ba05782a412208003d0104076030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf780f6825aa0197029f0065c0e04019704c501034013e0736004f80118013e031a004f823a8013e1962004f850e8013e18a2004f85ff8013e0886004f80488013e011e004f80aa8013e009e00cb83d88032e108a00cb81758032e093e00cb81d18032e070600cb82628032e08ce00cb83868032e0e5e00cb830f8032e08ca00cb80918032e04a200cb80be8032e0f3a00cb82fb8032e137200cb81dd8032e04b600cb83068032e0eb200cb800f8032e04fe00cb826b8032e019600f78389803de110a00f781af803de01ee013781d8815ca024707b10091c127c024704c50091c119c024704650091c1cd4024703830091c0e8c02470bff0091c110c024701550091c025c0247008f0091c024402470a1d0091c03840247060d0091c00ec024708850091c0d7c0247068d0091c15cc024705710091c2a1c0247059b0091c2f640247013703ac400ee0f62003b824f800ee098a003b8233800ee08ca003b8048800ee011e003b804b800ee01c2003b8306800ee08ea003b83a1800ee12da003b8397800ee12de003b830f800ee0e1a003b81c1800ee1692003b8422800ee02f2003b814e800ee17fe003b80ee800ee11d2003b8195800ee0bde003b823f800ee00760123860e8048e0636012384bf81132007707b1001dc127c007704c5001dc1d0c007707d5001dc18740077072f001dc180c0077061f001dc0e0c00770853001dc0a7400770bff001dc197400770351001dc1ecc00770b27001dc096c00770021001dc099c0077003b0091c123c024709b70091c080c090500f781d1803de075e00f783ac803de004200f781db8228201c304750070c1ec401c3049f0070c131401c3072f0070c25bc01c303830070c2d2401c301790070c0a7c01c3029d0070c2ffc01c305030070c074c01c3026f0070c30f401c3031b0070c0cac01c30c1d0070c197401c300070070c220401c300b103ce4013e17fe004f82218013e0262004f86288013e0cce004f80118013e031a004f86588013e08ea004f80bc8013e143a004f814f8013e053a004f847c8013e01c2004f80be8013e07be004f80198013e08ca004f83d08013e0e36004f83988013e08ce004f84b78013e098a004f84208013e093e004f84bc8013e1786004f82878013e0996004f84618013e116e004f85288013e03ba004f84748013e1302030e8019c0a7c006700e10019c0f7c006702510019c2ffc006704430019c04c400670a1d0019c0a74006708f90019c0554006700910019c0e6c006704750019c1184006701c50019c1174006704590019c1dc400670a2b0019c0e8c006705f70019c0eac0067025b0019c0eec006700330027c1834009f004f007bc02dc01ef00cf007bc322401ef04c5007bc18f401ef049f007bc09fc01ef050f007bc032c01ef0a51007bc2a1c01ef066503e24032e02f200cb810e8032e03ba00cb81108032e0f9200cb82ca8032e089600cb81f48032e127e09068019c1174006704590019c1dc4006701310019c026c00670a1d0019c081c006709b90019c00cc019704470065c1114019700cb007bc033c068d00e185ff80386088600e1809880386143a00e1814e8038611f200e183338038608ea00e184118038608c600e1822f8038601c200f78232803de0f4200f78392803de0e3600f78398803de08ce00f78262803de108200f7824f803de12f200f785e1803de0a1e00f78265803de118600f7845b803de14a200f7807b8048e11d206048070c2ffc01c304430070c04c401c30a1d0070c0a7401c308f90070c055401c3008f0070c024401c3039b0070c11d401c304610070c117401c304590070c1dc401c303a30070c0e0c01c301c50070c0a5401c3060d0070c013c01c300b70070c033c01c30c890070c131401c30b3f0070c127c01c3050f0070c038402470a510091c1ee402470bd50091c2a1c024707c50091c04dc0247063d0091c28cc024703a90091c0eac024707110091c167414d900e1822e8038608b200e1850e8038617fe00e1822180386026200e1823a80386016e00e1806780386191200e1859f8038604f600e1814a803860ee200e180488038602f200e1814f80386053a00e180ee80386044200e180708048e0c22012380958048e0c26012380d98048e1886012383a98048e08960123837e8048e088a012381f2813e201c3027b0070c117401c304590070c1dc401c303830070c0e8c01c306670070c0e6c01c301790070c287401c3029f0070c2ffc01c301b50070c13dc01c3044d0070c0c2c01c30ad30070c1bf401c3060b0070c098c01c3097f0070c166c01c3024d0070c0e2c01c30a030070c005401c30a97031e4013e08ba004f822c8013e0ee2004f81c18013e0746004f85ff8013e0886004f80988013e143a004f814e8013e11f2004f81cd8013e08ea004f80278038601b200e184428038615fa0c88806cc1cbc01b3096f006cc2ffc01b3039b006cc0e8c01b30091006cc023c01b30c8f006cc187c01b3045d006cc04c401b30097006cc025401b30179006cc287401b301dd006cc23a401b30613006cc17bc01b300e1006cc127c01b300d90091c04840247065d0091c219c024706110091c06d4130100d9852980366191e00d9838680366070600d9814e8036611f200d982d1803660e8a00d982ed803660b5600d9809180366024a00d9832e80366096a00d9825b803660f6600d98440803660b1e00d9838980366004200d9806c81d6201c307430070c1cbc01c3070d0070c0e0c01c3045d0070c116401c3039b0070c2ffc01c3050f0070c1a9c01c306370070c1dbc01c304570070c1fd401c304d70070c1c4c01c3031d0070c047c01c301210070c11bc01c3065d0070c26bc01c300e105be40c760e5e031d84b780c76143a031d814e80c7611f2031d82d180c760e8a031d805680c760246031d809280c760cba031d83d780c761102031d81e980c760616031c8027c2ffc009f04c50027c2104009f049f0027c25e4009f050f0027c132c009f004f01e7c2944079f08a301e7c1b740f89) (ReplayFast.packedGroup 3 0xcb82308032e08ba00cb822c8032e0ee200cb81d18032e011600cb80488032e012a00cb804b8032e013a00cb80658074e0c1a01d380e28074e0c1601d386168074e071601d3826b8074e0f2601d3800f817da038b029f00e2c1d0c038b072f00e2c187c038b0a1100e2c25bc038b01d900e2c13dc038b0c4300e2c1844038b061300e2c219c038b065d00e2c04841101013781cd804de17fe013781d1804de01160137804e804de012201378305804de185a013781c5804de09ae013783c9804de003e0137864681792024701dd0445403de053600f7814f803de053a00f78511803de16c600f7810e803de03ba00f78110803de0a5600f78296803de046200f78119803de044600f78112803de12d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35f00e9c127c03a7021d00e9c077403a7022100e9c131403a7061d00e9c1cbc03a7074300e9c242403a7088b05124032e16aa00cb814d8032e08ea00cb85998032e01ee00cb82628032e08ce00cb83978032e0e8600cb84b78032e12da00cb80918032e0eea00cb82328032e08ea00cb85998032e01ee00cb82628032e0e1a00cb81cd8032e17fe) (ReplayFast.packedGroup 1 0x9f00230027c0634009f04750027c32c4009f0c510027c013c0197029b0065c2d54019700cb00e9c1ec403a7))))
def a4 : List (Nat × Nat) := [(25,0xcb81c507803801800b0057827c13809804882000e206002080f8060019), (29,0x1c50a083fc1e00e006002bc13e09104602000e006002080c003a019), (39,0x7141e00c0050826012206002080f8060019), (108,0x1ab8c681c50a083fc1c00cf05d02bc13e09104001c40c004101d80c003a019), (112,0x71425811c08c03c01c00c005d82bc13e09104602000e006002080c003a019), (123,0xdda1c507c83c01c00cf057827c102041), (145,0x10007f83e41dc0e406f035015e09f), (155,0xc6855406002e816c04a02080f807603000e806401c004), (226,0xd5c5f80e284b02500cf05b82bc13e09103880c003a019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f0173c024405cf04750173c0a7405cf04c50173c18ec05cf06390173c193405cf09790173c121c05cf064f0173c1dbc05cf04570173c1fd405cf02330173c1bfc05cf05af0173c0a5405cf00b70173c032405cf07990173c2c6c05cf048b0173c0b9c05d306b50174c15cc05d305710174c166c05d305fd0174c32bc05d303b5035d40b9e17fe02e7850e80b9e088602e7808580b9e08c202e7822e80b9e08b202e783b880b9e053a02e7811980b9e052a02e7813d80b9e070602e7804780b9e012202e7823a80b9e053e02e780ee80b9e188602e7830980b9e05ce02e9830680ba60d2a02e982f780ba6195e02e9838880ba614da06ba8173c11d405cf021d0173c09ec05cf04590173c1dc405cf0bff0173c110c05cf008f0173c05e405cf02e70174c03fc05d300e70174c1aec05d304910174c096405d3018704a140b9e08ea02e7811080b9e03ba02e7822c80b9e0ee202e781c180b9e074602e785ff80b9e088602e7804780b9e012202e780bc80b9e053e02e7814e80b9e145602e7835c80b9e0b3a02e7812880b9e06ea02e7812d80b9e09ae02e7813780b9e0b2a02e7861380b9e0c2202e7812c82292052b0c97014ac035c0b09023385ff808ce018a023383c8818b204630bff0118c110c046301310118c042c0463039b0118c11d404630a1d0118c0a74046300e30118c119c046304650118c11840463045d0118c1164046307710118c0e0c046301d30118c32240463065d0118c02e40b6101d380688074e021601d3806e8074e11e20afc8071c0a7401c70bff0071c287401c700d10071c1e4401c704430071c04c401c708f90071c042c01c700e300e9c218c03a708fb00e9c1b9403a705af00e9c035c03a706db00e9c159403a70b6f00e9c11c403a7063700e9c325c03a702e700e9c10ec05d100e3814e8038e17fe00e3850e8038e01a200e383c88038e088600e380858038e073600e3823a8038e104600e3810e8038e03ba00e380e98038e046600e381188038e0ee200e3822c8038e08ba00e382508038e073e00e3814a8038e0e9200e384548038e0b0a00e3806f8038e01ae00e381858038e05d600e382238038e088a00e383d08038e05ca00e38071818c205d707710175c116405d704750175c088405d70bff0175c110c05d701310175c287405d708230175c118c05d7045f0175c0bac05df02ef025240c2e09de0caa8177c0e7c05df029d0177c2ffc05df00d10177c1e4405df04430177c04c405df08f90177c042c05df009d0177c208c05df04630177c18dc05df04770177c1f8c05df02970177c0bbc0617065f0185c19e406170c590185c132c061705f50185c32b4095102ef85ff80bbe088602ef809880bbe053a02ef847c80bbe01a202ef823a80bbe0dc202ef859480bbe08de02ef8385826ba05d707710175c088405d70a1d0175c0a7405d708f90175c05e405d7029f0175c06cc05d70b8b0175c310c05d709bd0175c128c05d7020f0175c083405d707250175c0b9405d704ef0175c19e409f90295827480a560ee2029580ee80a56053a029585ff80a56143a0295806880a560f220295822180a5602620295823a80a5610460295823180a5608be0295807880a5601de029582d480a560d0e0295805c80a560c5a029583bb80a560f420295838580a560e4a0295847480a56094a0295809080a56023e0295846180a560cbe0295823780a5612f20295845f80a56135e02ee8118c0e8c04610233814e808ce17fe0233850e808ce01a2023383c8808ce088602338098808ce11f2023380aa808ce0216023381cd808ce08ea02338411808ce08c60233822f808ce053e02338281808ce187a02338549808ce0462023383b8808ce094a02338249808ce0e9202338454808ce0b0a0233806f808ce01ae023381b0808ce0f4202338392808ce0cbe023384ca808ce1166023380da8128a046300d10118c2ffc046304430118c042c0463039b0118c11d404630b9b0118c080c046305b10118c22a40cbd020381c18080e01a2020380988080e01220203814e8080e0b520203805c8080e19460203857e8197a03a7029d00e9c2ffc03a70a1d00e9c034403a7079100e9c110c03a7013f00e9c04c403a7010b00e9c024403a7039b00e9c11d403a7046100e9c117403a7045900e9c1dc403a703a300e9c0e0c03a70b9b00e9c043c03a7060d00e9c074c040704470101c111404070ae50101c16a4040700b90101c328c04070afd0101c12240c0d01d385ff8074e088601d380488074e070601d3834a8074e053a01d3850e8074e01a201d383c88074e021601d3823a8074e053e01d380e98080e0e92020382c28080e01da0203806f8080e195e0203831b8080e08de0203823b8080e135e020380f48080e03d60ae480e9c2ffc03a7044300e9c024403a7038300e9c1a5403a7047500e9c0e6c03a7010b00e9c04c403a7013f00e9c0a7403a70a1d00e9c034403a7079100e9c117403a7010f00e9c0e8c03a7022100e9c23e403a7025500e9c03c403a705a900e9c02e403a7062d00e9c328c03a70afd00e9c159c03a706a700e9c18dc03a701d30101c11dc040707e30101c0a5c0407030b0101c1844040701110101c080c046306130118c046c0463011f0118c0e24046307af0118c1b44046303d5036b4080e053e0203814e8080e0366020386218080e137a020381078080e041a020381248080e06960bc480e9c0e0c03a70bff00e9c0e6c03a7044300e9c2bf403a703a300e9c1e4403a7013f00e9c023c03a700df00e9c27a403a706d500e9c29cc03a7065300e9c1c4c03a7037300e9c12bc0b25010f81108043e143a010f814e8043e11f2010f80688043e053e010f82818043e187a010f83098043e0196010f83a48043e0b0a010f81428043e01da010f80738043e01be010f86578043e0c6e010f82378043e0bfe04768065c0344019705a90065c02e40197062d0065c046c0197011f0065c159c019706370065c11bc01970a3b0065c090c019704770065c037c0197010f0065c29cc0f5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x180ad8000601ee000182628000608ce00018386800060e5e0001839a800060e860001830f800060e7e000182328000612de00018379800060faa000182308000608ba0001822c800060ee2000181d18000607060001804580006012200018047800060216000181748000616fe000185b08000606ca000181258000604ee0001842d80006103a00018486800060b4e0001856b80006063e0001800080b9e01ce02e7853680b9e106a02e780da80b9e08a602e7824780b9e049e02e780ca80b9e105608368125c1cbc04970b610125c0634049704670125c1194049704610125c1174049704590125c1dc4049703830125c0a7c049707430125c187c04970a110125c28740497073f0125c1c34049701790125c1974049706070125c03ac049708730125c29ac04970c7f0125c1674049703310125c0a040497024b0173c11fc05cf01b30173c26c405cf088704e0403de01ee09368118c11d404630a1d0118c2ffc046304430118c02440463008f0118c042c046302310173c0de405cf04610173c117405cf04590173c1dc405cf02e70175c1cd405d7073f0175c0ba405d708f30175c16bc05d707490175c03ac0cb902e9839780ba612de02e9830f80ba602f202e980ee80ba611d202e9830980ba610e602e9832e80ba610b602e9830880ba612fe044c8173c2ffc05cf0a1d0173c110c05cf010b0173c0de405cf04610173c117405cf04590173c1dc405cf03830173c0e8c05cf07b10173c055405cf) (ReplayFast.packedGroup 1 0x60046000180c68000619620001823a8000602f20001850e8000618a20001814e8000617fe000181cd80006009e00018118800060536000185aa8000602c2))))
def a5 : List (Nat × Nat) := [(0,0x38a0f0060028413009102080f8060019), (101,0x35785e02e00ff077037819e0be05d82000e2064030817c0a804f01c00c005a019), (113,0x35787141e00e006002bc13e09c04882000e206102080f8060019), (123,0x6ed0e283c01c00cf057827c102041), (135,0xd5e5f80e285e02e016007f837819e0be05d82bc12208003881840a8038018008003a019), (233,0x14106782000e2061027812408a0380180080032014), (257,0x358197438a14106782000e206102f813c078038018008003a019), (280,0x7141e00e006002bc13e09c04c024410006102080f8060019), (281,0x1c08d5e0c004001840be04f022810407c030), (330,0x1c08d5e16004001840bc050027808003a019), (372,0xd5c5f80e284702300ff06782bc13e091030808003a019), (389,0xe0465d0e28580100061028013c040019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x667015bc3294056f0461015bc1174056f0459015bc1dcc056f0b55015bc06dc056f0a1d015bc0a7c056f015d015bc0adc059304c50164c18740593072f0164c1d0c0593061f0164c180c059307d50164c1fcc0593046d0164c130c059302c50164c259405930a650164c260c0593047b0164c288405930a0f056b40ade02ba02b780ac80ade126e02b7851180ade16c602b7849680ade01f602b7856c80ade15ee0a62807dc279413cd002b8628800ae0cce002b8658800ae143a002b814e800ae053e002b8000800ae0542002b8540800ae031e002b8411800ae08c6002b822f800ae08b6002b85ff800ae005600fb83bd803ee0d6600fb8163803ee059200fb822c803ee12f200fb822e803ee08c200fb8232803ee0e6600fb8233803ee098a00fb824f803ee099600fb807d80ade04ca02b785d180ade14f202b7815b80b4e118602d3809881a5a01f7077b007dc116401f7045d007dc118401f70465007dc119c01f704c5007dc127c01f702c9007dc25e401f70667007dc208c01f70463007dc117c01f70bff007dc2b8c01f702ab007dc023401f70131045b400ae1962002b850e800ae053a002b814f800ae0002002b8150800ae1502002b80c7800ae18a2002b85ff800ae14ee002b8049800ae005600fb83d8803ee060a00fb8422803ee093e05808015c2ffc00570a1d0015c0a740057029f0015c0a8400570a810015c29dc005701310015c0e6c005701e70015c078c005701df0015c07840057018f0015c0644005701b70015c00ac01f70467007dc1cbc01f70743007dc187c01f70465007dc1f5401f707f3007dc16e401f70461007dc117401f70459007dc1dcc01f70771007dc0e0c01f700fb0169c0b1405a702910169c322405a700cf057e40b1608ce02c5823280b1617fe02c584d480b16133a02c583ef8183201f70287007dc03ec058b0a3d0162c143c058b0a510162c260c058b088d0162c263c058b09a904eb400ae17fe002b850e800ae053a002b814f800ae0542002b8540800ae14ee002b8098800ae11f2002b80aa800ae011e002b8048800ae0cce002b80c7800ae0322002b8262800ae1082002b824f800ae12f2002b831b800ae0996002b801580b1608e202c5816280b4e058602d382b980b4e0ae202d3823080b4e0e6202d382b280b4e0ace02d381e680b4e078e08ce8162c0a74058b06630162c008c058b071b0162c1164058b0461022e400ae143a002b8262800ae093e002b85ff800ae053a002b814f800ae0542002b8540800ae14ee002b8098800ae11f2002b8420800ae12f2002b8265800ae011e002b8048800ae0cce002b80ef800ae031e002b80c8800ae1046002b8231800ae08be002b801580b16058602c5823080b160f4202c5839280b16116e02c5846180b16130602c5843a80b160fe602c584cd81812058700930161c023c0587039b0161c28740587029d0161c0a7c058702a10161c2a0405870bff0161c1174058704590161c1dcc058707710161c2cfc058707570161c0e0c058702190161c2e8c058706110161c3004058700110161c09dc05870a2d0161c006c0587063d0161c0284185502778049809de012202778228809de1396056a8125c18dc0497050f0125c159c0497087b0125c1bc40497028d0125c2df4049705c30237400ae1082002b84bc800ae098a002b824f800ae0cce002b80c7800ae143a002b814e800ae0046002b822c800ae08ba002b8230800ae18be002b83d0800ae0e4a002b845b800ae10ea02f08011c0e6c0047018f0011c2ffc004707730011c315c00470a330011c0eac0047002b04884000619620001850e8000618a2000184118000608c60001822f8000608b60001814e8000617fe0001823a8000602f20001801180006031a000180008092e0ef6024b83578092e08b2024b822e8092e08c2024b82328092e08ce024b82628092e0c9a024b807b8092e0886024b80858092e009e024b80898092e0f62024b83418092e0466024b83998092e0e3a024b83d08092e0e16024b84578092e16e6024b858e8092e059e024b835a8092e059a024b80ee826ba02270a1d0089c11d4022701790089c013c02270bff0089c1dec022704590089c1174022704610089c1194022704670089c1314022700f70089c110c022701310089c042c0227029d0089c0344022708f90089c1e44022701130125c218c049708fb0125c1b94049705b10125c1594049705670125c2dbc049700ad0125c0b140497043b01614044e053a011385ff8044e143a011380688044e0f22011382218044e02620113847c8044e0216011383bd8044e08b20113822e8044e08c2011382328044e08ce011381d18044e09ce0113823a8044e1046011382318044e08be0113814c8044e043a011380ee8044e0442011380778044e0b62011382db8044e0b0a011380768044e01ce011380788044e0f42011383858044e0e4a0113832f8044e11d2011384418044e1622011380568044e01aa011382528044e0b46011382b38044e0eee0113842e8044e166201138121823da01e30bff0078c161401e302810078c117401e308230078c118c01e304ef0078c209401e306310078c18dc01e307e30078c0ec401e303b30078c11bc01e302350078c18a401e304a10078c20a4095100ef80ee803be143a00ef8068803be0ef600ef822c803be08ba00ef8230803be08ca00ef8233803be09ce00ef8078803be01de011382d48044e0d0e0113805c8044e0c5a011383bb8044e0f42011383858044e0e4a011382b38044e11d2011382528044e0242011384618044e023e0113832f8044e12f2011382378044e0226024b84d780b4a009f0bff0027c11d4009f077b0027c1164009f045d0027c1184009f04650027c119c009f04c50027c03dc009f04430027c04c4009f026b0027c208c009f04630027c199c009f02c70027c0b24009f049f0027c1c6c009f07330027c1e84009f07250027c1cc4009f09790027c18dc009f08b70027c2f0c009f04cb0027c230c009f04710027c07741369) (ReplayFast.packedGroup 3 0x2c9804980b2608ba02c9822c80b260ee602c983b880b260eae02c9814a80b2601da02c9810c80b260c6e02c9823780b260c520476815bc079c056f01df015bc063c056f01b7015bc2874056f029d015bc0a1c056f0a49015bc1a1c056f0023015bc1164056f045d015bc1184056f07a1015bc1c94056f0983015bc263c056f07f3015bc2234151d002b8000800ae03ce002b80f1800ae03be002b80f0800ae031e002b80c8800ae1962002b80db800ae143a002b8628800ae0cce002b801580ade16aa02b7865280ade08c202b7822e80ade08b202b783b980ade056e02c983d880b2606be02c9824f80b26098a02c9839780b260e8602c9830f80b26130602c983ea80b260fe602c9826180b12056f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcb1015bc2874056f029d015bc0a7c056f0001015bc0a84056f0a81015bc078c056f018f015bc0644056f0c51015bc2ffc056f0a77015bc0244056f008f015bc042c056f06f9015bc0adc05a705850169c037c05a702c90169c118405a7030b0169c18dc05a704770169c2dac101502c9808580b2617fe02c982c280b2601be02c9814080b260e92) (ReplayFast.packedGroup 0 0x15bc00ac056f))))
def a6 : List (Nat × Nat) := [(0,0x1c50780300142098048810407c030), (17,0x6af2e804702300e0060828412205f0278114082019), (21,0x1c50780284130091030010407c030), (39,0x38a0f0070030015e09f04c02380c004f02080f8060018), (119,0x2fd07142e00ff06782bc13e09804882000e206102f8150060018), (120,0x1ac4bf21c50b003fc1dc0de06002f810007c03081780b4054028010406001d), (125,0x7c83c01c00d50608204082030), (137,0x38a0f0070030015e09f04c02440e204101f00c003a018), (293,0xeac7030b803fc1c00b704001c40dc0600280104060029), (315,0x155028205e027811407c03c010007c03a01a), (347,0x6af0e283fc1e00a104c024410005002080f8060019), (353,0x35798d038a141070030415e09e04e026012206002f010407c019), (354,0xd5c0ee07202f81600af04f027013008e042017809e041), (356,0x6af31a05041fe0e004f027013008003081780a004f022810407c019)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ab82ce81302018b06670062c11d4018b0a1d0062c208c018b029f0062c152c018b01730062c0c74018b072b0062c1c94018b071b0062c1e84018b0c850062c0934018b00c50155c0adc055702ef0155c272c055703310155c0aac055f02af01a5c1ff40697040701a5c068c0cd90331822e80cc60cc60331823180cc617fe033181cd80cc606560331804480cc60fd6033181c880cc60942033183b280cc6132a0331800780cc6039e04a88195c198c065700930195c05540657069b0195c15ac065705710195c0ef40c79031d823a80c76143a031d814f80c76053a031d85ff80c7608c2031d822e80c7608b2031d830880c760c26031d83bd80c76167e031d862580c761822031d81cd80c760cb2031d810c81faa005700450015c011c005706670015c11d4005701790015c09b4005708230015c118c0057045f0015c25040057002b018ec0774063b02f1018ec1174063b0461018ec1c94063b07a1018ec26f4063b0981034040bc6053e02f1814e80bc60c2202f1830980bc6171602f180f781fda005706670015c11d40057029f0015c152c005701730015c00ac05e3077b0178c0aac05e302af0178c116405e304070178c247c05e303ad0178c117405e307fd0178c321408c1002b8333800ae08ea002b850e800ae1046002b8231800ae053e002b814e800ae17fe002b81cd800ae005602f1839580bc60e4a02f1838d80bc60f4202f1864280bc6049a02f1806280bc618ae02f1815b80bc605d602f1825480bc6001e02f1817780bc6139602f1807c80bc60eca02f181c88022205df08030177c1df405df03ad03fe40bae03b6090e815bc1844056f0613015bc0eb40ff900c581788031605ea00c581d681ff20057039b0015c11d4005701790015c28740057029f0015c0a74005704610015c1174005704590015c1844005706130015c1dcc00570b3f0015c312c00570b930015c196404310001865880006143a0001862880006053e00018000800ae036e002b80c8800ae031e002b80f0800ae03be002b80f1800ae03ce002b801580316018a02b785aa80ade02c202b780ad80ade0d0602b7865280ade08c202b7822e80ade08b202b783b980ade01ea02b7806a80ade098a02b7852980ade0c3a02b7839780ade0c3e02b7830c80ade0fe602b784cf80ade058a02b784c180ade16fe02b7822a80ade144202b7850782b5a01ab0bff006ac24dc01ab0a23006ac2d8c01ab0827006ac03ec01ab0b03006ac2814131d00c5801580316196200c5850e80316053a00c5814f80316000200c5815080316150200c580c780316032200c585ff80316018a00d58233803560e7e00d582328035608c200d5822e8035608b200d583bd803560ee600d583b88035614ee00d5807a80356021600d5857c80356086a00d5807581972018b002b0062c32c4018b0a1d0062c0a74018b029f0062c0004018b02a10062c2a04018b018f0062c0644018b08230062c118c018b045f0062c116c018b04c50062c1934018b00d50062c1ec4018b06830062c0314056f06b5015bc03cc056f02b70175c1dec05d706b30175c1abc05d708070175c116405d7045d0175c118405d702eb0177c1c6405df0ae30177c2e8c0d1102eb839580bae139602eb814e80bae17fe02eb804980bae021602eb813b80bae190207e6815bc1ec4056f029d015bc2ffc056f0a77015bc0244056f008f015bc042c056f06ff015bc0de4056f0461015bc1174056f0459015bc1dcc056f0771015bc31e4056f0caf015bc17f4056f0011035d4031601aa00c5834180316000200c580ef80316031e00c580c880316196200c580db80316143a00c584118031608c600c5822f8031608b600c5806280ade0ef602b7835980ade0d5e02b7822c80ade08ba02b7823080ade0e4a02b783d080ade0fe602b784c180ade135202b784ce80ade133602b7862780ac2018b02990062c0354018b09190062c1a0c018b07b10062c00ac018b0cb10062c2874018b029d0062c0a7c018b00010062c0a84018b0a810062c063c018b01910062c2ffc018b0a770062c0adc018b00910062c023c018b00930062c042c018b00c50175c033405d7071d0175c032405d706ff0175c118405d706610175c1e6405d7045d0175c2c7c05d704590175c037c05d707710175c1aec05d70c790175c00440bf900d5801580356196200d5850e80356053a00d5814f80356000200d5815080356150200d580c780356032200d584118035608c600d5822f8035608b600d5806a80bae05a602eb83bd80bae0d6602eb835780bae08b202eb807a80bae08ba02eb823080bae05ce02eb838c80bae072e02eb857180bae174604a88173c034405cf029d0173c2ffc05cf010b0173c04c405cf08fb0173c16c405cf08f90173c0a0405cf06e50173c159c05cf028d0173c02b405cf0a0d0173c20940cbd02d3806880b4e098a02d3832680b4e12ca02d385ff80b4e14ee02d3808580b4e026202d380aa80b4e0df202d385b680b4e11f602d3847c80b4e10c602d3814280b4e050202d3806f80b4e0dca02d382b280b4e0ace02d3814780b4e051a02d3854e80b4e141a02d3831b80b4e08f602d3865780b4e07720570806ac32c401ab0a1d006ac00ac01ab00d1006ac0a7401ab029f006ac000401ab02a1006ac2a0401ab01df006ac063c01ab0191006ac314401ab0823006ac118c01ab045f006ac116c01ab0bff006ac0adc01ab077b006ac1abc01ab0459006ac035405a707190169c0e5c05a70ae30169c2e8c095100d583bd8035608b200d5822e8035608c200d582318035608be00d5822d803560d6600d5807a803560d5e00d5806880356053a00d58085803560df200d582d8803560fb200d5821a8035601da00d580738035605a600d58277803560bfa00d5806a8197a05a704630169c117c05a7045b0169c1acc05a700930169c1d5c05a7077b0169c116405a7045d0169c1abc05a7029d0169c1a9c05a706370169c1db405a7046f0169c125c05a70a8d0169c1fd405a704a10169c007404ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7a10157c1cec055f09b90157c198c055f0ca10157c062c055f045d0157c1284055f01d90157c12a4055f04bd0157c055414b901d980ec8243a0317096f00c5c28440317017900c5c18440317061300c5c2604031704e300c5c062c055f07530157c21540ffd02ab826280aae093e02ab835380aae08ea02ab850e80aae053e02ab814e80aae04aa02ab85ff80aae08c202ab822e80aae08b202ab830880aae0c2602ab83bd80aae0ee202ab859f80aae189602ab862380aae182202ab81cd80aae074602ab81c180aae0cb202ab830580aae0fd602ab81c580aae012202ab804780aae013a02ab80aa80aae0b5a02ab844a80aae0c7a02ab81d480aae075602ab804f80aae014202ab838980aae0f3a) (ReplayFast.packedGroup 2 0x15c11d4005704c50015c00040057026d0015c32c400570a1d0015c3144005708230015c118c0057029f0015c2ffc005706670015c21040057049f0015c18dc005707b10015c011c005700450015c00ac018b08850062c11c4018b00c50157c0634055f08e30157c0aac055f070b0157c1c94055f071b0157c1ccc055f))))
def a7 : List (Nat × Nat) := [(0,0xe283c0142098048810407c030), (21,0x1abc38a0f00600284130091040018008203e), (106,0xdda100078038018a0c105f02f01700af04e0204082030), (197,0x17e01c80d406783301920c505802bc14209f0488210058028), (236,0x39019e0b705802bc13e084), (341,0xd5e65c0e283801800b0057827013009104001fc0e206002080f8058028), (347,0x5f806282bc13a0910460224058028), (361,0xd5e0fe0780304100071030813c08a04101f00f0060019), (371,0x1abccba1c50a083f81e00c104001c40c205e027810406001d), (373,0x3fc1c80cf05b82c015e084), (376,0xbf01c507f83b817c0b00578238058028), (405,0xd5e14107002000fe06e030015009e03e010007c03200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96f0093c073c024f04ef0093c18dc024f04710093c03cc024f01270097c04bc027304a3009cc1a0402730773009cc27c4027301390104c2004041304a10104c1fac0413010b0104c055404130af503c6404e60ee60139850e804e601e6013981cd804e608ba0139823a804e602f201398411804e608c60139814e804e617fe01398254804e6124a01398286804e6063a0139823b804e60112013983f5804e6071a013981c8804e6074a01398250804e60d4a01398321804e608de01398227804e6034201398149804e6050201398217804e611b601398267804e60a860139821482642025f0a1d0097c13bc025f06370097c11c4025f01270097c03cc025f039b0097c0344025f04750097c208c025f04630097c117c025f029f0097c2ffc025f012f009cc312c02730c3b009cc1294027308d5009cc1dcc02730089009cc042c02730155009cc2bd40f19012f850e804be09de012f831b804be08e2012f8093804be01e6012f833c804be08ea012f84b7804be0736012f8068804be02f2012f8411804be08c6012f822f804be053e012f814e804be17fe012f8254804be03f2012f8252804be0ee6012f84f8804be124a012f8286804be063a012f823b804be0112012f81c6804be0722012f81d2804be11aa012f8352804be0c86012f8237804be089e012f8149804be0272012f8140804be085e012f8131804be032e012f846e804be00a2012f8371804be051a012f809780826078a056880fcc25bc03f3017900fcc101c03f30c4700fcc19b403f3055300fcc069403f3044b00fcc065c12d101cf823a8073e12de01cf814f8073e143a01cf81368073e008e01cf80228073e036201cf822e8073e01a201cf84118073e08c601cf822f8073e08d201cf83928073e0e3601cf86428073e10c601cf81778073e03f201cf83408073e137a01cf81048073e039e02af80cf80abe094202af84d180abe073e02af840780abe1152047c8104c101c0413039b0104c11d4041301790104c2874041308230104c118c0413029f0104c2ffc041304a90104c154c04130b9f0104c140c0413044f0104c06840413066b0104c11f4041303e50104c236c041303ef0104c0fcc0413080f0104c2cac041309530104c06140413024100e1407e608ea01f984b7807e6073601f980bc807e6143a01f98411807e608c601f9814f807e617fe01f984c0807e602ce01f983fe807e608fa01f981d6807e6173e01f98454807e6095201f980e7823520363017900d8c18440363061300d8c0adc0363040700d8c312c03630c4700d8c19b40363075300d8c247c0363055300d8c06940363020900d8c112c0363019704b440596143a0165806880596008a016580238059608ea016580bc8059604da016584118059608c60165822f80596053e016585ff805961282016581578059608ba016580b2806c60ef601b18251806c6094a01b18177806c603fa01b18203806c6188e01b181f5806c60cda01b183a9806c6095201b1848f806c60a3201b18250806c6041e01b18106806c6072e01b18642806c6171601b18147806c6073e01b18520806c609de01b1833c806c6036201f98044807e6099601f9846f807e6026201f98146815a202cb0bff00b2c09b402cb047500b2c011c02cb004500b2c250402cb02af00b2c287402cb00d100b2c059403f3032900fcc07e409dd032981cd80ca608ea032984a080ca6143a0329806880ca6008a0329841180ca608c60329822f80ca6053e0329814e80ca617fe0329814480ca6088e0329822280ca603de0329821180ca6084e0329848980ca6171e032982ee80ca60d0e0329834080ca6094a032980fe80ca60ee6032984f880ca609520329807c80ca617320329845e80ca601120329819480cc6020a033180a980cc607220331846a80cc6115a0331821a80cc60ce2036080fcc18dc03f3067900fcc0e6c03f3045d00fcc11d403f3094100fcc287403f300d100fcc011403f3004700fcc05e403f3026d00fcc208c03f3046300fcc117c03f3029f00fcc2ffc03f301f90198c0d2c066304a90198c0cc406a3077301a8c128c06a304a501a8c0bbc06a3040701a8c311c06a303eb01a8c19b406a3051901a8c2e2c06a3075301a8c128406a3028f01a8c06c406a3020f01a8c083406a3039f01a8c237c06a30a4101a8c022406a3028d01a8c132c06a3013102b440d2e1282034b80bc80d2e04da034b841180d2e08c6034b822f80d2e03b6034b817580d2e03fa034b83e480d2e0896034b81ed80d2e0d02034b80d282a7a0663039b0198c0344066304750198c2ffc0663000f0198c245c0663033101a5c02240697009301a5c042c069705e701a5c1614069700d7062c40cc607360331841180cc6053e0331814e80cc617fe0331813980cc60722033181d280cc6073e0331832180cc608de0331825080cc601be033185c880cc603aa0331823b80cc60486090a818ec023c063b00930242407f603b604f680fcc03d403f3068700fcc1dcc03f3079f00fcc128c03f30b8b02524059607360165823a8059602f20165850e805961046016582318059608be0165814f8059617fe01658234805960e1601658392805960f42016584bb8059614220165817580596190a016582548059605de016585cf8059608fa016584078059602ca01f980fe807e603f2031d82e082eba05df04a30177c129405df03ad03fe40abe143a02af806880abe02f202af814f80abe08b202af830880abe0c2602af815b80abe05e202af83bd80abe0ee602af820380abe07d602af833680abe0a3202af83a980abe036202af807a80abe123e02af814780abe041e02af810680abe16f602af846f80abe190a02af852080abe07fa02af814680abe09de02af833c80abe099602af82b480abe0c6e02af809980abe08ee02af806f81612018b04750062c2874018b029f0062c0a74018b0bff0062c1184018b045d0062c1164018b06110062c184c018b077b0062c1dcc018b0c4b0062c3044018b039b0062c0e7c018b00890062c1e2c0431) (ReplayFast.packedGroup 3 0xa1d0093c208c024f04630093c117c024f029f0093c011c024f00450093c0314024f01650093c06c4024f012f0093c049c0273077b009cc128c027304a5009cc312c03f1012f8022804be04da012f850e804be1046012f8231804be08be012f814f804be053a012f85ff804be0512012f8223804be088a012f80f7804be0846012f8213804be0f42012f8489804be0dca012f854a804be171e012f82ee804be09de012f8340804be094a012f831b804be173a012f83b9804be13e2012f8238804be0952012f845e804be02a607ee8093c0e6c024f029f0093c2874024f026d0093c11d4024f00470093c0114024f01b10093c1174024f00c50093c0344024f08230093c118c024f045f0093c2ffc024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26d009cc28740273029d009cc2ffc02730941009cc04e402cb076300b2c184c02cb01fd00b2c0e8402cb02190044404e608c20139822e804e608b2013983bd804e60736013983b9804e608ea0139814f804e6053a013985ff804e6080e013985c8804e6123e01398306804e6073e01398044804e60432013981b680baa024f04750093c09b4024f) (ReplayFast.packedGroup 0 0x2730461009cc117402730459009cc1dec0273039b009cc11d40273))))
def a8 : List (Nat × Nat) := [(98,0x1abccb81c507003001600af04f026012208002080f8058028), (147,0x6af0e283c01c00c0057827813a0980488230100071030810407c031), (151,0x3579974bf21c507f03941c00af04f0274122080038810407c031), (156,0x1abccb85540e283fc1c00c0057827813a098048823010006102080f8062012), (254,0x3fc1dc0cf05b82bc152091), (375,0xbf45d106282bc13a0910460224058028), (398,0x3579740aa8141070027813004f022810406e019), (404,0x1ac4cba5f90e283fc1ca0e006002bc13c09d04882000e206102080f8062019), (421,0x38a0ff072033c16e0af04881c4082031)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18b80228062e01a2018b80c5806c60ef601b18357806c608b201b18251806c6094a01b181d1806c608ba01b18623806c6189601b18250806c6095201b181c5806c6072e01b18044806c6013601b18085806c6032601b185b6806c611f601b18075806c601ce01b184e8812220327026d00c9c0a7c0327029d00c9c2504032701dd00c9c2e2c032701ef03fb4062e143a018b80688062e008a018b80238062e11c6018b823a8062e04da018b84118062e08c6018b822f8062e053e018b814e8062e17fe018b81cd8062e0316019380c9806c60ee201b1822c806c6094601b18252806c608ba01b18623806c6189601b18250806c6095201b181cf806c6011201b18085806c602aa01b18185806c60df201b1847d806c60c6e01b18431806c601ae01b18238806c60d0a01b1831a806c617aa01b18543806c60c620aa880c9c0e6c032700d100c9c119403270bff00c9c0e8c03270b9b00c9c02240327071b00c9c12240327010b00c9c218c0b61018b81cd8062e143a018b80688062e008a018b80238062e08ea018b80bc8062e04da018b84118062e08c6018b822f8062e053e018b814e8062e1282018b80ee8062e0316019385cd8064e0ee2019382518064e094a019385c58064e03de07f680c5c25040317017900c5c09b4031701dd00c5c112c0317082300c5c118c0317045f00c5c1c94031707a100c5c23a40317097f0340403ce000200f38051803ce11c600f380c6803ce005600f38658803ce08ea00f380bc803ce098a00f38326803ce04da00f3850e803ce053a00f385ff803ce08c200f3822e803ce08b200f383bd803ce0ee200f381cd803ce074600f381c1803ce011200f38048803ce011e00f38085803ce031600f383d8803ce016e00f3835a803ce15be00f380ee803ce036200f38225803ce0ec600f380c9803ce0c1600f382d0803ce192e00f3864c803ce02ce0a4a805bc1ec4016f03a3005bc2ffc016f039b005bc0224016f0155005bc042c016f008f005bc0244016f0383005bc11d4016f0179005bc2874016f029f005bc0a74016f00f3005bc2964016f08a9005bc1bfc016f027b005bc02dc038700c900e1c1bf40387057100e1c1e64038701d900e1c166c0387060b00e1c16840bf901b181c1806c608c201b180bc806c604da01b1850e806c6053a01b185ff806c6128201b185c8806c603ba01b18306806c60f9201b18225806c60d2a01b180d1806c6034a01b18657806c6153e01b183a6806c60d7601b18305806c6075601b1800a817f20317018d00c5c11640317077100c5c238c0317017900c5c09b403170a1d00c5c0a7c0317029d00c5c2ffc0317004700c5c0114031700d100c5c1be40317013900c5c218c03170ae500c5c11140317051100c5c07a4031501398136804e61282013980ee80bc20147002b0051c32c4014704750051c05e4014704c50051c1934014700010051c09b401470a1d0051c3144014708230051c118c0147045f0051c116c0147029f0051c2ffc0147054b0051c05cc014701270051c1ec4014706830051c18e4014709790051c121c014700a3009cc1cac0273070b009cc1c940273071b009cc1ccc027307a1009cc18b40273096f009cc321402730105009cc04e4036306b300d8c201c036309cb00d8c06c40387026900e1c0e84038709f500e1c31240387098100e1c138c0387016300e1c0afc038701c300e7c1424039f01db00e7c064c039f06b500e7c14cc039f078700e7c25cc039f070100e7c2084039f015500e7c1d54109501c385ff8070e0d1201c3815c8070e011201c380498231a03630a1d00d8c208c0363046300d8c117c0363045b00d8c1acc0363080700d8c272c0363047500d8c25bc036307b100d8c18e40363097900d8c121c036304c500d8c19340363029f00d8c2ffc036302b100d8c0bbc036309bd00d8c0e64036301b100e1c1ad40387078700e1c06840387080100e1c0afc038707eb00e1c05540e0101a182038068608ea01a180bc80686053e01a182a9806860a0601a1822780686034201c383358070e07ca01c3846d8070e07de01c381f98070e165601c383f88070e12a601c380c28070e048201c280d8c208c0363046300d8c117c0363045b00d8c201c0363047500d8c25bc03630bff00d8c0bac03630b9100d8c0ae4036302bf00d8c0e7c036308c700d8c024c01110139822c804e608ba01398341804e608ea013983d0804e6190a01398126804e612de01398234804e602f20139850e804e6104601398231804e608be0139814f804e617fe013981cd804e606f201398085804e6020201398044804e60722013981d0804e6073e013982b0804e605de01398252804e6094201398140804e601ba0139806f804e604ca013980d0804e60cd601398400804e6089e0139823e804e6109601398267804e607ea013981f2804e603fe013983ee8150a020b06830082c1c6c020b072b0082c1314020b07b10082c18e4020b09790082c121c020b064f0082c18ec020b0bff0082c1dec020b07730082c1dbc020b03790082c115c020b0105009cc1fd4004900a382628028e024e00a383d88028e0c7200a384bc8028e090e00a383278028e0c7600a3823a8028e02f200a383268028e04da00a3850e8028e053e00a3814e8028e17fe00a382308028e08ba00a3822c8028e0ef600a383b98028e0ede00a381cd8028e08ae00a383fa8028e027200a3835a8028e014601b18306806c6080601b180d88073e0ec601cf83098073e187601cf81d08073e0432008880d8c11d40363029f00d8c0a7403630c1700d8c247c0363050900d8c25bc02c900a3807a8028e073600a383d88028e0c7200a384bc8028e090e00a3814f8028e053a00a385ff8028e0fd600a380498028e021600a380aa8028e06da00a382198028e0dfe00a38051806c60f0e070080b2c118402cb045d00b2c116402cb077b00b2c0e6c02cb0bff00b2c182c02cb021900b2c249402cb008900b2c0e3402cb0a0b00b2c14cc02cb026300b2c014402cb005300b2c01540909) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7330051c1cc4014709790051c272c014704cb0051c31cc0147002f0051c00b4014700c70051c0304014700bf0051c2a8c01470aa5031e400ae0002002b8136800ae1962002b850e800ae1046002b8231800ae08be002b822d800ae17fe002b823a800ae005600a38051803ce031a00f38471803ce01e601c382328070e031601c383d88070e0d0601c3838e8070e0e4a01c3838d8070e0f4201c382448070e137201c380ec8070e0c5a01c383448070e036201c380448070e021601c381bc8070e086a01c3807581aba036303a300d8c0e7c05c1018b82328062e11c6018b823a8062e02f2018b81368062e143a018b84118062e08c6018b822f8062e08b6018b814f8062e053a018b85ff8062e008e) (ReplayFast.packedGroup 2 0x79c1dc401e703830079c0a7401e706750079c03cc03870c7100e1c190c0387091700e1c035c0c6100f381c1803ce120600f383ad803ce075606308060c28b411b100bf8392802fe0f4200bf83f9802fe1306099a8051c317c014707710051c0e0c014704c50051c2ffc014706670051c21040147049f0051c2cfc0147072b0051c1c6c0147))))
def a9 : List (Nat × Nat) := [(21,0xd5e1c50780300142098048820008203e), (81,0x1abccba5d00e2838019c09c038818009e04101f00e003e019), (91,0x6af31a07141e00c005802bc13e09104001fc0e006102080f803a019), (95,0x6b032e87141fe0c105f02bc15a091), (96,0x174013c09c04c02000c205e02d8140078020), (121,0x3589974ba01c504e02000c205e02d014007c03c01c008003e019), (130,0x6af32e974038a0f004f0260100070030813c08203e), (156,0xbf01c507f833c15e09f04700c4058028), (178,0xd5e65c2aa03b81c00c005b02c015e09e04c023810004f022810407c012), (197,0x1abccba1c506002bc13e09c04c0244100071030810407c031), (201,0x1c507f833c15e0ad054827c11c031), (208,0x7141fc0ee06002fc16c0b005782b413c09d0488230112084), (216,0x1e00ba04e01c008203d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1583b9800560f62001581c180056147a001581628005605220015800a800860e7e00218010800ae0ec6002b8309800ae1746002b839c800ae0c16002b832e800ae124a002b806e8190a004304670010c1194004304610010c1174004304590010c0644004307710010c187c004307f30010c1cbc00430a1d0010c2ffc004302690010c24d4004309e30010c29d40043060d0010c24040043065d0010c216c0043010102d7400560e86001583ea8005608ce001582328005608c20015822e8005608b2001583b9800561402001583d880056147a001583b8800560e1a001585ff80056108a0015824f800560106001581af8005613960015801780056005a001580638005602a6001584e48005616a6001583ac800560762089a8009c0074002704670009c1194002704610009c1174002704590009c1dec0027039b0009c187c002707430009c1cd40027072f0009c1c34002700010009c09b400270cb10009c314400270bff0009c11d40027002b0009c0634002708e30009c25b4002709b90009c0764002707710009c18540027060d0009c182c002703a30009c0224002700910009c023c0027009b0009c02740027010b0009c1ecc002706c70009c323c0027025b0009c008400270c4d0009c0964002700150009c004c019308110064c1364019307590064c0e14019303c30064c1a9c019307b50064c2c54019301dd0064c127c019307370064c2614019304710064c05340b61002b814f800ae003a002b8397800ae0e86002b830f800ae08ea002b8508800ae08ce002b8232800ae08c2002b822e800ae08b2002b83bd800ae1962002b83f9800ae0faa002b8386800ae0002002b8136800ae143a002b8628800ae17fe002b82a5800ae0ee6002b80b9800ae0a6a002b8126800ae005600c983d880326147a00c9803f80326010600c9839f80326019200cd83b1803360c2600cd80b380336074200cd84548181a0193029f0064c1194019304610064c1174019304590064c1dec019304750064c1dcc0193024d0064c01fc0193096f0064c287401930bff0064c26f4019300c90066c0684019b05090066c067c019b0c170066c268c019b039f0066c10cc019b080f0066c22a416b100c981268032608ca00c982308032608ba00c9822c803260ee600c9823a8032612de00c983bd80326073600c9850e8032617fe00c9817580326172200c98305803260c1a00c9849280326173e00c981cf80326174200c983038032604c600c984d18203a010707b10041c21140107049f02c0401fe0736007f8230801fe08ba007f85ff801fe0126007f8016801fe0112007f81c8801fe0742007f81cf801fe14ae007f860b8184a005700470015c0114056d001d8000800761962001d850e8007618a2001d84118007608c6001d822f8007608b6001d814f8007617fe001d8262800760c9a001d8015800760322001d80c78007603be001d80f18007603ce001d80b8800760f62001d834180076093e001d800e801fe0e3a007f838d801fe020a007f8316801fe00fe008380ab8020e06f2008384578020e086a008382c28020e0d5e008383558020e01ce008383158020e16d6084a803fc287400ff029d003fc0a7c00ff02a1003fc1a0c00ff007f0041c2a0c010704c50041c1934010706b50041c11640107045d0041c1ec40107071b0041c18b4010707250041c1fcc010707a10041c1ccc010706390041c25e4010704870041c24640107026d0041c208c010704630041c117c010709c90041c22ac010707010041c1aac010704a10041c2674010709310041c27d401070ba30041c12a4010701350041c2d0c1095007f83d0801fe0e4a007f8411801fe08c6007f822f801fe017e007f843a827d2003b04c5000ec1ec4003b0639000ec25e4003b0487000ec193c003b063b000ec127c003b0083000ec01fc003b064d000ec0d9c003b026d000ec2874003b029d000ec2ffc003b0461000ec1174003b0459000ec1dec003b0773000ec1dc4003b076f000ec28f4003b0383000ec115c003b07f5000ec076c003b00cd000ec0324003b01cf000ec1e64003b06b5000ec07e4003b07f3000ec007401ff0763007fc2e8c01ff0981007fc182c01ff0291007fc03fc02770a2d009dc1b6402770101009dc053c027706ff009dc27240277013b02fe400760706001d814e8007617fe001d84f1800761336001d8306800760522001d800e805161206014580a2805460bfa0151826a80546020606fe80a2c31e4028b014500a8c05440ae100ff81c1803fe112e00ff807f82d4203f305f100fcc1444069101db822e8076e08b201db83bd8076e0ee201db81c18076e0ee601db85ff8076e018201db80e18076e16ee01db83088076e1746060a80e7c0334039f00c900e7c1e64039f09f700e7c17c4039f051101a44070e0ef601c383b88070e070601c383b98070e17fe01c380608070e052a01c386578070e020601c380808070e0c8601c382e78070e002201c3833d8070e0bfa01c380748167202e30a1d00b8c0a7402e3029f00b8c0a8402e3008300b8c01fc02e3026d00b8c208c02e3046300b8c117c02e30bff00b8c2a1402e30a0100b8c1dec02e3077300b8c1dc402e3045d00b8c0e0c02e3046100b8c317c02e300a300b8c034402e300c100b8c03cc02e3046900b8c1c9402e3071b00b8c1ccc02e307a100b8c1fcc02e301c300b8c2a0c02e3017100e7c1a04039f0ba300e7c2604039f04a900e7c2494039f0b7700e7c190c039f06a700e7c18dc039f00dd00e7c037c039f047100e7c197c039f047d00e7c16c4039f00eb00e7c287c039f010300e7c055c039f0aad0460405c608c201718392805c60fe6017183d0805c608ca017181c1805c613c601718250805c6003a017185b4805c61206017183ad805c6124601718142805c601d60171831b805c6091201718237805c60aae017180b88073e043e01cf81fa8257203870a0100e1c11740387046100e1c1e840387072500e1c208c0387046300e1c117c038700bf00e1c21d40d01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x459000ac1dcc002b077b000ac05e4002b07b1000ac09b4002b0a1d000ac0a7c002b0b49000ac320c002b049f000ac020c002b035f000ac1bf4002b024d000ac1314002b002d000ac0154002b0057000ac2504002b072f000ac0bac002b060b000ac2494002b05ed000ac295c002b038f000ac0144002b004d000ac098c002b03cb000ac0ec4002b044f000ac14cc002b0bd9000ac1d64002b060d000ac099c1079001380008004e04da001386588004e143a001386288004e17fe0013800e8004e08ce001383978004e0e860013830f8004e08ca001383ea8004e0fe6001382308004e08ba0013822c8004e0ef6001381cd8004e0026001580c880056031e001580ef800561402001584fb800560ee2) (ReplayFast.packedGroup 2 0x43042f0010c0a7c0043029d0010c25ac004301e90010c1aa40043073d0010c12e40043042904d14007608ea001d812480076159e001d84bb80076135e001d84b58007616ba001d83cf800760bf6001d8112800760c16001d801280076004e001d82898007600ae001d814b817d2002b0461000ac1174002b))))
def a10 : List (Nat × Nat) := [(9,0xe283c0142098048820008203e), (10,0xcb81c5078038019e0af04f026012208c03f01c00c003e01e00e0062020), (14,0x76b3811abcc685540e284001fe0fd07c83b81c80da06002bc10a07e030813c08203e01e00ec03e019), (16,0x38a10007e83e41ec0e707203801b40d606782e81600af056827813a091), (63,0x65c08f833c18a0c005802bc10004101f007c032008), (65,0x71423c0f007001c00c004f01f008003e019), (225,0x7023579740aa809e04e026010006102f014009e04502080f0070029), (237,0x1c08d5e6342aa030415e09e04e026012208003081780a004f0228104078038), (252,0x38a0f004281c0098048)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x870028c042c00a301310028c16bc00a304350028c161400a302810028c037c00a300d70028c137c00a304770028c2a9c00a309af0237401360ff2004d84ba801360806004d82818013607da004d814f80136053a004d861c8013614fe004d843c801360fe2004d84b480136045a004d852680136033a004d80fb8013607f2004d82a4801360a3e004d80fd8013603d200088017c0e6c005f04750017c11cc005f07810017c1184005f08230017c118c005f094b0017c2c24005f02750017c0a7c005f029d0017c2ffc005f05f10017c1444005f07250017c2754005f0acd0017c13bc005f06790017c132c005f002f0026c0124009b04370026c0e84009b0c350026c04c4010d004981cd8012617fe0049803380126094e004983098012607420049845380126010e004981998012602160a8a8017c2b3c005f07fb0017c0a7c005f03e10017c17c4005f04030017c0fb4005f08790017c25a4005f022d0017c26ac005f02350017c2474005f051b0017c1574005f01c1028b400b60002002d83c0800b608c2002d8232800b608ce002d8262800b60c9a002d8411800b608c6002d84a5800b60a06002d8584800b604ea002d8628800b608be002d822d800b617fe002d8333800b6093e002d8234800b60e16002d8392800b60e36002d8399800b60f42002d8287800b60c6e002d83d8800b6005a002f8528800be005e00498024801360322004d80f28013603ce004d84e380136151a004d853e801360932004d84cc801361016004d83988013616fa004d834c8013617ae004d81eb801360cbe004d823e801360296004d843680136023a0b208024c208c009304630024c117c0093045b0024c00bc0093039b0024c1e04009304610024c1194009304670024c13140093049f0024c143c0093002d0024c2944009308410024c25e4009306670024c1e84009307250024c1c2c0093094b0024c2c24009302750024c0a7c009304750024c152c009300130024c2844009307f90024c00240055002f8359800be00ce02b28016c01a4005b006b017d400ae0642002b803380bd2002707330009c11cc002704cb0009c2ffc002703a10009c230c0027013100434002612ee000984ba800260806000982818002607da000982848002614fe0009843c800260fe2000984b48002603ee0009852780026157a0009825d8082a00030c510000c0a7c00030bff0000c32c400030a1d0000c00040013026d0004c004c0013029b0004c2d54001300850004c0124001304750004c05e4001300090015c0634005708e30015c03dc005703690015c1314005704670015c1cbc005707350015c1d0c0057061f0015c185400570ad70015c11940057096f0015c1f540057096d0015c26e4005701d90015c11840057060b0015c1174005704590015c1dec005707710015c005400570b7f0015c0d7c005708f30015c056c0057073f0015c0d940057042f0015c0084005707590015c126c005702830015c084c005705390015c178400570bbd0015c10240ec5002181c18008601ae002182d08008602020a6a800ac048c1671000986588002600020009800980026010a0009823a8002602f200098024800260d06000980408002600fa000985aa8002605360009813680026143a0009862880026053e000985ff800260a96000980b980026040a000982308002608ba0009822c800260ef6000983b980026002a000980ad80026005600098386800260e5e000983a1800260c3e00098508800260a6a00098004800861446002185bf8008606ca002185b080086085e002182c080086005a00218010800be0ec6002f80b3800be02c6002f81ab800be08a6002f8006820ca004304750010c05e40043029f0010c1cbc0043061f0010c1d0c00430a110010c14d40043096f0010c26f4004301a10010c1d740043019f0010c2b5c004309a3040740026010a0009823a8002602f20009813680026053e00098024800260d06000981028002608c20009822e8002608b2000983bd8002617fe000985aa8002600fa0009804080026002a00098015800260e5e0009830f800260e8600098508800260a6a000981268002612de0009839a800260e1a000982338002602be000980ad800260ee60009850e8002601ea0009812e8002605d60009830580026124a00098010800260ec6000984c08002609c6000980b3800260ffa000980ea8002604f20009830380026049e000983068002601ba000985ad800260bda0009836980026005a0009802980026020200098004800be0f36002f8311800be182a002f82568162a0043096f0010c1a0c004302050010c11840043045d0010c11640043029b0010c0a7c004302690010c2e44004302b70010c09940043002f0010c2d04004300210426400be005e004d834180136040a004d84b7801361722004d830680136137a004d82308013605d6004d83058013608ba004d822c801360ee6004d80bc801360536004d850e80136053e004d85ff801360b02004d85ab8013600aa004d8010801361792004d83658013613ba004d81498013604c6004d8509814ca005f096f0017c2e44005f029b0017c24dc005f002105b1400ae010a002b823a800ae0092002b8341800ae040a002b8230800ae08ba002b822c800ae0f62002b803e800ae16aa002b814d800ae04da002b814f800ae053a002b8262800ae1232002b831d800ae0c72002b8326800ae0702002b849b800ae1446002b85b1800ae12f2002b856f800ae0c1a002b8217800ae0816002b8243800ae10be002b8327800ae0ede002b822b800ae0fea002b800e800ae03da002b848f800ae12ee002b84b5800ae113e0762800ec10bc003b085f000ec102c003b045d000ec1164003b0773000ec11d4003b026d000ec2874003b029f000ec0074005700210015c1d8c005700270015c25dc0057089f04b54009e053e0027814e8009e03d60027820a8290a0043042f0010c217c0043029f0010c213c0043075d0010c25a4004302230010c0084004f040f0013c2d2c0819) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5580f5801561652005582d7801560c2e047c8029c117c00a706130029c129400a704a70029c019c0ee50051823a801461046005182318014616120051813a801460ff6005184bb801460736005184ba8014608e600518068801460f02005182308014608ca005182338014612960051822f80146053a005185ff801460a1e0051831b8014600a2005383b98014e08b2005382528014e094e005381d08014e0882005380858014e02620053809f8014e0df20053847c8014e087a005380658014e023e005382c28014e08de0053806f8014e048608468028c0e6c00a304750028c11cc00a302750028c208c00a304630028c0a7400a30bff0028c019c00a30c5f0028c129c00a306130028c0e8400a3) (ReplayFast.packedGroup 2 0x14608e6005180688014608ea005183c08014608c2005184118014608c6005184a58014616120051813a80146053e0051814e8014617fe005181cd80146005e005180268014600a6005181d080146010e00518085801460262005181858014611f200518028801560e16005585248015603d2))))
def a11 : List (Nat × Nat) := [(0,0x7141e00a104c024408203e), (4,0x1c507f83901a80d006782f81760b7056827411c084), (9,0x3ab1c0cd6065d0e2830010007102080e006002d), (10,0x8003fc1dc0e406f03501740b605802bc13e08e), (14,0x3b59c08d5e6342aa07142000ff07e83e41e00ee07203801800ba057827813a09103f018408203e01e00ec062019), (16,0x6102f015c0a004d01b808003a019), (19,0x1c508003f41e80f007203541780ac), (21,0x7002b815809e030010407e02c), (22,0x7141e00ae05082781300910400180082030), (23,0x1c507f83c01c80e006002b813c09d046021410007102080fc060019), (36,0xd6263607003301900c005702b0100071037015009e04101f80c003e019), (38,0xe283fc1e00e406782f81760b70568274122084), (40,0x38a0ff07803901c00c0057027813a09104602000e206102080fc060019), (41,0x18d815c0ac04f010407e02c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1730006c1164001b07730006c0224001b06830006c2014001b07a10006c3214001b033d0006c0224001b06830006c1e84001b07250006c1cac001b04690006c281c001b08230006c118c001b0bff0006c0124001b03790006c0404001b004d0006c27f4001b01670006c058c001b047d0006c114c001b000d04194022610460089823180226053e0089849e80226187209fa8024c199c009308e10024c1c94009307a10026400b604ea002d814d800b600f6002d849b800b61446002d85b1800b60a96002d8314800b6044e002d8217800b60816002d8209800b6136606248008c208c002304630008c0004002300570008c0154002307810008c1184002304650008c119c002304c50008c19340023094b0008c2c24002303ed0008c31440023029d0008c095400230bff0008c00b4002300490008c0644002301e10008c078c002301e70008c31dc002300110044c1ad4011304710044c18dc011304ef0044c20e4011300890063c014c018f00c70064c1efc01930a830064c32ac019301330064c2c2c019304cd032f4031e08ca00c782338031e098a00c783268031e0d6a00c782388031e0c6e00c782778031e107200c7838d8031e0e4a00c783858031e08d200c780388031e03ce00c780f28031e032200c784b28031e104600c782318031e053e00c7814e8031e17fe00c781508031e162e00c7832f8031e08fa00c780908031e151200c785908031e08f600c781c18031e000e092e8044c208c011304630044c015c011307810044c1184011304650044c119c011304c50044c1934011306b50044c11c4011306370044c13bc011308390044c2334011307330044c1c6c011308d10044c079c011301e30044c0794011301910044c252c01130b090044c0fb4011302750044c0a7401130bff0044c24d4011300890063c1efc018f0a830063c32ac018f01330063c24a4018f028f0063c2efc018f03dd0063c2b14018f01a90063c25a4018f04830063c2934018f07e10063c08a4018f0b05032f402261046008982318022600ae008983c08022608c2008982328022608ce00898262802260c9a0089835a8022608e20089831b8022609de0089841c802260e660089838d802260e56008982348022612ca0089822f8022608b60089814f80226053a008985ff8022605420089858b802260cbe0089823e8022615120089823d8022601be00898033802260d620089817e8022605e600898075802260dce0089843d80226026605828033c11c400cf06370033c2ffc00cf00670044c29c4011302df0044c1ab414b5001184118004608c6001184a5800461612001181f68004618ee001180388004600aa001183c08004608c2001182328004608ce00118262800460c9a0011813a8004608be0011822d8004617fe00118546800461016001180288004600a600118008802260f6200898341802260d5600898425802260e160089838d802260ff60089824c802260e3a00898316802261176008983588022600ce02dc8008c09d4002308230008c118c0023094b0008c2a34002300710008c01540023039b0008c1e04002304610008c1194002304670008c2c240023045f0008c116c0023029d0008c2ffc002300890008c0044018f07730063c1ac4018f07c70063c1164018f00c70064c129c019306370064c13bc0193071b0064c20e4019304990064c18b4019307390064c32ac0193065f0064c04040193013304774004604ea001184118004608c6001184a580046151a001180388004600aa001181cd800460f02001182308004608ca0011823380046053a001185ff8004600ce001182538004608b2001183b880046070600118063800460c6e001182778004610720011863a8004601820011849180046195e001180088190a018f03830063c2ffc018f046f0063c11dc018f088f0063c037c018f09ef0063c2a44018f0149047540276159e09cc8044c01c4011305030044c0fb4011302750044c0a7c0113029d0044c2ffc011302a10044c271c011309750044c2c5c01130b130044c1c2c011301e90044c29bc0113047d0044c13bc011302870044c2984011306170044c18dc011302970044c16cc08dd005181f6801460a120051849a8014610f2005184b480146045a00518526801461242005185e080146176200518533813820093002d0024c208c009304630024c0004009300550024c0e6c009307810024c11840093094b0024c2c24009303ed0024c31440093029f0024c0a7400930bff0024c11cc009304750024c152c009301730024c100c0093007d0024c0144009302890024c111c009304450024c108c009307a10024c244c009304ef0024c19e4009306830024c132c009300810024c0214009305d70024c0fdc009300530024c0124011309150044c0e84011308a70044c095c011300870044c074c0605008584118021608c60085822f8021609e2008582518021600ce07728040c1e84010304ef0040c18dc010309130040c11cc010306870040c1a0c0103029f0040c108c010304250040c1114010304470040c0a7401030bff0040c30cc01030c410040c04cc010303a50040c28bc0103046f0040c0a1412a1007d8239801f61046007d8231801f600ae007d81cd801f60f02007d8230801f608ca007d8233801f6098a007d8326801f6053a007d85ff801f60d6a007d8238801f601a2007d831b801f611a2007d8277801f60616007d8399801f60216007d8080801f60266007d8372801f6010e007d85b8801f60ace007d81c8801f60742007d8147801f60b56007d8029801f60bae007d832f801f60fc2007d8322801f60f9e007d81e4801f6062a007d845a80bca00af0069002bc01ac00af04a7002bc11640ee50051823a8014608e6005181cd801460f020051823080146104600518231801461296005185848014604ea005185ff8014600a2005783418015e06f2005783928015e0216005780268015e010e005781d08014a00ab045f002ac116c00ab077b002ac1acc00ab0459002ac019c094d) (ReplayFast.packedGroup 3 0x498016801260d0e004983ec80126086a0049806b8012601ce06308016c0a74005b03830016c074c005b010b0016c080c005b05b1032f4004602620011814e8004611f2001182328004608ce00118262800460736001185ff800460cce0011824f80046108200118398800460a1e001184bc8004600260011826580046116e00118309800460ace0011857e800460c2200118146800460cbe001181f580046101a001183968004607fa0b7c8006c0004001b02750006c3144001b08230006c118c001b029f0006c2c24001b094b0006c1e04001b04610006c1194001b04670006c1314001b00550006c015c001b002d0006c0044001b026d0006c01e4001b00430006c11d4001b054b0006c129c001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc783bd8031e0ee200c781cd8031e074600c780438031e021600c780248031e002200c782238031e088a00c783d08031e122600c783338031e0d0e00c7806882b92009304650024c119c009304c50024c1ec400930379024f4004617fe001181cd80046074600118043800460216001181c18004608ea0011814e80046002200498068801260df2) (ReplayFast.packedGroup 1 0xc780068031e031a00c7857f8031e031e00c780008031e18a200c784118031e08c600c785ff8031e0e4600c783908031e0dea00c7822c8031e08c2))))
def a12 : List (Nat × Nat) := [(6,0xe283c015c0a104f0260122041), (8,0x1974bf01c507203801800bb04882000e204f02080c003a019), (22,0x1ac0cba1c50a0833c100071030813c078038018008003a019), (36,0xcba1c50b003c01c0080038013c040019), (40,0x38a10007f83901820be05d82e016e0ae0568278130041), (42,0x18d815c09e04c010407e018), (43,0xc6c0ae04f01fc08203f), (51,0x6af07f038015c09c04001f80f206102a014009a04101f807c032004), (62,0x7141fc0f006002f015c09e048823010006102080fc060019), (64,0xcba1c507f83c01ca0c005e02ec10006102080e0060029), (66,0x1c5066032015c0a804f010407e028), (68,0xe282ec16e0ae04881c4082031), (78,0x7141f80f805e02e0164085), (99,0x38a0f005b02b81420980488200082030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb300a8c052402a3046100a8c053402a3077b00a8c1abc02a3045900a8c0e8c02a304a700a8c01a402a30c2100a8c11c402a3063700a8c13bc02a3070b00a8c1c9402a3096d00a8c053c02a3008700a8c0e7402a30ae300a8c0b5402a306bd00a8c1bec02a3096b00a8c25a402a3018700a8c206c127d014f82328053e08ce014f838d8053e10c6014f80688053e053a014f80858053e0262014f836d8053e11f6014f82b38053e015a065e80a6c2bfc029b082300a6c118c029b014d00a7c13bc029f063700a7c11c4029f006900a7c129c029f045900a7c00440ee1014d81cd8053608ca014d823380536098a014d83268053612ca014d857f8053601a2014d81f6805360a06014d82848053604ea014d84118053608c6014d822f80536053e014d85ff805360e16014d838d805360e66014d8431805360dca014d80a580536010e014d83d4805360746014d8549805360ee2014d861c8053608b2014d825180536094e014d80348053608e2014d822a805360c6e014d83f2805360616014d84b5805360266014d835e8053610f6047a80a5c0a740297010b00a5c1b6c029705af032f4052601a20149823a80526053a014985ff8052608ba014983048052608b201498034805260ef6014983b88052608e2014981cd805260746014981c1805260c6e014980438052603a60149804880526021601498098805260df20149821e8052619460149832e8052610c602948059c04740167000d0059c063401670aff0059c063c016700010059c3144016708230059c118c016708850059c02c4016704610059c1194016704670059c13140167049f0059c143c01670a510059c01a4016704a70059c0acc01670011016d402c6053a00b185ff802c608ba00b18304802c608b200b18034802c60ef600b183b8802c608e200b181cd802c6074600b181c1802c60c6e00b18043802c6093e00b18048802c6011e00b18098802c6098a00b18477802c60e8a00b1832e802c6016200b3805981e72023b00c7008ec0034023b018f008ec11d4023b018d008ec05ec023b0aff008ec0004023b0c51008ec208c023b0bff008ec0874023b011d00a4c04d40293005b00a4c11640293077b00a4c1dc40293039b00a4c0e8c0293008700a4c042c0293004900a4c04ec029307a100a4c244c0293044700a4c11140293066700a4c1a1c029300d10572404ee17fe013b8411804ee00b6013b822c804ee0ef6013b81cd804ee0ee2013b81d1804ee010e013b8085804ee026a013b823a804ee04ea013b814e804ee12ea013b809d8052601a2014980168052606160149837c805260d0e01498412805260c6e0149821a80526044e014983f18052601da0149829680526047e046e802dc118c00b7045d002dc129c00b7005b0250404ee026a013b8232804ee08ce013b8262804ee0cce013b8650804ee1082013b824f804ee0e66013b8398804ee12f2013b8265804ee0276014981cd8052605660149802d80af202770135009dc119402770467009dc210402770979009dc199c02770725009dc1c2c027704c5009dc127c02770475009dc0a7c02770bff009dc021c02770013009dc04c402770567009dc092c0277028d009dc04ec0293031300a4c0c84028b03f700a2c0fac028b01b900a2c148c028b071f00a2c205c028b097b00a2c1b0409c5013b82b3804ee051a013b8232804ee08ce013b8262804ee093e013b8287804ee1082013b84bc804ee0cce013b8392804ee0e16013b814f804ee00b6013b8462804ee19520b7c809ac1184026b060d009ac016c0c11011d806380476001a011d80c68047615fe011d80c7804760002011d813a8047618a2011d85ff804760192011d822380476088a011d839780476023a013583d8804d60d060135851b804d60f420135854b804d6149601358230804d60c5a0135822e804d608b2013583bd804d60ee2013581cd804d6074601358572804d602160086808ec0a7c023b0c51008ec0004023b0275008ec0034023b018f008ec031c023b00c9008ec1094023b0421008ec0a74023b01ed008ec1cbc023b0445008ec111c023b0289008ec0fb4023b0509008ec0634023b0aff008ec208c023b0463008ec117c023b045b008ec03fc023b0461008ec1cec023b0913008ec13bc023b0679008ec199c023b04cb008ec04d4023b077b008ec1abc023b011d009dc12940277013b00a2c09c4028b039d00a2c2ba4028b04e500a2c14ec12cd013b81d1804ee17fe013b8043804ee114e013b8085804ee0e1202c0808ec208c023b0463008ec117c023b029f008ec30e4023b0ae3008e404d615fe01358068804d6088a01358223804d60e7601358277804d605120135833c804d6099601358489804d60d0e01358411804d608c60135822f804d6053a013585ff804d607360135808e804d6152601358043804d602160135836d804d60b5e0135857280b92023b0913008ec1114023b0447008ec1cec023b029d008ec0a7c023b01ed008ec07bc023b03ed008ec11d4023b0aff008ec208c023b0463008ec117c023b0401008ec30e4023b0081008ec31dc023b04a3008ec0fe4023b094f008ec04cc166900ff814f803fe053a00ff85ff803fe08ba00ff8304803fe08b200ff8094803fe0ef600ff83b8803fe073600ff81d1803fe070600ff8220803fe012200ff8047803fe021600ff8098803fe11de00ff8303803fe019a00ff8068803fe087a00ff837c803fe194600ff8572803fe0d0e04888066c1314019b0bff0066c2104019b03470066c127c019b09790066c229c019b04fd0066c184c019b0c3903084032607da00c982818032608ea00c9810e80326053e00c984ba80326019200cd84b48033612b600cd843c80336047600cd85c1803360fca00cd82028033612d600cd855980336038e00cd820b80336082a00cd82f9814fa019304750064c087401930c6f0064c0fb4019305090064c0a7c0193022d0064c1504019302350064c08f40193054f0064c0fe4019306bd0064c207c0193096b0064c10a40c65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb38006802ce031a00b3857f802ce031e00b38000802ce18a200b385ff802ce0166015783418055e02a2015780a98055e08c2015784668055e08da0157835a8055e00d20157815a8055e05ba015781cd8055e0092015781d18055e0216008680a9c2ffc02a7045d00a9c182402a7045900a9c01a402a7077b00a9c1dc402a706b500a9c11c402a7039b00a9c0e8c02a7064d00a9c246402a7008700a9c1cd402a7073f00a9c042c02a708f300a9c16bc02a7089d032e4054606760151803480d7a016700c70059c0fb4016705030059c0474016705090059c00340167018f0059c11d40167018d0059c2bfc016700010059c09d401670c510059c208c016704630059c117c0167045b0059c2ffc0167) (ReplayFast.packedGroup 2 0x34c1cbc00d304450034c111c00d302890034c208c00d304630034c2ffc00d300ff0034c118400d307a10034c244c00d304ef0034c199c00d308630034c18dc00d300d10034c11c400d3006900abc129c02af045900abc1dec02af077100abc0e6c02af0ae700abc0e8c02af010b0043402ce023a))))
def a13 : List (Nat × Nat) := [(45,0xcbc5f905d02b808203f), (52,0x1c507f03941c00c005d82dc15c09c04c0244100071027810407e030), (88,0x31a07141fc0e006002b813809804001c40dc060027810407e030), (89,0x7141e00e405d82b81420980488200082030), (100,0x7141fe0f007203801800be05d82dc15c09f), (102,0x6af2fc05c01c00cc06403141800bb05b824410007103701900c004f0240104070030), (127,0x1abcc681c507003301900c005d82dc15c09c04c0244100071032013c082030), (142,0x38a0ff07802b81420980488200082030), (154,0x65c05d02b808203f), (157,0x7141fe0e407003781800ba05b82b81380980488238100071027810407e030), (162,0xe8072035018a0b705682a4122084), (164,0xc681c507f030015c09c04c02000e2061027810407e030), (165,0x6b032e871428208003881b80c205e02780c0040019), (166,0x197438a0fe07203801800bb05b82b813e09c04882000e206102080fc060019), (167,0x358197438a14107f02000e206e030813c060020), (168,0x7f03c01c00ae038018008203f), (169,0x18d038a0fe078030015c09c04c02000e0061027810407e030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x585ff800160742000580438001602620005804b80016114e00058285800160fc20005809080016024a000581c3800160e060005825980016000a05cc8021c1424008703a10021c11d4008705030021c208c008704630021c117c00870a530021c2104008703530021c0d64008707430021c187c00870b250021c099c0a15001f826582a82001b00010006c09d4001b0c510006c208c001b04630006c2ffc001b000d000fc063c003f0aff000fc05ec003f018d000fc11d4003f0061000fc01a4003f026d000fc01b4003f0073000fc010c003f08e3000fc129c003f0609000fc1164003f0461000fc1dec003f0771000fc027c003f0849000fc1284003f005f000fc030c003f093d000fc27ec003f001f0074c2abc01d304710074c1ffc01d306370074c13bc014100c383048030e08c200c382328030e08ce00c381c18030e053a00c383d88030e009200c3819d8030e100a00c3819b8030e020600c380808030e18fe00c3834a8030e195e0712800fc0e0c003f026d000fc208c003f0463000fc0a7c003f029d000fc2ffc003f093d000fc27ec003f0aaf000fc0fdc003f03eb000fc1ffc003f00a1000fc13bc003f0667000fc27c4003f0637000fc0344003f00b3000fc040c003f0101000fc27b4003f0561000fc1aec003f0713000fc0934003f0373000fc29b4003f0535000fc1c7c003f05d5000fc114c003f001f0061c083c01870acf0061c21f40187046f0061c28d4018709af0290402ce070600b3837c802ce0d0e00b383ec802ce0fae00b3806b818c20143029f0050c1e840143070b0050c138c1909009f80008027e18a2009f80068027e031a009f80c78027e08ea009f80308027e00d2009f80218027e0c12009f82308027e08ca009f82338027e098a009f83268027e1046009f82318027e094e009f822c8027e0ef6009f83b88027e0706009f84718027e00da009f857f8027e04ea009f85ff8027e0a06009f80508027e013e00b38341802ce02a200b3835a802ce009200b38402802ce066e00b38395802ce0e4a00b38374802ce020600b38439802ce01d600b381f6802ce0bd200b382ce802ce064600b3812d802ce08fe00b38200802ce034e01c8804fc140c013f0043004fc1824013f0461004fc1194013f0467004fc01b4013f026d004fc208c013f0463004fc0a7c013f029d004fc2ffc013f09fb004fc2ac4013f0089004fc1ff4013f06eb004fc1ba4013f00d1004fc0ce4013f0471004fc10c4013f009f0059c18dc016703350059c18b4016704ef0059c1114016706470059c0944190900a184118028608c600a180008028618a200a1800680286031a00a180c78028608ea00a180308028600d200a1802180286094e00a1822c802860ef600a183b880286070600a183048028608c200a184718028600e600a180368028604da00a1857f8028604ea00a185ff80286014200b38341802ce009200b3819d802ce060e00b3819b802ce0f4200b38395802ce020600b38080802ce01d600b38324802ce019200b382ce802ce04a200b3830d802ce102200b38642802ce049a08d68050c3144014300010050c00340143018d0050c063c014304750050c0184014300690050c2504014305030050c208c014304630050c010c014304a70050c11640143077b0050c1dc4014303830050c1824014304610050c238c014300730050c01b40143026d0050c05ec01430aff0050c09d40143029f0050c0a74014302550050c2ffc014300450050c24f4014309fb0050c2ac4014300890050c1ca40143061b0050c02cc014306750050c19dc014306670050c03440143011d0050c040c014301010050c0434014300c30050c03a4014303a90050c027c014300a100abc226402af059d00abc1c4c098100c385ff8030e0ef600c383b88030e070600c382d08030e01a200c384f88030e0cf200c3833b8030e09de00c3814e8030e0d0e00c383188030e01ce00c385518030e0f3a00c382ce8030e06ea00c384088030e09ae00c3823f8030e11ae00c3857d8030e0f5a00c381bd8030a023b0383008ec1be4023b0687008ec10d4023b0671008ec039c0c6100c783338031e01a200c783bd8031e0ee200c781c18031e17fe00c780478031e021600c782d08031e0df200c783188031e18b200c78343823620167029f0059c1ff4016704750059c0874016705030059c1e84016707250059c1cec01670c850059c326c01670a110059c1fc4016701f10059c082c016700b30063c153c018f0bd30063c1f8c018f023b0276402ce0fe200b383fe802ce07d600b3811a802ce12c200b382ea802ce128e08e68030c09d400c3029f0030c0a6c00c300610059c2124016701350059c1194016704670059c1314016709370059c288c01670b630059c0fe401670a9b0059c08740167097504484018616aa0061814d8018604ea0061814f801860a060061864880186098a00618233801860c3a00618397801860e860061830f8018608ca0061830c8018612da006185798018608c2006185bf8018612560061837a8018600c200b383de802ce0d7a00b384b5802ce030e00b383f2802ce127e00b384d0802ce103600b38236802ce090200b38301802ce077e00b380b0823b200d3000d0034c063c00d304750034c063400d30aff0034c000400d30c510034c208c00d3029d0034c2ffc00d3011d0034c01a4016701350059c016c016704650059c1164016704670059c1dec016707710059c0e6c016703a30059c021c016700910059c042c016700490059c02cc018f00d10063c0524018f08fb0063c00b4018f09ed0250402ce026a00b38232802ce08ce00b3814e802ce17fe00b38411802ce00b600b3822c802ce0ee200b381d1802ce0ef600b381cd802ce010e00b38098802ce11f200b38372802ce098a00b3824f802ce016200b38287802ce094200b3802f8294200d3011d0034c031c00d3000d0034c063400d30aff0034c063c00d300010034c314400d300b30034c01a402af068300abc054402af07a100abc118402a5) (ReplayFast.packedGroup 3 0x1310039c23e400e7026b0039c01cc013f0445004fc0d4c013f000501a3401ce08ea00738110801ce02f2007380398027e1376009f82278027e035a0a9e8039c117400e7029f0039c140c00e704750039c30f400e706130039c2ffc00e7039b0039c0e8400e700870039c025400e70c3b0039c184400e708670039c0a7400e700970039c142400e7026b0039c00f400e703890039c287400e701310039c23e400e700930039c05e400e704590039c05fc00e700430039c001400e7065d0039c0d1c00e702a30039c131400e70b3f0039c144400e7049f0039c272c00e7047f0039c32d400d1006d8201801b6030a006d80d58072200d3036f0034c30c400d304530034c15bc00d302590366400160712))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7381f6801ce00da007380398027e0876009f82238027e0be2009f80f58027e1572009f83f88027e12ee009f84df8027e0336009f80fb8027e131a009f80d6825a200e7045d0039c0a7c00e705030039c11d400e70c3d0039c184c00e70bff0039c0e6c00e703a10039c021c00e700950039c30ec00e706110039c219c00e70a1d0039c0a7400e7) (ReplayFast.packedGroup 1 0x1ce08ea0073822e801ce08b2007383bd801ce0a0600738006801ce00020073813a801ce18a20073814f801ce053a007383c1801ce0ee6007382a5801ce0a12))))
def a14 : List (Nat × Nat) := [(2,0x18008003901c40c804f026810407403801800b805a029), (6,0x7141e00ae0508260122041), (15,0x3ab1c0c2e00e404001c40c805002780c005a029), (33,0xe284b01e00e407003301800be05d82dc1620af04701cc0c004802080c005a024), (48,0x38a0f0070033c15c09f04e020408203f), (52,0x155025811e067832416e0af04402100bc03c01800b404802000f8038016004), (54,0x2f81760b2057827411603a), (57,0x18d038a0ff07803001760a104f02601220800388180082030), (80,0x6b032e871419e0cc05802a412208c), (89,0x1ac42c0080030814009e04501d808003a019), (99,0x6b12e805041c009c04c02000e204f0228104078037), (142,0x1ac42c0080030814009e04501b808003a019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f84688043e09de010f81858043e0e66010f80998043e0cb6010f849d8043e0aca010f82b38043e0cbe010f808c81f3a021b029f0086c0a74021b046f0086c11dc021b02430485403a6022a070e8067c0e6c019f0a1d0067c0344019f029d0067c2ffc019f010b0067c04c4019f06f90067c0c2c019f06370067c02ac019f07730067c124c019f04350067c1614019f05af0067c0a14019f00df0067c035c019f04770067c17fc019f046f0067c27fc019f0aa7032f402ae17fe00ab8085802ae061600ab831b802ae026200ab814e802ae18be00ab821a802ae0b0a00ab82d7802ae050a00ab8140802ae01be00ab806b802ae09be00ab823b802ae154e00ab82ff811ba00e7029f0039c140c00e702750039c11d400e70c3d0039c05e400e704650039c119c00e704c50039c287400e708230039c118c00e7045f0039c2ffc00e706670039c127c00e708410039c1e8400e7070b0039c1c9400e7050f0039c25e400e7096f0039c284400e7026f0039c2b8c00e700130039c0bd400e706130039c0c3c00e7006b0039c018c00e708b70039c0cbc00e704a90039c04c400e701430039c25dc00e707fb0039c021c00e707a90039c0e4c00e7032d0039c08d400e702430039c150400e70b7d0039c0a4c00e7011502ba401be0a06006f8006801be143a006f8000801be04ea006f8628801be053e006f8230801be08ba006f822c801be0ef6006f8054801be08ea006f8039801be187a006f814d801be00de00ab85aa802ae070200ab80b0802ae02ba00ab8309802ae098a00ab830e802ae0e5e00ab83a1802ae0c3e00ab8301802ae132a00ab8236802ae036a00ab8308802ae0b7e00ab80558033e031a00cf85998033e193600cf83b88033e134200cf85288033e070600cf82028033e085e00cf80208033e0c2a00cf832e8033e0ba600cf8067803a6022e00e98433803a6046e00e98096803a60a0e04828020c2ffc008302790020c001c008301210020c290c008307030020c0a140083004103ce402ae053e00ab823a802ae070200ab8262802ae0e8600ab8397802ae053600ab8281802ae04ea00ab83c1802ae0a9600ab81f6802ae0ff600ab85bc802ae080600ab8036802ae134200ab81fc802ae0f7600ab8568802ae031207c28054c1184015305030054c09d4015301b70054c06440153018f0054c0784015301e30054c2b54015307830054c1fcc015305090054c0fb401530a190054c31dc01530abf0054c215c01530aab0054c10ac015306ed04b4401ce08ba0073822c801ce0ef6007381cd801ce0a0600738006801ce143a00738000801ce04ea0073814f801ce053a007385ff801ce08ea0073861e801ce0c26007381d0801ce010e00738085801ce02620073809f801ce02aa0073847c801ce00e600a98068802a60df200a9800b802a6031a00a983b8802a6040e00a98054802ae11f600ab8431802ae0dca00ab85b6802ae01be00ab814a802ae0aca00ab82b3802ae050a00ab8076802ae0c6e00ab8147802ae023600ab8237802ae08e200ab823b802ae080a00ab8217802ae0ca200ab829f802ae0f5e00ab814b802ae078e058c8054c0a7401530a1d0054c0344015306f90054c0874021d0017814e8005e17fe001781cd8005e08ba0017814f8005e0a060017813a8005e08ea0017861e8005e0c26001781d08005e010e001780858005e143a001780688005e0df2001780988005e11f2001780a38005e012e0017804a8005e08b2001781358005e0f06001783b98005e0a12001781f68005e1876001780358005e01ea001783088005e0b5e0017821a8005e0b0a001783b08005e07120017801e8005e0cba001781428005e05020017806f8005e074e001784218005e002e00a9831b802a608e20019831b8006608ee00198055800660842001982128259a002f00a9000bc0344002f010b000bc03d4002f0585000bc037c002f0435000bc1be4002f0131000bc23e4002f0095000bc024c002f06f7000bc32bc002f06b7000bc0eec002f04ab000bc0064002f00170074c15f401d3057b0074c15bc01d301110074c0df40b8900c3814f8030e053a00c382888030e03d200c384078030e0fe200c3824e8030e030206cc8055c0344015706370055c007c015704770055c25e4015705ff0055c0f44015703d30055c166408dd007385ff801ce08ba0073822c801ce0ef6007381cd801ce053e00738281801ce001a00738000801ce04ea0073823a801ce187a00738309801ce074200738043801ce012e0073804a801ce011e00738048801ce143a00738135801ce18a20073814e801ce00e600ab8442802ae114e00ab804f802ae031a00ab83b8802ae070600ab8103802ae098a00ab859f802ae093e00ab8287802ae14a200ab8032802ae0c1600ab861d802ae0c2200ab81c4802ae007a00ab861f802ae09ae00ab833d802ae11ae00ab81bf815ea013f045d004fc0a7c013f0503004fc09d4013f0c3d004fc184c013f0459004fc1e0c013f0773004fc30ec013f006b004fc1844013f035b004fc219c013f043b01aa401ce001a0073850e801ce053a007385ff801ce08ba0073822c801ce0ef6007381cd801ce053e00738281801ce00020073813a801ce08ea0073861e801ce0c26007381d0801ce010e00738098801ce11f20073804b801ce012a00738047801ce012200738135801ce18a20073814c801ce0442007380398027e04be009f80c68027e0ee2009f81c18027e040e009f82628027e1082009f859f8027e093e009f84bc8027e0996009f84538027e0186009f83088027e0712009f84338027e013e00ab861f802ae0b2200ab801e802ae09ae00ab8055803a60e2600e981d480e9a018701790061c28740187029f0061c0a74018701b50061c17440187044d0061c030c01d301ab0074c065401d301ef03f84030e053a00c3847c8030e099600c3849c8030e130200c382f88030e0a220346804fc0e0c013f03a1004fc2ffc013f0389004fc1b24013f067d004fc30fc013f0501004fc1a2c09ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1982528006600c60019862f8006607420019825480066010e0019861d80066012a0019804b8006602160019809880066027e001980a3800660946001983e6800660ec20019821a800660b0a0019847c80066186600198142800660502001980878006600320115827780456115e0115832f80456021a0115832d82222021f00db05fa4033e143a00cf80688033e080600cf814f8033e0a0600cf813a8033e08ea00cf861e8033e08ca00cf82338033e098a00cf84118033e08c600cf822f8033e17fe00cf81cd8033e019e010f80438043e0f52010f81c98043e0742010f82528043e0c26010f83b98043e00c6010f862f8043e0952010f861d8043e0c0a010f80408043e01d2010f80868043e0c6e) (ReplayFast.packedGroup 2 0x19800680066143a0019862880066000200198037800660a96001980b98006600e6001980688006608060019814f800660a060019813a8006608ea0019861e8006608ca00198233800661046001982318006608be0019822d80066053a0019812a8006617fe0019811080066019e001983bd800660d660019822c8006611ea))))
def a15 : List (Nat × Nat) := [(11,0xc681c506002ec15e09e04882000e206102080fc060019), (12,0x1c507f83c01800bb050827813009104001c4082030), (32,0x8003f41e80f007202f0158071026810407803001680a403a014), (55,0xcb81c507802ec14209804881c4082030), (57,0x32e87141c00c005d82bc13c0980488230100071030010407e030), (79,0x6340e284a01fc0e006782ec15e09e04881c40c004c02080fc060019), (84,0xcb81c506082ec15e0a104c024408203f), (85,0x32e87142820ff078038017609d04001840a004f02080c003e019), (97,0x1b68d5e1c5067832416e0af04882280ac054), (103,0xcba1c507f83c01c00c005d82bc13c09d04882000e206102080fc060019), (116,0x7903a01c40c205e0280104052019), (134,0x1dac38a0ff078039019e0be05e02b00f8078), (135,0xbc04a010007903881900c205902601140700300148090030010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39b0037c021c00df00970037c023c00df00910037c006400df07b10037c287400df0c510037c127c00df04c50037c187400df070d0037c1cbc00df07430037c187c00df06030037c265400df07d50037c11b400df017d0037c05fc00df01b50037c038400df03050037c01bc024b006b035a40386031a00e1807081dc200df031b0037c0e2400df07b10037c127c00df08450037c2ffc00df03a10037c117400df04590037c1dec00df039b0037c021c00df00970037c024c00df02750037c152c00df03050037c1e0c00df00630037c130c00df09cb0037c0fb400df006d0037c11fc00df0c310037c01a400df056f0037c2bbc00df02590037c0fe40e09001980068006600020019862880066053e001980378006608ca0019823380066098a0019800c8049600f6012581c0811d20033006f000cc140c0033000d000cc287400330001000cc09d400330c51000cc208c00330463000cc117c0033045b000cc0a7c0033029d000cc2ffc003300190092c2b0c024b01b70092c0644024b018f0092c078c024b01e70092c01dc024b00710092c2b54024b02a10092c1fcc024b01250096c0344025b012d00aac11c402ab063700aac13bc02ab07a100aac2a0c02ab09e300aac267402ab015500abc1dec02af06b300abc116402af006300abc12a402af03ed00abc2afc02af085700abc255c02af097100abc10ac02af0779050d4055608ca015582338055608e20155831b8055609de0155838d8055610c60155806880556053a0155818580556020601558080805560266015585b8805560ace015580aa8055e099a015785858197a02ab047100aac18dc02ab04ef00aac1c6c02ab070b00aac0a7402ab04a500aac0be402ab02d900aac19bc02ab00c100aac328c02ab05ab063d404b6053a012d85ff804b6151a012d8405804b6151e012d8144804b6088e012d8222804b60f42012d84a2804b609de012d833c804b60266012d831b804b60996012d851f811da024b04650092c119c024b04c50092c199c024b049f0092c1e84024b050f0092c2674024b098305284006600de0019828180066001a0019850e8006600020019813a8006618a2001984118006608c60019822f8006608b60019814f8006617fe0019823a80066187a0019800c80496031a0125854980496024a012d8096805560286015583bd805560d5e0155822c80556094a0155807580556010e015581cb8055615c60155861d812a201d7077b0075c116401d70a1d0075c034401d704650075c119c01d702750075c208c01d704630075c117c01d7029f0075c0a7401d70bff0075c042c01d701310075c1be401d70b6d0075c23e401d700eb00aac1b9402ab014f00aac13bc02ab070900aac2fec02ab063700aac0a9c02ab04a300aac11c402ab01b500aac306c02ab006502544050e01a2014384118050e08c60143822f8050e1526014382328050e08ce0143814e8050e17fe014381cd8050e010e014380858050e0262014380aa8050e0df2014381858050e11f60143847c8050e10c60143831b8050e01ae014383728050e08e2014380a78050e0aca014382b38050e15ea0143833c8050e12aa0143862c8050e0b1a0143846c8050e078e0143828081292025b000d0096c2874025b0c510096c0004025b02750096c01bc025b029f0096c140c025b04750096c30f4025b08230096c118c025b045f0096c0064025b018d0096c2a4c025b01250096c0344025b045b0096c0a74025b0bff0096c0884025b021d0096c04b40287077b00a1c1abc0287045900a1c1294028708f500a1c021c0287010b00a1c04c4028706f900a1c124c0287058500a1c10d4028705b100a1c03b4028700e700a1c03c4028707a100a1c1c940287065f00a1c2654028700ad00a1c02bc028701b500a1c224c0945012d823a804b6043a012d8110804b601a2012d8411804b608c6012d822f804b61526012d8232804b608ce012d814e804b617fe012d81cd804b6010e012d8085804b60262012d809f804b60df2012d8185804b611f2012d831b804b6025a014380658050e0b0a0143821a8050e0b5e0143806f8050e01ae014381428050e08ee014382ff8050e08de014384ff8050e154e065e8096c0a74025b00d10096c2ffc025b010b0096c1be4025b039b0096c0874025b02210096c208c025b04630096c117c025b0a930096c1294025b06130096c1dc4025b002d0096c031c025b06870096c2094025b04a90096c089c025b03f90096c1f8c025b023b048240496053e012582818049608ea0125861e8049608ca0125823380496098a0125850e804961046012582318049608be012585ff804960cce0125824f804961082012583d0804960e4a012584bc80496132a012580da8049615c6012580438049600260125809880496116e030e800cc0a7c00330503000cc003400330001000cc09d400330475000cc30f40033006f000cc119400330467000cc287400330c51000cc208c00330463000cc117c0033045b000cc2ffc0033054b000cc05cc00330073000cc0064024b01190092c1dec024b06b30092c1294024b006b0092c018c024b03a10092c11c4024b02bb0092c18dc024b0c3b0092c13bc024b0ae30092c1ccc024b00870092c1b94029d0119850e8046601a20119814f804660a060119813a8046608ea0119861e8046608ca0119823380466098a011984118046608c60119822f8046617fe011981cd80466022a0119804380466074201198252804660ee6011980358046600c60119823880466064a0119831b8046611a20119861d8046609de011981858046606220119839980466026601198372804661112011982b3804660cbe011983f081f3a022b00d1008ac1194022b0467008ac208c022b0463008ac117c022b029d008ac2ffc022b010b008ac04c4022b0155008ac1be4022b030b008ac23e4022b0863008ac18dc022b06e5008ac11c4022b014f008ac1594022b0567008ac01ac022b0af5008ac19e4022b0773008ac1634022b04a5008ac0f1c0a01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5030070c003401c300010070c09d401c304750070c30f401c3045d0070c184c01c303a10070c116401c3077b0070c0e6c01c300870070c025c01c300950070c023c01c300910070c05e401c300190070c1ec401c3026b0070c0a7401c302210070c0384025b025f0096c0634025b07710096c0ba4025b04c50096c18e4025b063b0096c25e4025b04870096c193c025b076f0096c115c025b07f50096c012c025b06110096c1d44025b05d10096c0494025b01950096c06ac025b01ef03f84012e0ef6004b83b88012e0706004b81cd8012e0742004b85ff8012e0712004b861f8012e0cf6004b82e78012e11ae004b82bd8012e01ae004b8025804b606fe0ac08092c0884024b01790092c1d44024b05d10092c065c024b01ad04b440386001a00e1823a80386044200e180378038617fe00e1814f803860a0600e180008038604ea00e1861e8038608ba00e1830980386074200e1822c803860ef600e181cd80386010e00e1808580386012e00e180bc80386003200e1850e8038618a200e1814e803860a9600e183c1803860ee600e182848038607da00e1861d8038601ea00e18036803860c2200e183b0803860b5e00e183cc8038603f200e1858d803860fe200e180cd8038609b600e180d68038612d200e1811680386149e00e183d2803860302096a8037c2ffc00df029f0037c140c00df000d0037c000400df02750037c11d400df0c3d0037c117400df06130037c0e8400df04590037c1dec00df) (ReplayFast.packedGroup 0 0x70c01bc01c30bff0070c0a7c01c3))))
def a16 : List (Nat × Nat) := [(12,0x1c507802ec14209804881c4082030), (37,0x2e8155025812808e0460138098030810407e03001700b405201e), (55,0x31a07141e00c005d82841300910400180082030), (112,0x31a07141fe0f006002ec1420980488200082030), (117,0x65d0e285041fc0cf0578260122080038818408203f01800b403a018), (138,0xcba1c50a083f815809e04001c40c204f02080fc060019), (140,0x32e87141fc0f006002ec15e09e04882000e206102080fc060019), (146,0x7f839019e0be05d82bc152091), (161,0x197438a0fe070030015809c04c02000e20610278104060019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8084c0884021301790084c06cc0213090f0084c1f240213044b0084c0f6c021301a5054f4035e143a00d780688035e08ea00d7814e8035e17fe00d782308035e142a00d783068035e08ba00d780c68035e073e00d7802c8035e08b200d783058035e0ef600d783b88035e073600d781c18035e010e00d780e98035e012200d780478035e012a00d7804b8035e021600d780988035e05d200d7837c8035e016600d780888035e01ae0109822380426088a010983038042615ca0109824480426194605a8806bc287401af029d006bc23e401af0221006bc07f401af0611006bc116401af025f006bc034401af026b006bc09d401af00d70084c184c021303890084c012c021306910084404460c5a02948084c007c0213098b0084c0f0412f1010782f88041e0a220b96806bc088401af0179006bc06cc01af08e9006bc1f2401af044b006bc0f6c01af01a5054f401be08ea006f8110801be143a006f813a801be1046006f8231801be08be006f85ff801be0cce006f80378035e031a00d786508035e01ae010782328041e0f42010783928041e08ce010784748041e098a010784208041e093e010784bc8041e01b2010785718041e010e010780098041e02620107845b80c3a01b30179006cc25fc089900d786508035e00de00d7823a8035e044200d780bc8035e143a00d7813a8035e053e00d7814e8035e17fe00d782308035e0c1a00d7822e8035e00b200d7822c8035e0c1600d783bd8035e0ee200d780fe8035e073600d783088035e010e00d7804a8035e012e00d780988035e01b200d7847c8035e098a00d784208035e167e00d7824f8035e12f200d782658035e049600d7813d8035e015200d783098035e036600d786218035e156a00d782258035e083e0a9e8054c0e24015308b90054c1a440153011103e2401be0cce006f823a801be0442006f80bc801be04ea006f8411801be08c6006f822f801be1592006f850a801be03fa006f8232801be0f42006f8392801be15c6006f8233801be1352006f8262801be1082006f80d9801be093e006f84bc801be0026006f817a801be00ba0326800cc003400330a1d000cc09ac00330001000cc09d400330c51000cc0a7c00330503000cc006400df00a90037c11d400df006f006bc30f401af029b006bc2d5401af0381006bc131401af0467006bc1cbc01af0735006bc1d0c01af061f006bc119401af0995006bc118401af01b5006bc117401af0459006bc184c01af0611006bc1dec01af00db006bc2dfc01af035f006bc23cc01af0b61006bc056c01af073f006bc0d9401af0141006bc097c01af018d006bc035c020f01030083c0404020f01070084c0424009500d782628035e08ce00d782328035e08c200d7822e8035e08b200d783b88035e085e00d782028035e0e8600d783ea8035e0c3e00d783978035e06d200d7814d8035e08ea00d7814f8035e17fe00d780ab8035e04f200d785358035e02aa00d782068035e01ae015f83058057e0d7e049a80abc10bc02af040500abc131402af074300abc1f5402af029b00abc0a7c02af0bff00abc2dd402af065d00abc141402af090d00abc08e402af00e7024740556098a015582338055608ca015582308055608ba0155822c805560ee2015583a1805560e5e0155813c80556004201558521805560eb201558141814e20283042f00a0c09d40283054b00a0c1e0c0283060100a0c1424028303f900a0c25ac0283022b00a0c1c5402830b4f00a0c15640a3900db84bb82bca015306830054c0034015300010054c09d401530ac30054c06dc01530ad50054c02a401b707f3006dc1e8401b708cd006dc267401b7046d006dc260c0d69006f800c801be0d06006f83d8801be0a06006f8006801be143a006f8000801be04ea006f8628801be1046006f8231801be08be006f822d801be053e006f85ff801be08ea006f861e801be00de00db82308036e08ca00db83d08036e0e1600db838d8036e0e4a00db84668036e08ce00db82458036e132a00db82368036e098a00db80da8036e093e00db85718036e106200db83168036e028200db806d805560d6a015580328055600d6015580aa8055e031a015785498055e010e015780858055e00920157821a8055e115e015783578055e0572015780738055e059e015781f68055e0fca049080aac208c02ab046300aac117c02ab045b00aac2ffc02ab06b300aac0bdc02ab004900aac0e8402ab010b0043405060d0601418418805060f42014184668050608da014183d88050617fe0141813980506080a01418043805060d5601418085822ba01b707b1006dc1a0c01b7071b006dc119401b70467006dc131401b7049f006dc18b401b70831006dc208c01b70463006dc117c01b70ae3006dc246401b707a1006dc11d401b7029d006dc2ffc01b700e1006dc0ac401b702ad006dc0e8401b70087006dc025c01b7010b006dc161401b708af006dc1d8401b7010d006dc036c0cbd00e183d88038608ca00e1823380386098a00e1824f80386123200e18341803860f4200e184668038608da00e183858038608ea00e185ff80386009200e1808580386028200e1804380386072600e181d2803860d5600e1808680386046a00e1843f80386052609aa8037c0a7c00df05030037c003400df00010037c09d400df04750037c30f400df00190037c09ac00df0bff0037c117400df04590037c184c00df077b0037c0e8400df039b0037c021c00df00910037c023c00df00950037c025c00df010b0037c01bc01c300e100aac04b402ab025f00aac063402ab077100aac21cc02ab015500abc184402af085b00abc012c02af0b5900abc10ec0efd0155814f80556036a0155861d805560c16015580328055606ba01558223805560be209b88096c0a7c025b05030096c09d4025b0c3d0096c1174025b06130096c0e84025b04590096c2874025b029d0096c2ffc025b07830096c1dcc025b0c3b0096c01ac025b00f50096c0c7c025b04710096c1d84025b05af0096c24640cb9) (ReplayFast.packedGroup 3 0x15f86208057e0db6015f80858057e0b5e031880aac11d402ab022100aac208c02ab0ac900aac07f402ab0a1d00aac09d402ab0bff00aac042402ab08d500aac021c02ab009500aac025c02ab010b00aac04c402a9015782318055e08be0157822d8055e0ef6015783598055e08b20157802e8055e0942045c80aac0a7402ab08f900aac208c02ab08d500aac034402ab046300aac117c02ab0bff00aac0c2c02ab014100aac117402ab04a100aac017402ab077300aac129402ab04a300aac219c02ab001f00aac19e402ab065f00aac048402ab05a903b04050601a20141818580506053a0141847c8050608b201418308805060ee60141862f805060c2601418433805060ec20141832f805060cf2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15586288055600de0155806b8055608ea0155811080556143a015584118055608c60155822f80556053e0155814e8055617fe015582a5805561592015580fe8055615c6015580ab8055602aa015f81448057e088e015f82228057e0846015f82138057e0f42015f84898057e0bba015f82778057e0cf2015f83438057e11aa015f82658057e010e) (ReplayFast.packedGroup 0 0x556000201558006805560032))))
def a17 : List (Nat × Nat) := [(12,0xe283c01760a104c0244082030), (55,0x7141fe0e006002e815e0a104c0244100071030010407e030), (84,0xd5e55409604a01c0071032018007603001680a403a019), (107,0x197038a0ff06002e815e0a104c0244100071030810407e030), (108,0x77039019e0be05782a4122084), (109,0x4001fe0e406a033c17c0bb), (112,0x65d0e283fc1e00e006002f81780bb05602000e004f02080e0060019), (131,0x5550e28214098048), (132,0x1c507f839019e0be05b82bc15a091), (136,0x1c08d5e16004001840a8050027808003a019), (150,0xc681c50b004b01fc0f006782ec15e09e04882000e006102080fc060019), (160,0x32e97e038a1700b004b02500e407002b015009e04001c40c204f01e00c0040019), (170,0xe283fc1e00c0050827813009104001c4082030), (171,0x197817409e04c010407e018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed8068803b608ea00ed814e803b617fe00ed8230803b60c1a00ed822e803b6073e00ed802c803b600be00ed822c803b60c1600ed8238803b60ef600ed83b8803b60c6e00ed81cd803b6010e00ed804a803b6012e00ed8085803b6038a00ed837c8044201bb0475006ec25bc01bb0a1d006ec09d401bb0823006ec118c01bb045f006ec0a7c01bb0bff006ec199c01bb0ca1006ec02bc01bb0465006ec1c2c01bb0725006ec119c01bb0a11006ec036401bb04c5006ec210401bb0c43006ec2b8c01bb049f006ec25e401bb0087006ec004c01bb0131006ec22dc061d00af8650802be08ea00af85ff802be08c200af8306802be08ba00af802c802be00be00af8305802be14a200af8176802be059600af8287802be073600af824f802be010e00af8262802be012a00af804b8071200d7003b0035c006400d7000d0035c000400d70c510035c208c00d70a150035c055c00d704650035c119c00d704c50035c193400d7006f0035c035c00d700af0035c1ad400d7005f0035c01ac05fd00d7850a8035e088e00d782228035e0f4200d7850b8035e09de00d78238818da015f039b0057c2854015f08230057c2b24015f04750057c05e4015f02750057c2ffc015f096f0057c02bc01af0087006bc235401af01b3006bc243c01af044b006bc137401af03db006bc0694153d00af850e802be01a200af8232802be08ce00af813a802be053e00af814e802be17fe00af8085802be026200af808a802be11f600af85b6802be0df200af8185802be11f200af80d9802be188600af807e802be0c6e00af8372802be132e00af8107802be08e200af85738053a00df0a150037c119400df04670037c131400df049f0037c23fc00df0a510287400ee08ea003b800c800ee001a003b850e800ee0002003b813a800ee18a2003b8411800ee08c6003b822f800ee053e003b814e800ee17fe003b8037800ee0f62003b8341800ee015e003b80c6800ee0362003b801d8035e083e00d782238035e088a00d783978035e03de00d782108035e084a00d783d08035e152e00d7851b8035e01ce00d782308035e0c5a00d785258035e15c600d7822e8035e010e00d7822c8035e021600d783bd8035e15ca0770801dc01bc00770019001dc02bc0077018d001dc06c400770683001dc1ec40077000d001dc287400770001001dc09d400770c51001dc208c00770463001dc117c0077045b001dc2ffc00770163001dc2b8c00770087001dc042c0077003b006bc119401af071b006bc012401af0467006bc1abc01af02c7006bc0afc01af0831006bc18b401af0059006bc2c7401af08af006bc161401af02b9006bc0b3401af02cf006bc0a040c51003b85ff800ee00de003b800c800ee015e003b80c6800ee0362003b8411800ee08c6003b822f800ee18a2003b8000800ee04ea003b8006800ee02c6003b8571800ee010e003b804b800ee012a003b8047800ee0122003b823a800ee02be003b812f800ee04d6003b814f800ee053a003b8230800ee0c1a003b822e800ee00b2003b822c800ee0c22003b8309800ee0c16003b83bd800ee0ee2003b81c1800ee183a003b806b800ee007600dd80258037610e600dd85ac803760876077e806bc05f401af03df00ec402be00de00af8341802be08ea00af800c802be001a00af850e802be000200af813a802be18a200af8411802be17fe00af8564802be142a00af80ab802be0f4200af81cd802be009200af8084802be021600af846a8021a00df04750037c006400df000d0037c287400df00010037c09d400df0c510037c208c00df04630037c117c00df029f0037c0a7400df0bff0037c01bc015f00d10057c035c015f01550057c0634015f00af006ec107c01bb0289006ec111c01bb0445006ec07bc01bb0421006ec109401bb07a1006ec244c01bb0b37006ec13bc01bb0679006ec1a1c01bb04cb006ec039c01bb0ae3006ec021c01bb0c41006ec042c01bb06db006ec161401bb02a9006ec0374063100e7810e8039e044200e780bc8039e036a00e783fb8039e03fa00e782e88039e089a00e7828a8039e032a00e7827f8039e0b2a00e7841d8039e083600e7820e8039e11ba00e782968039e0a8200e7811f8153a015f04750057c0874015f025f0057c2874015f00d10057c0884015f026b0057c09d4015f08230057c118c015f045f0057c116c015f029d0057c2ffc015f015f0057c2354015f01630057c2b8c015f00870057c025c015f010b0057c04c4015f06f90057c05c4015f077b0057c1abc015f00ef0057c1164015f04a50057c128c015f07610057c1614015f04350057c03b4015f00e70057c03c4015f065f0057c02bc02f701170449405c6053a01718098805c611f201718085805c6012e0171804a805c6104601718231805c608be01718571805c611aa01718068805c617fe01718185805c602e2017b822e805ee0942017b80bd805fe0ee2017f8252805fe0946017f8433805fe003e017f833c805fe0cbe017f8090805fe0b52076080bdc042c02f700d100bdc0a7402f700b30016405c6012e0171804a805c6011e01718048805c6104601718231805c608be01718571805c617fe0171822c805c60c2201718309805c60ee201718025805c613e2002c80b3c208c02cf046300b3c059c02e3077b00b8c116402e3045d00b8c12a402e3005902504059e0216016780688059e1046016782318059e053a016785ff8059e02ce01718250805c600b201718254805c608b2017183b8805c60166002c80b3c0a7402cf0bff00b3c117402cf060b00b3c116402cf00c700b3c00b40ee10163823a8058e043a016381108058e02f2016380fe8058e0ba2016382268058e01b2016380cb8058e07b6016385678058e12d2016382168058e1356016383f18058e0b7a016382088058e083a016382dd8136202bf021d00afc088402bf017900afc06cc02bf0b8b00afc23a402bf010900afc1f2402bf044b00afc0f6402bf0acf00afc005402bf01a500afc1f7402bf09ab00afc08fc1595) (ReplayFast.packedGroup 3 0xeb8068803ae01da00eb83d0803ae122600eb8277803ae0d0e00eb831b803ae08e200eb802f803ae09e600eb81cd803ae15ce00eb80858021a015f00dd0057c199c015f07a100574037608ea00dd80bc80376143a00dd813a80376104600dd82318037608be00dd822d8037617fe00dd84b78037601ba00eb8076803ae01fa00eb83bd803ae0d5e00eb822c803ae11ea00eb81d1803ae08ba00eb8043803ae02ce00eb854c803ae01d6011584d480456036604a4807ec11d401fb096f007ec05e401fb0a1d007ec09d401fb029f007ec2ffc01fb039b007ec050c01fb01b3007ec310c01fb044b007ec137401fb020f007ec083401fb01a3007ec069401fb0b37007ec2a7c01fb01670043403b6143a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xeb8238803ae05a200eb8152803ae061a00eb83b7803ae123200eb81cd803ae08ae00eb8397803ae0c3e00eb8043803ae0fea00eb84b7803ae121e00eb806c803ae012200eb8047803ae012a00eb804b803ae036600eb818f803ae00960612806ec0d0c01bb005f01af402be143a00af85ff802be01ba00af8223802be088a00af859b802be015e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xeb80c6803ae015e00eb806e803ae036200eb812f803ae08ea00eb8135803ae04ea00eb85ff803ae08c200eb8306803ae08ba00eb802c803ae00be00eb822c803ae0682) (ReplayFast.packedGroup 0 0xeb8628803ae000200eb800c803ae007600eb8006803ae00d6))))))
def a18 : List (Nat × Nat) := [(29,0x38a0ff07803001420980488200082030), (53,0x38a0f0060028413c0980488200082030), (55,0x3f81c00ba04f018008203f), (87,0x7141fc0e006002e815e09f04e0260122080038810407e030), (107,0x7141fc0e505d027808203f), (110,0x7f03c01c00ba038018008203f), (115,0x3fc1e80f007503a01c00cf06002f81740af054827c122084), (117,0xcb81c507803001420980488200082030), (175,0x38a0ff072033c17c0ba05782b413e091), (177,0x38a0ff07203801800be05d02bc15209f04e0260122020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf802f802be0942060a8043c01e4010f04750043c09b4010f02750043c25bc010f044b0043c1374010f00590043c0114010f06830043c01ec010f05f10043c1444010f07250043c28e4010f005f0306401ee04da007b84b7801ee0896007b84bf801ee137a07628022c011c008b0045003b401661046005982318016608ba005982508016615320059802c801ee134e04a8803bc184400ef0613003bc065c00ef01a504b4401d608c200758306801d600b2060a8038c01e400e304750038c05e400e3026d0038c09ac00e302750038c208c00e304630038c0a7c00e3029d0038c140c00e30c3d0038c018c00e304470038c111400e301ef0038c108c00e307c10038c30ec00e3006b0038c1cec00e30c130038c195c00e300650038c01141471006b8277801ae0d06006b831b801ae008a006b8238801ae0c26006b8032812a200c7026d0031c208c00c704630031c117c00c7096f0031c267400c7044b0031c137400c705f10031c144400c701ad0031c2e1400c7019704b4400fe001a003f8000800fe0032003f803c800fe08ea003f80bc800fe04da003f813a800fe18a2003f814f800fe053a003f84a0800fe0f92003f8225800fe007e006384718018e00520063802e8018e0d0600638031801ae083e006b80f7801ae0842006b8212801ae0f42006b8073801ae08c2006b8306801ae0f82006b802c801ae0346006b854f8182a00c700010031c09d400c7000d0031c006400c700790031c11d400c7003f0031c238c00c700290031c063400c701790031c09b400c709410031c112c00c707c90031c314400c708230031c118c00c7045f0031c2ffc00c701630031c057c00c707630031c2e1400c7045d0031c144400c704a10031c269c00c7005902544017604ea005d803c8017608ea005d80bc8017604da005d84a0801760896005d83e4801761046005d82318017608be005d802380176008a005d809c8017608ba005d82508017600b2005d82548017603fa005d81a5801760d02005d820f8017603460a9e8014c05e40053026d0014c25040053044b0014c1f24005308230014c118c0053045f0014c0a7c005305030014c204c005301ab0014c00a400bb07c1002ec2e1400bb051104ce400fe0002003f800c800fe00f2003f823a800fe04da003f8006800fe18a2003f8411800fe0a96003f80b9800fe007e005d856480176142a005d802e8018e0d06006383d08018e0e4a02ea802ec250400bb01fd002ec09b400bb0823002ec118c00bb045f002ec0a7c00bb0681002ec0d2c00bb0407048f400fe04ea003f803c800fe08ea003f80bc800fe04da003f84a0800fe0896003f83e4800fe1046003f8231800fe08be003f814f800fe0a06003f8409800fe0356003f80d6800fe153e003f8014800fe0ec6003f84fa800fe0952003f803181dca0053029f0014c0a74005301250014c0654005301ef03f840066001a0019850e8006600020019813a8006618a20019841180066003200298014800fe1586003f80db800fe0322003f80c7800fe03c2003f80f3800fe15aa003f8564800fe142a003f83f9800fe08ca003f8233800fe098a003f8326800fe007e005d8341801760d6a005d83d0800c2007f0a15001fc1194007f0467001fc208c007f0ac9001fc2c1c007f0157001fc0a74007f029f001fc0a84007f007b001fc2b54007f0071001fc01dc007f0ac3001fc09d4007f0463001fc117c007f045b001fc2ffc007f003b001fc00c4007f0471001fc01bc007f0637001fc0344007f04ef001fc0c2c007f0103001fc0404007f0133001fc2dc4007f003f002ec017400d702d70035c1f1c00d702f30035c216c00d70ca3032f400fe08e2003f831b800fe09de003f838d800fe0e16003f814e800fe17fe003f8171800fe0602003f818b800fe0706003f842d800fe1946003f863c831ea0077029f001dc0a7400770bff001dc0a2400770447001dc1114007701ed001dc108c007707a1001dc29ec007704ef001dc19e400770667001dc14dc00770637001dc2a7400770ac70237400c6130609a88014c00640053000d0014c0004005302750014c31440053029f0014c2ffc005304750014c00ec0053029b0014c2d54005300750014c021c00530a230014c2dfc005303690014c13140053046b0014c119c0053072f0014c1d0c0053061f0014c01ac005304650014c25bc005307d50014c2844005300d90014c0634005304610014c183400530c430014c1174005300590014c1164005306110014c184c0053060b0014c1dec005307710014c0e2400530c450014c00fc005300dd0014c2d840053015b0014c19ec005303650014c02bc005300290018c00c401d707cb0075c21cc01d7057d0075c123c01d7035d0075c0a3401d7082b03bc400fe08ce003f8232800fe08c2003f822e800fe08b2003f83b8800fe0ef6003f83a1800fe0faa003f85aa800fe0536003f80b0800fe02b2003f83ba800fe06c6003f833d800fe015e003f8018800fe007e01c48057c1dc4015f077b0057c2ffc015f05cf0057c235c015f02810057c0ecc015f0b4d024d4021e05360087823a8021e001a008780008021e04ea008786288021e044200878043802be0d0600af8035802be01ee00af810e802be098a00af830e802be0e5e00af83a1802be121200af809182892010f000d0043c11d4010f02210043c0a6c010f0c510043c0584010f06670043c01ac010f0b330043c03dc010f021d0043c1314010f072f0043c1d0c0245006b823a801ae001a006b8000801ae18a2006b82a5801ae040a0a14801dc11d400770019001dc003400770a1d001dc000400770275001dc314400770823001dc118c0077045f001dc0a7400770bff001dc00ec00d7006b0043c0634010f00af0043c1ec4010f06830043c06c4010f00dd0043c03ac010f04650043c1e84010f071b0043c1c94010f08cd0043c20c4010f04670043c25bc010f08f30043c0364010f046d0043c2b8c010f06b50043c021c01db005f0076c042c01db02bf0076c296405c1) (ReplayFast.packedGroup 3 0x1985d68006602da001980dc80066105a001986358006612fa00198108800661312001982a880066042e0b448006c1174001b04590006c1dec001b060b0006c1824001b0bff0006c023c001b00930006c318c001b0ba70006c10fc001b001b060340006053e0001814e800060002000d813a80036001a0019800c800fe04da003f803c800fe08ea003f80bc800fe007e004780388011e010e004782238011e088a004780f78011e00ca0047860d8011e015e0047822e8011e0c22004780238017e0d06005f851c8017e0f42005f802f81832015f08230057c1184015f04a10057c1e84015f005f0057c13bc015f0471031b4019610460065803a801960f4200658277801960c6e006582388019600ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76f000dc2f840037016f000dc115c0037029b000dc1224003707f5000dc1fb4003700b9007c4006608e6001982818006600020019814f80066053a001985ff8006608ba001983058006608b2001981cb80066124a001983b980066001a00198221800660116001983d4800660536001980ae8006604e6001981d080066074600198309800660ee2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39b000dc0e84003704d3000dc026c00370093000dc084400370773000dc11cc00370789000dc00040037029f000dc0a7400370925000dc179c00370c15000dc30340037) (ReplayFast.packedGroup 0 0x370bff000dc1dec0037))))))
def a19 : List (Nat × Nat) := [(0,0x38a0f00508260122041), (6,0x18d02820cf06002d815c098027811408203e01d00c003e016), (12,0x18d038a0f006783001760b60570278130091038810407c030), (13,0xd606872e807141e00e4070835019e0c005b02b81580a904f026012208d04201c40a004101f00dc06002d), (20,0x7141fe0f0067833017c0bb0578244082031), (24,0x7f839017c0b705802bc11c084), (29,0xcba1c508003c01ca0e0067030417809c0388104070030), (34,0x2fc039015e0ab05381c4082031), (44,0xbf21c507f03901740af055829c08203f), (46,0x38a0ff05d02bc13e091038810407e031), (49,0x7141e00e406782f81760af0560238082031), (50,0x7141fc0e505d02d808203f), (53,0x6b131b03f81e00b6056010407e031), (58,0x65c05d02d808203f), (59,0x17e01c80af055829c058028), (61,0x5f8072033c17c0af0470210082031), (67,0x38a0fe07803901740af047010407e031), (87,0x18d438a0fe07282e808203f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9770092c11cc024b08230092c118c024b01010092c129c024b0c210092c12a4024b045f0092c2b8c024b04650092c119c024b04c50092c1934024b045b0092c0a74024b0bff0092c03f4024b04a30092c19a4024b01150092c110c024b029b0092c2eec024b0b650092c2f6c024b082f05b340456012a0115804c8045601360115832a8045610d601158576804560c82011583b58045608ae07f48080c0734020300470080c151c020301750080c208c020304630080c117c02030ae30080c0744020301d70080c0064020304610080c11cc020300010080c0a7402030bff0080c1164020306110080c1dec020307730080c0404022b04ef008ac19e4022b0c19008ac27c4022b0c05008ac110c022b0771008ac0264022b0131008ac319c022b08f9008ac13f4022b04cb008ac24ec022b0103008ac094c022b07f9008ac0924022b079504654040e0cf2010382778040e08e60103814e8040e17fe010382218040e02620103847c8040e09960103827e8040e0422010382008040e053e010384168040e0126010380478040e08c2010384118040e08c6010382ad8040e0a5e010385f08040e007e010381268040e1766010381228040e0c36010385dc8040e0fe2010384078040e04c6010381f18040e07ce0bb48080c075c020304590080c1dcc0203077b0080c0734020300470080c151c020301750080c0744020300190080c1184020304650080c119c020304c50080c11cc020301cb0080c25d4020300010080c0a7c020307250080c1c2c020307f90080c2844020309770080c14bc020300fd0080c31ac020307710080c00440203029b0080c24dc02030b630080c26b4125900fd814f803f60e1600fd8392803f6142200fd83fc803f612ea00fd8000803f6181e00fd85f0803f6176600fd8123803f6101e0be88023c0744008f01d70023c0734008f00190023c1184008f04730023c140c008f08230023c118c008f029d0023c0954008f02650023c06e4008f0047007ec094c01fb07f9007ec092401fb0725007ec275401fb04ef007ec19d401fb0679007ec1d9c01fb04cb007ec01c401fb04a7007ec12a401fb00ed007ec1dec01fb0773007ec2cbc01fb0c0b007ec314c184500ed81cb803b608be00ed85ff803b6094a00ed85e8803b6074200ed804c8134a00e307250038c13bc00e306370038c19e400e304730038c275400e304cb0038c19dc00e30acf0038c092400e300010038c2ffc00e304590038c184c00e3077b0038c1dbc00e309f10038c0e8400e3005f0038c0e6c00e30c0b0038c13a400e304d30038c2fb400e300990038c04c400e308a70038c18fc00e3093904654011e02d2004780dc8011e03a2004780eb8011e039a0047800c8011e08c2004782398011e0a06004780008011e1046004782318011e17fe0047800d8011e094e004782548011e1842004780388011e01d6004783338011e008e00ed80b0803b601a200ed83cf803b60d0e00ed8221803b6192a00ed804c801e201d704ef0075c18dc01d703970075c208c01d704630075c117c01d70bff0075c086c01d702110075c2f3c01d702510075c022c01d704a50075c0e8401d70be30075c134c01d704770075c025c01d701470073c2f9401cf0a270073c056408dd008b81088022e09de008b831b8022e08e6008b814f8022e053a008b85ff8022e0ef6008b83b98022e1816008b83b88022e18a6008b82218022e0536008b827d82fb200e303970038c11cc00e308230038c118c00e304a70038c308400e301b90038c119400e304670038c131400e305030038c000400e3029f0038c2ffc00e307250038c1c2c00e30a110038c2f3c00e300350038c011c00e303a10038c134c00e3008f0038c024c00e300990038c04c400e300790038c01c401170c5d0045c05bc011705eb0244401e6104600798231801e608be0079822d801e60992007983b6801e60742007981cb801e608e6007985ff801e60d660079824b801e60016007983c4801e60fea0c248038c1c6c00e3072b0038c1c2c00e303970038c119400e304670038c208c00e304630038c117c00e3045b0038c2ffc00e3000f0038c1f1c00e30c370038c058400e309db063e4003e0016000f800781e8a00bf0c5b03b94011e08e6004784118011e08c60047822f8011e0f4e004782528011e02c2004783bd8011e06e20772801ac0a7c006b070b001ac1c94006b0a11001ac11cc006b0731001ac0e5c006b0823001ac118c006b04a7001ac3084006b0465001ac0004006b045f001ac0954006b0bff001ac00d4008f04a50023c0e84008f04d30023c011c00bf016f002fc2f8400bf0489002fc0a6c0fd9004781d08011e08e6004784118011e08c60047822f8011e08b60047814e8011e1852004783578011e18a606b0801ac0a7c006b070b001ac1c94006b0a11001ac0e5c006b0473001ac0004006b029d001ac2ffc006b077b001ac1dcc006b0925001ac00d4008f025d0023c2f84008f0c530023c0a6c088500358411800d608c60035822f800d617fe003583b8800d6152600358606800d6181204d2800dc006400370461000dc11cc00370001000dc208c00370463000dc0a7c0037029d000dc2ffc00370459000dc184c0037077b000dc1dcc003703a1000dc316c0037039b000dc134c00370211000dc023c00370093000dc02640037055b000dc2f3c0037001b001ac302c006b09f1001ac1dc4006b016f001ac05ac006b09e1001ac00fc006b061b001ac3084006b000b001ac158c006b0589001ac00d4008f02630023c11fc008f03730023c0ddc008f0b8f0023c157c008f025902cb400fe13e2003f83b9800fe0ef6003f8492800fe174e003f8519822f200370bff000dc1dec0037039b000dc0e84003704d3000dc026400370773000dc11cc00370789000dc119400370823000dc118c00370731000dc1c2c0037072b000dc006c007f061b001fc3084007f000b001fc1324007f0563001fc1dbc007f0035001fc115c007f0c07001fc1fd4007f0771001fc05ac08fd) (ReplayFast.packedGroup 3 0x1d1008ac075c022b0019008ac1184022b0823008ac118c022b0101008ac129c022b0c21008ac12a4022b0047008ac151c022b0175008ac117c022b0ae3008ac1194022b0467008ac1314022b01cb008ac25d4022b0001008ac116c022b029f008ac0a74022b0bff008ac1c94022b070b008ac1fe4022b0a11008ac25dc022b052f008ac0934022b0125008ac04cc022b04a3008ac19a4022b011500aac110c02ab029b00aac24dc02ab0b6300aac26b41259013383bd804ce0ee601338492804ce18d60133836781dc2024b00010092c0734024b00470092c151c024b01750092c0a7c024b01d10092c075c024b00190092c1184024b070b0092c1c94024b0a110092c1fe4024b052f0092c0934024b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1150092c022c024b06670092c0584024b00d10092c1e7c024b06870092c110c024b0c950092c31a40d65008b82778022e0c6e008b82398022e08c2008b86108022e1046008b82318022e08be008b85718022e0002008b810d8022e0422008b80458049609460125833480496165a0125860c8049608ee0125851382eda022b01cd008ac11cc022b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1cd0023c0064008f04610023c11cc008f05030023c208c008f04630023c117c008f045b0023c2ffc008f00470080c151c020304010080c0404022b04a7008ac12a4022b) (ReplayFast.packedGroup 0 0x8f01d10023c075c008f))))))
def a20 : List (Nat × Nat) := [(7,0x35784781c00d402a013c07c037017808003e019), (13,0x2fc07141e00e406783001760b605702b015209e04c024411c088038810407c030), (26,0xd6065d2fc87141e00e4070833c1800ae05602a413c09804882340e204101f00e806e030), (31,0x6b12e8047823009e04c021009e04501f00e006e020), (35,0x7141fe0f0072033c17e0bb05882b8130091038810407c030), (47,0x1974ba01c507803801800bb05702a413c09802080f806002d), (56,0x32e97e038a0f0072033c1800bb05702b015209e04c024410a07102080f806000e), (60,0xcba1c5097030013c098037010407c03701800bc05a018), (69,0x35898d438a0ff078038419e0c005702a013c09804881c408203e01d00dc06002f), (115,0x76b0be04b01f20e106f034014007102080bc05a00c), (117,0xd626350e283fc1c20cf06002b81580a9050027813009104701c408203e01d00dc06002f), (118,0xeac70331b17441800ae05601c80e2064027810407c037018004801c004), (126,0x6b032e974038a0ff07803901c20cf06002ec15c0ad0540278130091044810407c030), (129,0x1ac4c6a5d00e283fc1c80e106783001760b605702b414009e04e826012208e04602000e204101f00e0060029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b0049c060c012700ad0049c118401270093005cc21bc017300c9005cc08440ab500ad80bb802b6043a00ad8293802b6030e00ad8294802b608e600ad814f802b617fe00ad808a802b601b600ad856d802b612d600ad814d802b60be200ad8288802b60e4a00ad84ea802b60ab600ad820e802b6088600ad8277802b60cf200ad813d802b6135600ad8098802b60c6e00ad83d6802b6170e00ad811a811ba012708230049c118c0127045f0049c2a4c012701770049c11cc012700010049c2ffc0127045d0049c18240127060b0049c1164012706130049c04a4012703970049c1d040127077b0049c1dc4012700910049c023c012703830049c17e4012705d90049c1ae4012705f70049c169c012705e90049c0a04012702850049c09440127065d0049c216401270bcf0049c324c0127020f0049c083401270c8b0049c2e94194d007980dc801e608e600798132801e6008e00798281801e6000200798411801e608c60079822f801e608b60079814e801e617fe0079803c8024e0a12009381fb8024e0196009382308024e022a0093806d8024e0536009382218024e0132009380988024e11f20093805c8024e094e009386108024e012600ad864e802b601a200ad82d2802b6087a00ad83c8802b6016a00ad8252802b60bd600ad808d802b6015a00bb833f802ee0d0e00bb81e4802ee192a00bb845a81aca015b0bff0056c110c015b010b0056c11cc015b029d0056c197c015b00ad005dc1e14017704eb005dc02ec18c100b5804c802d6026200b5864e802d60ef600b5864f81dca012704730049c140c012700470049c1424012700cb0049c1184012708230049c118c012704a70049c308401270bff0049c0004012701150049c036c0127029b0049c110c012701310049c026401270093005ac25dc016b03ed005ac117c016b0211005ac2694016b0245005ac02f4016b04ef005ac19e4016b0637005ac11dc016b046f005ac2fc4016b06df005ac1294016b0717005ac02d402b708e500adc1dcc02b7056d00adc098c02b7025904e9402f617fe00bd8221802f6013200bd8239802f6184200bd8264802f6026200bd8049802f607da00bd8284802f60a0600bd8000802f6104600bd8231802f608be00bd8395802f6026600bd8252802f60ef600bd83b9802f60ede00bd8005802f608ae00bd83a3802f60d4200bd83fa802f604c600bd8653802f612b200bd85f781dc201730047005cc000401730503005cc11cc017301b9005cc01e401730509005cc0fdc017300cb005cc118401730115005cc036c0173029b005cc0a7401730bff005cc110c01730131005cc23e401730147005cc25dc01730459005cc184c0173005f005cc1dec01730773005cc269401730245005cc02e4017b04ef005ec19e4017b0c0b005ec18dc017b0495005ec1dc4017b0477005ec11bc017b0bef005ec0f5c017b022f005ec1a7c135500b981cd802e617fe00b98221802e6026200b98049802e602d200b980dc802e608e600b98281802e6053e00b98392802e60ff200b985fe802e602b200b9805c802f6017a015b86398056e0ada015b84f08056e17de015b812c8056e0332015b80fa8149202b3047300acc1cc402b3046500acc119c02b30bff00acc229c02b3056500acc197c02b30883042e404ce0e6201338232804ce08ce01338262804ce0c9a013384b2804ce1842013385f3804ce0aca0133808f811e2019703ed0065c2ffc0197045d0065c1824019704590065c184c019701290065c1dec019707730065c0e840197039b0065c002c019704d30065c024c019700990065c158c019705890065c099c019702630065c06fc019701bd0065c09640197022d0065c10fc019709690065c096c0197023b0393401e6037200798239801e6008e00798000801e6104600798231801e608be0079814e801e617fe0079800c801e608c200798232801e6022a00798233801e601b60079814d801e6088600798049801e6013200798098801e611f200798099801e6019600798277801e60cf200798333801e6099600798068801e60f2200798343801e600be00798253801e609520079864a801e602aa0079803c8129200bf0459002fc017c0c2500cb80998032e008e00cb80008032e003200cb82308032e022a00cb806d8032e053600cb82398032e053a00cb85ff8032e088600cb80988032e11f200cb809f8032e013200cb80498032e12ee00cb82328032e08ce00cb80b48032e037200cb84ba8032e104600cb82318032e08be00cb83988032e0e4a00cb838d8032e0ff200cb800d8032e094e00cb82548032e184200cb864e8032e072e00cb80aa8032e094a00cb803c8032e01960c9480aac1dec02ab000f03b9404ce008e01338000804ce003201338230804ce022a0133806d804ce053601338239804ce053a013385ff804ce088601338098804ce11f2013380b4804ce037201338281804ce104601338231804ce134a0133801a804ce09de0133833c804ce0c6e01338265804ce08ee013385f9804ce0ff20133800d804ce094e01338075812a2006b0019001ac1184006b0169001ac06e4006b0503001ac0004006b0823001ac118c006b0725001ac1fe4006b0bfd001ac006c006b003502544011e0002004784118011e08c60047822f8011e053e004785ff8011e03a2004780eb8011e039a0047800c8011e08c200478023804ce15e2013384ef804ce022a0133858c804ce102a01338508804ce15c601338298804ce119201338126804ce152601338269804ce011e0133804a804ce024a01338254804ce179a013384928235a024b008f0092c1164024b077b0092c1dcc024b0c1f0092c235c024b064b06384045608e60115814f80456053a011585ff8045604fa011580f48045603d60115820980456082a0115838580456148201158277804560cf201158265804560202011583338045602c201158068804560d0e0115822180456021601158098804560db6011582c2804560ace0115830b80456015a047c8080c08440c41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5790056c047c015b012101a74024e04c2009381ca8024e0ed2009381268157a00f30047003cc000400f3029f003cc0a7400f30473003cc01e401270af10049c277c012708150049c1d0c012704130049c1054012701150049c0404012704610049c1174012706090049c1164012701290049c1dec012700930056c0874015b08610056c324c015b05290056c1dc4015b0c8b0056c0964015b06cf0056c2cfc015b037306534024e00020093814f8024e00f2009385788024e102a0093808a8024e08c2009382398024e008e009382818024e0032009382848024e1872009381fb8032a00f30047003cc000400f3029f003cc06e400f300790049c05dc0127021d0049c14a4012705270049c09640127) (ReplayFast.packedGroup 2 0xf01210003c1b0c000f02510003c001c01270b8903b84023e053a008f83858023e08fa008f83338023e148a008f80698185a011b0bff0046c0234011f00970047c023c012703fb0049c06ec012702650049c11740127060b0049c116401270a750049c249401270a090049c1dec012702510049c024c015b))))
def a21 : List (Nat × Nat) := [(3,0x17402580e406783141780b005002440e204d02080bc05a024), (26,0x1ac038a0f0072038419e0c005d82d81620ae0548278130091038810407c030), (35,0x38a0ff078039019e0bf05d82b8130091038810407c030), (47,0x1974bf01c507803801800bb05702b015209e04c010407c030), (60,0x7141fe0f0072033c1800bb05702a4130091038810407c030), (70,0x63407e03e01e00e406e03301900c105e02d81520a004f026012208e04001c409004101f00f0070030), (71,0xcba1c507e03e01e00e407003541980c806082b8100071024010407c03c), (90,0x1974ba01c50a0838013c09804001c40a804f02080f806002f), (128,0x3fc1c20dc06c033c140091), (138,0x32e87141fe0d50678300140091038810407c030), (146,0x1974bf01c50a083c01580a804f027013003c01c00c0040008), (153,0x6b032e87142e00fc07c03c010007102780c005e02d), (170,0x6af2e804781c00d404f02600a804f01f00dc05e020), (172,0x6b032e87142e00fc06002000e206e02080e006002d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378116800de0a820037811a800de052e00378145800de17fe0037806d800de053600378221800de028e00378098800de08ca00378233800de08e600378411800de08c600378253800de02520037822f800de0116003784d2800de0946003784a6800de12760037832f800de09de0037833c800de0c6e0037823b800de12be046e8005c208c001704630005c117c001700790005c2b8c001700470005c00040017029f0005c2ffc0017008d0005c2bc4001709df0005c002c006f0461001bc0454006f00db001bc2c64006f0a11001bc2324006f029b001bc14c4006f0a93001bc110c006f024d00924002e08b2000b83b98002e0ef6000b803c8002e0c22000b80018002e08e6000b84118002e08c6000b822f8002e15c6000b814e8002e17fe000b83048002e0252000b8005800de18ca003783b8800de074600378605800de09a600378601800de0262003780b0800de01a20037807a800de11120037816483222001704730005c1164001707730005c002c006f0129001bc0004006f029f001bc0234006f09df001bc01e4006f0611001bc000c006f0823001bc118c006f045f001bc2b8c006f0047001bc25d4006f0bff001bc086c006f0211001bc29bc006f0531001bc0a6c006f0247001bc0934006f0443001bc0254006f0099001bc1f6c006f0091001bc184c006f0893001bc229c006f003704694024604220091800080246053e009185d68303a011b04590046c1dcc011b077b0046c01e4011b06110046c11cc011b08230046c118c011b045f0046c2b8c011b00470046c0004011b0bff0046c151c011b01750046c0244011b04610046c0454011b00db0046c0a6c011b04430046c0234012700110049c319c0ee1008d8023802360002008d80488023608c2008d808a8023601b6008d814d8023608e6008d814e8023617fe008d8221802360262008d847c802360006008d81f68023600f2008d82a38023610f2008d84b480236045a008d83088023608b2008d84ba802360422008d834780236181e008d80468024e009a009382778024e0cf2009382f88024e0a22009383d682fda012304590048c1dcc0123077b0048c01e4012306110048c000c012304730048c208c012304630048c117c01230ae30048c0a7401230bff0048c1824012301290048c022c01230c650048c1dc4012303a30048c302c012304d30048c300c012301310048c0584012300d10048c03d4012308890048c0b241911008b82398022e0ee6008b80058022e0252008b80018022e07da008b80238022e00f2008b82a38022e10f2008b84b48022e045a008b80ba8022e12ea008b80008022e17fe008b81088022e0d1e008b82248022e181e008b814d8022e130e008b80268022e0d42008b80f98022e0a22008b81318022e0a3e05488001c11cc000708230001c118c0007045f0001c01e400070ae30001c011c000700010001c0a7c0007029d0001c2ffc0007008b0001c05dc0007021d0001c14a4000705270001c09640007025b0001c060c000701870001c000c0123045d0048c1184012301150048c036c01230adb0048c25ac0123029b0048c17c4012305110048c1c940123055b0048c09fc0123041d0048c110c01230acd0048c13bc0123048d0048c18c4012302110048c26ac0123010b0048c18dc0123060f0048c19cc012300e50048c08d408dd000385ff8000e08b2000383088000e0ef6000383b88000e0746000381c18000e0d9e000382698000e049a000381b98000e0006009180488024e012a0093804c8024e0136009383f48024e0bd2009381078024e041a009385cb8024e06660093819f8024e02520aea8045c208c011704630045c117c011700790045c2b8c011700470045c00040117029f0045c2ffc011700190045c1184011701150045c036c0117029b0045c110c011700950045c022c01270af10049c277c01270b190049c2844012707e90049c23240127024d0049c2a4c012701250049c12a401270bcd04994022e17fe008b80238022e0002008b800c8022e08c2008b808a8022e01b6008b814d8022e0886008b82398022e1046008b82318022e08be008b803c8022e15c6008b822d8022e0a8e008b82008022e0126008b82538022e0952008b80458025e18d20097863681aca011704730045c118401170c210045c2ffc011700470045c0004011701150045c036c0117029b0045c110c011701310045c1194011704670045c01e4011705030045c208c011704630045c117c011709a50045c022c012f0731004bc0234012f0565004bc159c012f04a3004bc246c012f0117032f4024e00f2009382a38024e02ea009385ff8024e008e009380008024e0032009382308024e022a0093806d8024e0536009382218024e08e6009384118024e08c60093822f8024e15c60093822c8024e0c22009383bd8024e0ee6009380498025e18ce0097800881dc2012700790049c1844012704590049c151c012701750049c011c012700010049c0064012704610049c0454012700db0049c0a6c012704730049c0a7401270bff0049c110c012701310049c23e4012708230049c118c0127045f0049c2b8c012702110049c303c012709a50049c0234012704ef0049c19e4012701030049c18dc012704cb0049c1fe401270bf3023b402360422008d86078023612ea008d8000802360e4a008d807e802360ff2008d840c82fa200f30047003cc25d400f30001003cc0a7c00f3029d003cc2ffc00f30265003cc01e4011b03ff0046c0a84011b09350046c06ec011b03fb0046c249c011b0aff0046c28a4011b0b170046c1f44011b0b0f0046c2b84011b0af10046c277c011b08150046c27e4011b04190046c105c011b04150046c181c011b0b810046c023c011b04610046c1174011b06090046c1164011b0a750046c1dec011b039b0046c29dc011b008d0049c025c0127013f0049c10e4012702610049c001c0127034d0049c1224012703470049c0d3c012700df0049c13bc012706790049c0f5c012708710049c131c0aed) (ReplayFast.packedGroup 1 0x378000800de00160037822e800de08c20037808a800de12ee00378001800de07da0037803c800de0a8e0037843c800de12d2))
def a22 : List (Nat × Nat) := [(1,0x7141fe0f0072033c1800bb05b02b8130091038810407c030), (5,0x2fc07141fe0f0072033c1800bb0570278130091038810407c030), (27,0x7141fe0f007703901c20cf06002f81760b10570278130091038810407c030), (60,0x38a0ff078039019e0bb05702a4130091038810407c030), (72,0x2e807141e00e106783001600ae05682a013c098048810407c030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1629 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1629 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1629 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1629 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1629 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1629 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1629 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1629 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1629 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1629 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1629 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1629 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1629 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1629 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1629 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1629 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1629 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1629 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1629 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1629 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1629 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1629 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1629 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1629 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1629 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1629 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1629 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1629 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1629 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1629 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1629 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1629 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1629 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1629 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1629 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1629 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1629 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1629 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1629 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1629 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1629 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1629 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1629 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1629 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1629 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1629 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1629 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1629 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1629 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1629 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1629 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1629 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1629 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1629 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1629 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1629 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1629 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1629 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1629 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1629 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1629 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1629 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1629 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1629 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1629 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1629 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1629 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1629 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1629 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1629 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1629 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1629 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1629 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1629 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1629 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1629 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1629 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1629 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1629 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1629 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1629 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1629 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1629 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1629 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1629 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1629 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1629 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1629 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1629 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1629 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1629 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1629 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1629 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1629 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1629 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1629 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1629 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1629 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1629 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1629 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1629 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1629 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1629 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1629 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1629 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1629 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1629 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1629 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1629 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1629 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1629 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1629 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1629 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1629 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1629 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1629 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1629 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1629 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1629 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1629 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1629 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1629 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1629 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1629 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1629 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1629 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1629 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1629 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1629 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1629 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1629 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1629 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1629 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1629 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1629 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1629 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1629 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1629 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1629 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1629 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1629 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1629 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1629 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1629 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1629 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1629 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1629 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1629 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1629 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1629 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1629 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1629 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1629 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1629 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1629 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1629 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1629 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1629 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1629 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1629 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1629 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1629 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1629 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1629 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1629 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1629 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1629 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1629 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1629 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1629 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1629 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1629 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1629 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1629 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1629 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1629 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1629 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1629 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 10, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<1629 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11402) : outRef i%2≠0 → outRef i/2<1629 ∧ newAt (outRef i/2)=i := by
  by_cases he0_89 : i<5696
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
        · by_cases he77_83 : i<5312
          · by_cases he77_80 : i<5120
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
            · by_cases he80_81 : i<5184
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
          · by_cases he83_86 : i<5504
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
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
  · by_cases he89_134 : i<8576
    · by_cases he89_111 : i<7104
      · by_cases he89_100 : i<6400
        · by_cases he89_94 : i<6016
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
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
          · by_cases he94_97 : i<6208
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
          · by_cases he105_108 : i<6912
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
      · by_cases he111_122 : i<7808
        · by_cases he111_116 : i<7424
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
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
          · by_cases he116_119 : i<7616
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
        · by_cases he122_128 : i<8192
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
          · by_cases he128_131 : i<8384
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
    · by_cases he134_156 : i<9984
      · by_cases he134_145 : i<9280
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
          · by_cases he139_142 : i<9088
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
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
        · by_cases he145_150 : i<9600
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
          · by_cases he150_153 : i<9792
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
      · by_cases he156_167 : i<10688
        · by_cases he156_161 : i<10304
          · by_cases he156_158 : i<10112
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
          · by_cases he161_164 : i<10496
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
        · by_cases he167_173 : i<11072
          · by_cases he167_170 : i<10880
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
            · by_cases he170_171 : i<10944
              · have h := routePg170 ⟨i-10880,by omega⟩
                rw [show 10880+(i-10880)=i by omega] at h
                exact h
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
          · by_cases he173_176 : i<11264
            · by_cases he173_174 : i<11136
              · have h := routePg173 ⟨i-11072,by omega⟩
                rw [show 11072+(i-11072)=i by omega] at h
                exact h
              · by_cases he174_175 : i<11200
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
            · by_cases he176_177 : i<11328
              · have h := routePg176 ⟨i-11264,by omega⟩
                rw [show 11264+(i-11264)=i by omega] at h
                exact h
              · by_cases he177_178 : i<11392
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h
                · have h := routePg178 ⟨i-11392,by omega⟩
                  rw [show 11392+(i-11392)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11402 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11402 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11402 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11402 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11402 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11402 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11402 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11402 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11402 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11402 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11402 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11402 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11402 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11402 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11402 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11402 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11402 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11402 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11402 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11402 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11402 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11402 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11402 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11402 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11402 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 29, newAt (1600+i.val)<11402 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1629) : newAt i<11402 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
