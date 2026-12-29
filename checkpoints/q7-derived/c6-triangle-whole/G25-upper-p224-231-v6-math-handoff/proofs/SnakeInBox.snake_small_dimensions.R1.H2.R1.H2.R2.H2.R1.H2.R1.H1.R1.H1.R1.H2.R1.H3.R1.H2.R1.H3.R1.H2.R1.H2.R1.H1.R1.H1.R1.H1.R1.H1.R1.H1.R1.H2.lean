import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xd4c351561d5868e901f807dd52c07d5527542c16b5410ddc37b0ddb4dea3f62eed0f13ee47e520390808f563be8eb90eb8f223ac42681ed3ed8faf3eb06981be47448f1e3ab8ea8cc70fc8bb20cdc3362eb0bab0cd42c1076c97f0760530149051c146c1b90c203e804782fe0adc117 else (if page < 2 then 0x8f123b65aa13bf5aae41c905a413901a4008fea3e78f723cf8f0e3b54ba177d493963457315c65d615ca5e210ac430158042e17565dca415904a40c90163ff8fe63e68f6e3ce8f0a3b43858e005878d0533cd5c433f16c356fcb6355e16a3000557256e960814543fe5431508541c354 else 0x8149a7a8145c9c729dc5c7705c596fcdbf07b39ec67b3dec87b1db65761dd847715a667719a6276f9a6176e9c5f7159c527145bf46689bed6fa1be7667db3f6cf1aea6be1af06bb199a6665a3c5c8e424908a41f90264038ff63df908e421907a4148ff23d18f15468908241d902e3d0)) else (if page < 4 then 0x7f163137d81f688bfdf5e8c09e957a45d4f75462d071355e957c5c676ffa2b18aba2ac6e222e76c0e2ab8aa62a36a15a846a0951b548da045489a0254862a78a99fa37eadf9f7e85eb2521948c520dda84f213cb4f31d2274c60816e0a0e58389b7e8381b7d837e02c80a205c69f6055 else (if page < 5 then 0x8a7d4fc609d809601d7eb5e7d7945e357835de57625ce16e75b4d6ca5af96ac5a4566a573558253d54b54fe52fc49b10f94310fc23bb4e1b3420bc32d9c99d24a086415083ff0d542d107e63978d7e3a08872227886e22a8e4a1c8873e345871e1d1856a122847a12884b60c683362e2 else 0x87fdf428441e688679e7382c5d7480e5d8e764a1f6764603480ce03167b202d80add8d7619b6d6da9b506d39b416cf9a64692da40670d9a1667175c5d6d7e456450f556417895e1d77154617572efc99c33b944133a0b4f42913762d1109d249cf7852cd30b051891606cc11d044e457))) else (if page < 9 then (if page < 7 then 0x5d496865e1805155a580487f143d866d37160b9822913244b91264469116444910e44000a81530881bb270f230d8c222e381041a048862d24880e980e2d2c755be3358dfe37e83aa2f083b22ee8b160368ae62b88de63878dee3787b75ede8b0dd94765a2b68ad6340661d4f78459f38 else (if page < 8 then 0x6b65aa06ab1aa571da25b707dc15705a2cc81c207272122f46f31bc6805da055b8027558813af177e1916625841571e4514bfd524297daef710dc3a617802471d46313249bb10618ae56f11472795d25b20894a258a5b9349a179c82f20133ad5a4d6cb1b2d243136b48491494100a5e else 0x23093ec05648de3a460d60e39c18001029e53d94e31368e965940e944f943dd08154d9119446312384d159512c94b2c36209508c567de1e08471f717dd9db20961c6c89a1b9b89a623f71b5dd37201aba6b1204b809a0d871fdc836b561ea896a23e8b2da9f5abdeea8bc9c196a25c39)) else (if page < 10 then 0x7969ba48509e0e2091c2310786902c69b5b678c0880df438a0df80877d7012e91647e259c21de39dc94459e156a580d5b3452d0425b0936d48516753f915987d26016681cf47526cba7436cfa62e988ee3a2d4c469e19887395b586e65bd48d99ac36b15e666c61b296c5da1d63a564e else (if page < 11 then 0x2ddde626dc96a733fdbd78445d1f69a9df382fc58277c856a276dcd67d8406725842473968e4e2c1a0a83d202234e5849f0e6ce5907f08f611ad6366eb421d5851d565b517c75cf84e79148f2e22f5d1e51ad76e236823f5175b983eec61b4aa9e7e1ba601584659d74a5881f1ba02a0 else 0x5f81baa56dc2594259f3d6a386302d694956af5a0a8e0a3383644e3939d2020807e0120e9d7640751de33f6dbc354000904a2ce6e4260fc467c574332152974b356ae32694740acce5509d88d107ec271147cca631e026a68d4e8042107d81f983aa0c506354f6c642233d46551987c0)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x62b5ae268598aa62bd8434e401767685bd90245573533129089713d632cccf842c5b055da8aef3e244d374c1ba07785eb75a6c3b21a6cf343a5c16f80e8df831d521e11e8ca401da14f8a796953a40f727eee2668b261ca2bd861c2980d8e317086c3c00f01342984a808dac260992c5 else (if page < 14 then 0x5691b4601ac0f02be8b9f324472c1cbd3dd1b2d44d5d4070c065123e091414c23a988b0ad07ea234201a6f1d2f67bddd6d806db7769d5a5c3b353aa76a9ca47e5448b3af924681d43a67499089205482b6b61b743b45d5f88d123632e9bb575559596c29ae1636d8a283f58ac6b81a13 else 0x4c48e7e443e12336b8b23697601d894593f8450fff1a51c7752dd09f3f359208219b5e7cb20d35e0607a3e39e127b25d7e26ea09b8e607f07c5d47187f59384a4c109705da654bf52ee4bb586623d023582209976f61b7151613b86409ba74a6e0fb5a4854c4be1ac88329bd3736d85b)) else (if page < 16 then 0x1e554e465993996395ee63829f8f12a577c90f8ad305f81ce3868f9c022a1860234b8763b4ed25d34ecf63b18e3659e39f822590b8939e306dea12a8c559576f6c59c6ee5d347370eb46f69d25759201c7a915e557de15b647e0548c49fc88c721577f0a3258dd8fe68725eb87694edf else (if page < 17 then 0x72bda596c7c82a53c4ee90a20eda737dcbc83f817386c1b473355e6e79b5fc61b998c10a950a08300e6c5981c741688dbb26e42d283e612b10a1e6f61d5b7661bd91e68215150ab97777d11c426c8921f2d649914f8052281002a366ac799558d94267ed548363dd2b6eb176167e5b2b else 0x6ecd8963a1ce7a77c42a663f1e03422851e6c840ad826554502112a96f3d9d363d1c7232dca5d796c4d8850e10b78dc6f077aa05684282dc1f4e07b63d5aa65a618e66a48e9d6b9d3137368dac6b98cbb2e658e2743d2a539acfe165d449c0654e03748e1a64a91d5e69b5d6e6795fb8))) else (if page < 21 then (if page < 19 then 0x13f0c9842084fd4e5cceb1cc039a0dcd9064b3003d3a095f261ed4f0216d3c34b386aa494dd10690db1e4d29277688984824e9ded18e1e5d78bdad1672d9c977c062b18cc6a886b0e843798cc96dec6cf55e8de97665b597e259c869c0d073b31a566fa81c872e9eee3a0d9f402b0442 else (if page < 20 then 0x1e25f3161119267bf9dd663008627b8df487d1d8c24ad88c46c412ad4a18e344dcd8f909219e64aade09783e1a164ade63784086778fc7347bd9aa71c7868251fdf2d1fc5f943f7c9dc7cf921782e4e2611f5f4103b081148e988a23f528a4acd87a49b54bc19d8ddd4aed378197c666 else 0x67e809b64c077d1bd47100255a6b1c3c6972f8c76b38bcea915aca9f0e60cbc0df018a3aa988367019e94251c787c114827c05dd97111e7136a9e0a86fdf097c19f5b7bf52258b55f0c053d2b436e55ee7ca1f0e4a89e8f4fadf646f252c17cd5d8879e59077cda13d8275f2765e5e18)) else (if page < 23 then (if page < 22 then 0x2fdc57f18005e8176859a17e85f416f856755245cd2818d323f88d3f4428c163fe4a123a38d9909f4aa01f79eaa1f709c2394c46e6430e6802c07412f956da60c07823a68da13aa14d853518345cd1c493985f031d687913b4196d7ed88cb48915fa36c12a81df076c1da477b84206ec else 0x640c5c1185e2673060172315861855a103f48455b1315cd8c14e5437276121040fa30e89c226f89c560550e143927e5008307d1cc353101028991d8355501c26ecbda348cc284ff51e135789f744c912d4498a4028e4a3230211ee35b155330e4c3430b9597500532f479cd664089026) else (if page < 24 then 0x37ce370dfd690325c9412af16b32a1dac136c8c771d00da81cf12b17e79f9171edc817e920b66d81c82497e26d3b00e7c66c879e12b172d14446f81b6863679a46f1364856c1fbc685219920e6760cf07c6d4f232b4d9770453a0398cdf765907384c91900167c0ee1e304b839b49c1 else 0x917c8177b846ce327880b204c80a187c58578e9de92a78c004a98dad3114608846d9185c580da61b54771d4a0d12b78b85625189767f17966dcc86337584a775e59157040de360ec40033d97482d352895d1882520b882748897cc4afd1be7580eca024808c3760cab)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8f763dd8f763dd8f763dd8f7578f8f763dd8f763dd60163dd3a00094716062e61d07ea411cdf38f763dd1c8a3dd79fd78d4db184b4a3ce6c7ad07c37bc5c5970440007a0584d39b4e996fd49ed7addd6f398dcde3a3de5e8201bf8709d2883a90e836dc9ef2493ce623a35e62038e1ef else (if page < 2 then 0x5e323dd8f763dd8f763dd8f763dd6c4a3dd8f743ff7ad928e71b63dd8f763dd8f763dd6fe5eb331f9d8941012368f763dd7c6d3267d163dd8f763dd1c9dbf28f75e948f763dd8f763dd75b23dd8f763dd8f763dd4d8a3dd8f763dd8f74e6732f5e6d8f763dd8f7578e8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd6a5a3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)) else (if page < 4 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 5 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd))) else (if page < 9 then (if page < 7 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 8 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)) else (if page < 10 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 11 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 14 then 0x8f763dd8f763dd8f763dd8f763dd895a3dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)) else (if page < 16 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 17 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd))) else (if page < 21 then (if page < 19 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else (if page < 20 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)) else (if page < 23 then (if page < 22 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd) else (if page < 24 then 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd else 0x8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd8f763dd)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x16c09e04b005cf026812c017ac09e04d025db027813409747084e7027811c00f5c09e047003e702b813c08f3c092047003e7027812408f8a055026811714092045002e28154092045fe03f017807ff80fc07601ffc07602f00fff01f80ec06f3b097dd81ec07601bbb03d80ec0576e07701b809f880c4052011e20310178047880c405e02997847e5e119978447580ec05e02b94847652111e206901880a7380bc04e007ce037017809f380dc052027dc05e029013e101080640238404201d008e1010807c0231f08ec7c2231d088e102e808403b7403a015006db01d807c0376c03a01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005d900c8054013b807c02e007dc03e01900bfc032017003cf017807c01f3c05e011007cf00f804401f7807c02200fbc02200f003de011007802e6807402200de804401a0059a01d006802e48064022009c8044012005,0xa850a570a2909fb09cd09b70989095b092d08ff08d108a208730844081607e807bb078d07770748071906ea06bc068e0660064a0634061e05f005da05c405960568053a050c04df04b104830455043f0429041303e503b70389035b032e030002d302a70279024c021f01f301c501970169013c010f00e200b40088005a002c0000) else (if page < 2 then (0x2f2119bc8447c81dc0ce057fe07903b80dff81e40ee057b88586e214fb88536e213bb884dee212fb884a6e211fb88476e2119b88447881b40d2031e206f03681a7881bc09e02ffe071037813fe81c40da04de206d0328137e81c40da065e206d0358137e81c40da06be206902480a7c81c40d2029f20710348127881a40ca029f20710348197c81c40d2067b0853ec214db08526c213bb084dec212fb084a6c211fb08476c2119b08447f81840be01fc205f027807ff81840be04ffa06102e80770817409a01dfa06102e8137081740aa01dfa06102e816f081740b604df206102c8067c81840b2049f206102c815f881840a2011e20610288127881840a204de2061028813e9c06e02f014009e04a023003b6813408a00dda05d026811768134096045ba04d02581175813c09600b,0x9760960094a091c08ee08c008aa0894087e08680852083c0826081007fa07e407ce07a007720744071606e806ba068c065e0630060205d405a60578054a051c050604f004da04c404ae04980482046c04560440042a03fc03ce03a003720344031602e802ba028c025e0230020201d401a60178014a00e600b8008a005c002e0000) else (0x1ce0af054829ebc1520a7043db82bc1520a7a104e82641234209f04c82477c13e09b047df827c136097a104f825c11fba0a104e82368413a095046df82ec13e09ba104f8274137b60bb04f826f6c13e09d04ddd827c13a09b9f04e826c117b20a104c82568413209704adf82dc13e097d705b825c10fae0b704f825edc13e097043eb82dc132097d704c825c10f6e09f04c825f3c15e09f047e782bc12208fcf04f824411f5e09f048823f3415a09d046d6827411a085cd056824411b9a09d0488236b413a091046d6824411a085ad04e82341175a091046822e84132091044e482a4132089c9054824411392099048822724152089042e48264112085a904c822410f020790388186fe179bf85c6fe161bf84eefe137bf84befe11fbe85e6fa171be8586fa14dbe84befa11dbe8467d81ac0b603bbc85c6f2161bc8506f211d,0x9fd09ce099f09700941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a502760247021801e901ba01a4018e01780162014c01360120010a00f400de00c800b2009c008600580042002c00160000))) else (if page < 4 then (0x7f837c19e09fff06f835c19ffa0dd0668277f41ba0d504efe83741aa0cddd06d833413bfa0dd06d8337e41b20c904cec8354192099d10678324123a20cf06682474419e0cd064f703781a00cf065031811dbc0d0067832818c08e0277703781a00cf065023809dbe0cf065823f7419a0c5046f6837419a0c5dd068833418bba0cd0658317ac19e0cb045ed833c19a0cbe90648314113d20d90648317a41a20c9062f4832418e0c5e7067831c10fae0cf063821f3c1920c7043f2831410a045e506a831408bca0cd06282175419a0c5022f2832418a085d5064831408bca0cd06483175419a0c9062ff82fc15e09fff05f82dc13f7e0b7057827efc1760af04ffd02f81780bb05902a8135f60bb04d80efec1760ab01ddd82ac13603bf605f02e016e0b2053025bdc16e09701bfb82dc14e037f705c82dc06f620ad0548246c415e0ad048d882bc15a0a9eb05d82ac117d60bb05782afac1760ad055dd82b415608beb05782b41575e0ad055822eec15e0ad055f482c41520a5b1054829c14bce0b7057829edc15e0a7043f382dc1520a7,0xc830c540c250bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f09f909a3094d091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870431040203d303a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x38a0c4e28113f40fbf607bf903cfb81dfbc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026e48126fc07f7a03db901cd880c6bc05f5602ba9014d3809e840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0107f83ec1dffa0f50768376020ff07e83effc1f60db05dff83ec1d60bbfd07d836c177fe0fd07d82effc1fa0fb075ff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0d705bff83e41ee0b7ff077833c15ffa0ed06682b7b41ca0cd056fe83b41ca0adfd07683ac15bf20e906482a7e41d20e5054fc83a41ca0c9,0x7660750073a0725071006fb06e606d106bc06a70692067d06680653063e0629061405ff05ea05d505c005ab05960581056c05570542052d0518050304ee04d904c404af049a04850470045b04460431041c040703f203dd03ad037e034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3f417a0bbbd05d8276f41760adb90548267e41720b7b905b8266e416e0a9f405e02e01640a404a7a82969412b7a095f505cdc8256e414b660a5e50568296b414a085e50548296b41520a5d504e825674132095cb04d822eac13608bab047822e6c11e08bab046822e6c11a08ba704b821e5c11e087c7044821f1412a0859504682162c10bf40ea065f2075032fd03c81d7781ac097b40d602bda06b025fb03681af781b40d7bc0d2067da065022eb032dd02d806fb815c02ff407a01dfa03d01dfa03b00ef901c8067c80e4053e4072037e406e019e406e029ea015ea025ea03dec06e033e805400bd00c80563802400f6005e005e2c703,0x7ba0798077607540732071006ee06cc0683066e06590644062f061a060505f005ce05ac058a056805460524050204e004be049c047a04580436041403f203d003ae0399037803570336031502f402d302b202910270024f023b021a01f901d801b70197017601550134011400f400e000cc00b800980079005a0039002800180000)))) else (if page < 9 then (if page < 7 then (0x72c38183900c9b68d620d402a75639683a80d55501140840050013441974190048ed60f803c710175c401d71016dc401b76b07f01fbb583f00f9ab8d0fa20cbfa18cbb8d8bf78d0bf37e8ba77e0ba3698aff55010c08400300123804501e008003a01a002c400e2061014808002200e0046e02e413a09a0467702f81600af053023bf81e00ef075039819dc507283378a0e5064fa83a01600a90535180cc056024011c00d7004001c40d806102780c005fc50668326e008003881a00c204f01800bec008003081780b80500104001840b805802800f004001d00a0032e008003881b00d005001871409a049fd07a8357f41ea0e5f907a8397ac1960abfb075832fb41d60abed075832fa41ce0c7e50628297b41ca0c5e90728317b41d20e5eb073f583979c1cbb60cb04dee836c137b20d7063ea831412bba0d504aee835418bb20d5062ed835f901a80cc0640314109a80cc0640314108044fd05e82b6f415a09d,0xb0b0ad90aa70a750a360a0409df09c909b3099d09870962093d0925090d08f508dd08c508ad0895087d083e07e70783074706fe06b50692066f063305e90585056204fe04a7042a03d303b0038e036c034a0328030602e402c202a0027e025c023a0218020301ee01d901b7019501730151012f010d00eb00d6008d004400220000) else (if page < 8 then (0x1d00d80680324188088d805c026412c0940446c02e014009904b0223601700a004c8250111c00c005082781380908003fc1ec0ee06f02fb7817c0a004f825811d7c0a004f826812c08ede050027c1340960477c03c01d20e60720323e01e00e90720320151f00f007483981c80a8f007003441980c80487e03c01da0ea0720333b01780b00568290119d80bc05682a814808cec05e02c015a0aa052714192085d620d503f81840bf1803a81600400190046b106a81840be04fbc02000f2071033816006f6c09001b0043880b3fd07a83301900c50426402a013008904302138a065026f02358cd816c05702380f807003701971018a045b4c09800c7203501980c50548244113dc0be05802bc15408eee05f02bc1540a604766027012008d0450212aa002800c004de06702f816e0b1055828013e09a0484600c204901c00640280118e01840aa03b00f8077701780a004e826811955010a00a0034001e40ec06102f014006e01f00cde02c015a0aa0520232f808003e81e80e206501dfe83541780b80590290133d58e06071037819005f7004001c40dc06b02680c00237c04001f40e806c02e00f3ab1c0c0e206f032013f7017809d04c8244119d58e2e0e503881bc05fd58e2e0e503f81c40dfe80ec07283241880a9e706382e01600a90527003401800b004f027012208e0460082e01600a9052023c10fb40ce066032c115d40da066032c1157903a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a2d415fc130018,0x1191114810ff10b6106d10240fda0f910f480eff0eb60e6d0e240ddb0d920d490d000cb70c940c550c0b0bcc0b750b460b300ae70a9e0a7b0a6309ff09dc09b70961091808cf0886085407d70780073606ed06bb064b060205ab0555050904a5044e040203b9036d032102d8028f021201c9018d015100fa00c80096006400320000) else (0x8c012407002000c80580297804001e40ec07103280e23807d030811404001d002c600c205701b8080032014b002000c205c02b8140041fe0ec075833c1940bb0554700fa061010007402800cff06782f813e09a04b023a1004801400400120060025200d0058028012408c008a601b00b805002681280897e04001fc0f407603700fa5c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600a16004001840b80580280082f008003c81d00d005801c5300d805c028013409400c88014004001100700300117e04001fc0f406e02f00fa3c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f806801d2e03700c005e02a013003ae008003881b80d80680285c010007103701a00a0030b802000e206e03601400611002800c004001100700323005801c00800320140044600b0038010006402c014c505e02c015a0aa042fc83d81ca0d806482e2000fd07a037019a0adc005f82e816c0ae04f7f030017e0ba05b027bd81bc0d806b831812d1802c008003201600470030014209c04c0242020fc07c03c01c00c0bc05002741340940464041fc0f807803801810007e83d01d80dc05e70030014209e04c0243801800a104f0270131e00c005882b8150090e805c02a414c0a40447402e01600a90520223d81dc0e8073831814de80ec07403941880a4fa07703b01d60ca0557803001620ac0540243c01800b105702b0121b00d00648318188088f907b03d01d00d805c7f83e81ec0ee06f02fbf41f40f40760370179f00e006c83581a80c8b8050026412c0940445e010007903b01a00b1c00dd06d035019809cfc07003741b40d40666f02f813e09a04b023b401600910470230111dc0b005782a814c08e,0x13e81391133a12e3128c123511df1188113210db1084102d0fd60f7f0f280ed10e7a0e230dcc0d750d1e0cc70c700c190bc20b6b0b140abd0a660a0f09b8096f092608dc0893084a080107b7076e072406db0691064705fe05b5056c052304da0491044803ff03b6036d032402db02920249020001b7016d012400db009200490000))) else (if page < 10 then (0xe203e41ae0be05302676c19a0bb04e8250119f20e7067832416e0afe203e41920a904e8266e008003e81c40dc04d0180047781760b704f826813208eaa8110028013406002000c804401d55022004f02680c0040019008d8010007d03081540a002000cdd82b414009d04a022eec15a0a004f827410b55009e0110078012aa04400a004901800bc0400110064700c204d01e008003a014006554088014009e045018008002200caa802f008803c009f20d5066832413b1002800c00400110070017b51c0e5006502480e0060029008eb102d01580a9f20f607403541920b8b002000fa06102a81400920208003e81840b605001f00ec04001f00b6b106b81680a997c190048d120ce0276890660132fc02b00597e0150028db60da02d63405b00db1a02b805dac41ac0d402b0152fd02b015002c014687067033009c04c8003f41e80db05d8277f01e00ea07202f01600ad05502938a0cd042ca00e206701b80c0052024be02000fa06c03081540797103d01780b805b025006ac207a03701b00d604a0155840ec06e034019c08c026b081e80bc05c02d81280351c02e00ec04001f00e8052c007f03881840b004f0105f80fe076038818409e03ee805c02c01520a4043f101a80cc0640314109d80af056829013a091bb05802b4148091045f602f015a0a904882339419a0bc05682a8119c407f83e81f20ee06f7382e01600a905202239c1920b70548290111c407c83241600a904cef827813809b0457502e815c0ab0456d027813809b0456b02d813c0970436a027013009504271019e04f,0x120411ba1171112810de107a10240fb10f4b0ee70e9e0e550e160da30d3f0ccc0c8d0c510bfa0be20b8b0b590b100aac0a2f09fd09d809b3098e09690944091f08fa08d508960857081807ce075e073b06e4068d063605df0588053104da0483042c03e303990350030702be0275022b01e20199014f011300d7009b005f00230000) else (if page < 11 then (0x23c07f02780bc04001f00d7101f20c905682a4133760b0056829013a08bbc01fc0f2068030815ef808003e81e80aa01deb06682ec1600ad0467f83ac19e0cd05d82b7341780ad05502a41236e0a90500274132087cd05d827c13a099fd07283341920a9ba409c0480070021920b704f827413374813009000c0042e9027813001e00c7e835413a09a048c001fa0e5066827758955023c0d402f015007c02000f807401c004b604001fc0ec06e02f00f8070037019005aaa044010805002781140600200088022000fa07a03a01840b805802800f00410007903a01a00c205e02c01400700208003e81e80c205502800f0040019e283fc1d00e705f02dc1600a98003e81e40ce03701800a404910038818406002000880380117e03f81e40e206e02f00f806f1e02f00f807602000f807401d0007d03081780a001d00c8033e81d00e206102f013407802088014004001d00880380160088e01840b603b01000740291e02f00ec04001f00b003bab1c5c1d40e603881bc09fb80bc050027413208cdc05001f00c005e026010004401c008d6206102f815009fc407c8247ab1c0c38817e04001fc0e206402f6b107801c35881a80cc0649701c40dc03e01b80bc05200eeae6b1d62023d62013ec05d82b41540a9048f5638185f010007d03881980b803beac70303e81c40da0668003081780ae05001b8080032014aa811002800c005e02000e80440117c04001f40e205b02680eef015a0aa05482441198d8ba20ae05400dc04f5f8120010eac7170b803a81cc08003e81c40d005002780c3880f9066032018a0bc04cc001f40e206e02680c004001d008e682f01600ad0550293e41ca0cd06482b7341920ad04c8216e008003e81c40ca05002480c3ab1c0c2e008003e81c40dc06402480c002355022004f02480c004001d008d5400c8044014009,0x150e14b7146d142413da1390134712fe12b5126c123011f411b51179113a10fb10bf10820fe80f5e0ede0e610de40d740d100cad0c490be50b810b1e0abc0a580a0109aa09510908088c084d082a07b70792076006fc06e406cc06b4066b05f805ac053c04c90472042903dd03b8031e02c70257020e01d20196013200a5003f0000) else (0xd62073dc05e027c13a0990465c010007103701b00d004f026c600f2061010006402c008b802000f207103701400600298003f41e80cd05682774019e0af056824411808880030817809203800c80500236004001840bc05c0280066f808003e81940b804501e7383241600af054829011197c38a085cbe1c5072e5f0e283575897401fe0df06a007b4483c01c80e006702000fa06402a0124060020d6216004001e40c20540278124041a20cd06282f01600ad05266832c18a0bc05802b4149a20c906282e01600a90524700b802000e806801997c38a0658c016007002000c805000ff00e006c83201317e814a08501600a2ec1600ad055029011997c18a04c0240116aa013c05e00f0025c0100071032814008a030b002000c20550280114041d58e0617004001f40e206e02800c00538d016c0ae054009f141700b605802b8152085eac70307303900cc064eac7030e201fc0e206102a80a403e01deac7030b802000fa0710370140092030eac7030b803900fa07903881b80a0030eac7030bc03900fe07903881a80c8058e205f023808003e818404a02000ef5638185f00fe07d03a01c40cc03baa805002780ec06001d00c80440130007d03a01840bc05b02800ec041c40bc0460100079030808003200880030815c0a003700f806402955023005801b808003200a0047903881840bc049010006401155022004f02280c0040011007df023808003e816c07602000ec001f40d805501d808003e01de205f40d00300148080032008cf06482dc15e096044021ec007d03881840ae04d0105c0100071033814005e0299401c409203701780a40237004001c40ca04d01480463805c01d808003e01d00647007602000e805002200b8e01f409a02000e80500237803c81d00e206102480e23c06102780f803e016008c600b0037010007c032014be02000fa06c030816c0777c04001f40e806102d80ee000e206e02480a404c011,0x161c160415bb15571500149c145213fc1399134212eb12951270124b122611da114010cd107710210fcb0f810f5c0f050ec90e8a0e410e020dc30d6c0d150c950c560c000bb40b340ab40a3409b4094308d0085d07ed077c071906b3065105eb0587052404c0046a041303bc0365030e02b70260020901b2015b010400ad00560000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x19e09f04782132415208a044e682b411a086cf048823c1099e0af04782122810c084d6217e04001fc0dc06402f015007c037cbe1c5002fb03781ae0cf064826412dfa0fa07603701600ad0466b12e8027810804f00780135885e01ac0d404001fc0f206802a01275885f81a808003f81e40dc06402f015007dd58e0617004001f40e20640278124061fe0fa07c83b81bc0bebc02000f206502c0114071f40f2071030817809a02000ed8010006102f01600a001db802000e206e0360140053780ba05802b815a0a4046022b2f87140d4066e204780c205b00f8066e208003c81d80d0030014809a5c07101f00bc0540260077f833c17c0b005782a8123b60bc050027412808ce006f83641a80c804c7101f40af056826b2f87140b40568e01840b603b0100074019c404001e40d006101800a4048019008c001c40dc06802800e006002901300935885801f008003081780b405001071409a005c906282e01600ad054829b8803f00fc700aa04501d808003e01db802000f2071027812406002f8f017806e02f010007c03200efa07903881840920380100077ab1c0caa812e037019007c03701800bc01c004e202fc15fd80e807283701b00d506265f0e28156c008003081780aa0500105c01000710328140060025e202fc13fc407f82ff2f87141980c88003fc1f20f406c02dee802400dc05002780f806e02f0148080033740120010ba009800c5d004f007ae80270039fc0fc07c8300023740b4e022ba45a90115d22d3827804401ebb04f826c10c084d906a82f01700b20527c03c01c80c805c02c01520a40446b10e203f81f00f003edc010007103701940a0030,0x12ed12be128f12601231120211e01160113b10e5108f10360fb60f290ea90e600e090da70d500cf90c960c640c1a0bb60b5f0b090ac00a770a3a0a0809b1093308b60843082007ca07a7075006ec06880626058c0569051304ee04970440041d03fa03c8037e02f102cc02a70282025d022101fc01d70198015c011300a300570000) else (if page < 14 then (0x65d0e283e00e206a0348198099bc0d6050027c13a098047022eaa04780bc03b01b808003e00e0026b12aa047810805402780f806e02000f8013c81c40d806102f01400600290100066000fe07602e016c09e04d01f00ec0350007d03d01840bc05001d807c03b55038816102800c005e02000f80478812e08f01dc06002f010007c023f40f207603881b80d004f02680e2aa05840bc03e01d807c03a011bf02000fe07102d813c07c03bd621c40be05e00fa0790388192aa04740d806102680c003a011aa81c409704a005e029008801bf81f40f206e02f017007602fe204f01f00bc054020008802230037014808003e019002c700fa0610100074034014de05d82dc14009f0470212aa071023c01f00c80440137003c81c40d806101480463006102480dc03e01900a7602ec1600af0568293f419a0ad0550290119e00c005702a0120031d506282ec14009f04efe836c14009f04e8253f41d60b005782b41499a0bb05802b414808be203d81700a904f821f3c1920af054825810f8009e04c02400c2021bc01f40f206102b80df880f605782a412dfa0cd04e8264123c407e836c15409f8f017806e02000f806801ddac3880fe07e00838803f017e682f01600ad05502a6000c205e02e014004001d00d0033f419a0ad0548246f012804001e40ce03701800a6e008003881b00d00610178046e008003881b00d00610180047a01b00cf0668324188088e203e81780af04e822ee80278120061010ec03241520a004c8253f41f40e506e03341797e04001fc0f205e02780dc05fac42c00f804001840bc05001000776c19a0a004f827411997c38a0d10678247b819e0be05802bc14c084d805c0280132094046822b2412208a044e783241600ad0500244109c407702c015e08e04277033c18a0bb05b82c015e0adaf04f823c1098a0a90488228113d80bb05802b4118086,0x15671501149e142b139e132212a5123511c2115110e2107c10180fb20f4c0ee60e840e220dcb0d740d1e0cc50c6e0c170bce0b850b3c0af30aaa0a610a1809ce0985093c08f208b50879083c07e507a60783073a06ca068e062a05c60562050c04c20483043a03f1038d031a02d10292023c01e601b70161011700b4008500490000) else (0x388033b002000f206102a814009a020e201c406202ce203fc1fa0f506782b75885800f207103081600a8050010007f8811f04001e40d00610100067880f605f02a412c087fd07303901760b00568292000ff07d03b81a80cf05f7101fe0cf050027c109fa0fa07a037019a0bc056e5e0e205001800a801800a35884600b404901b8080032011e203fc1c80ce05e02c015e0aa04f0274121c401ede00fe07903880f406e029c681c401700b0051c407d03d81780ad054827c13a084e202bc15a0a9dc05e02ec15a09d04a022f880fd07c83981780ad0548277f41d40e605e02c015a0aacbe0b805802a414808a03c81c40d3c407e83a81d00c905e02c415a0ab054ff03d01d80e206101f00c005e02a0137101fa0cd05e02b413a099e203f41d80ad0508274137f20e505e02e01640ad04a5d206a8254038018e202c015e0a9d621c407f03f01f00f09701b809e03701800bc054011d606682ec15a0a004ef0303e81ec0cc06401dff83f41e80ec06e02f0177fe0d406782dc14009f0425c010007903881b809e0490186b12aa04b80dc06402780f806e0300178013fc1bc0bb04f826812c08ee805802a412e087ff077833c0638d015c0a803880c71b174415c0a803880c77819e0be05b827c13408a0427903881840b605802800ec04001d00a6102780f806e03000f8064022008c906383141700b005682a6e8027813003700bf283141780b005682335819a0bb05002741177e04001fc0ec07103580f8077ac42f00f804001d00e206a03200df880af056828013a0990427e833417809d04d02641197003c81c40dc06102480c3b01ca0bc05d02c015c0adcba1c50728156e9027013009000a80438a0cd04f8244063d00b00548298111f20f607a03a01b00a9ec05802b415408ccd04f8274123900a80538260112084,0x14be14a81444141413ca134a12e6129c124611ef11a5114f10f6109010050fef0f980f590ee80eb80e620dfe0da80d350cb70c3b0be40b8d0b370af80ac80a7c0a1809cf0983092d08d7087307e607900754072506e6069a063705bb054c04f604b7046e042503c1034e02f702a1024a01f401c20176013900fd00b4007800490000))) else (if page < 16 then (0xd6216007c02000c205e026808002397438a17e072838010007f03c81b807dec0e8072033c17e0af05682ac109ac42fc17807f03c01c008003c819007c037e406a034419e0c50488212000fd07283801a80cc06282f0139ac40c205f02a007f880ff07c83941780af054827f8812e08f01ec06002f010007c01dac40f207103501a7589740aabac438811802a808003e019aa8110038818406001d00c80440140069401a006e030014804400fd58e061c40bf01fc0e2064030807fb583f81f00b603701840bc03b01b809ad4024009e02f009003c009e80e406a03301900c505e02e016555009e01f00780138a13a01f00f0076032015006b880ff07b03a01c80db05e02bc14c09d04b8212e80710120061010eb107f01c40de064ba409e04e02400c2021e203d01700a404e026c12e084e406f035019e0ca064031818a0af04882139019e0be05802bc15a084e203fc1fa0f9e203b01c80b005682a75019e0be050027c132084ff07d03d81c80d406782fb0017c0b7050027c133c80cf05802bc15a0a6045fe83b41cc0ade203fc1f20e6072037819fc80cf05f02bc1540a60427101fa0e605802b411974038809d00f0043701ac0bb0500274119c405782b4123c404f8274123c407f03e40fa020e203b01cc0b005682339819a0bc05682a4123f20da06a02dc14009904a73039019a0bb05802b4149f20da06c8267b81a80cf066832413e08e02777035019e0cd06482bc13e04eff077839015fa80cf05f028013e09d04275039016e0a9053ff837c1a80cfff06f835013ffe0ef072033fbc1c80cf057ef835019e09fda06b0353a81cc0e4bf45d10e202bc058028ff07c83d01d00d805bf101fe0eb05e02bc135c407f83e41bc0b1057827c12dc00c004f0260120021,0x142413b1133112c1123411de116d112e10ca1059101a0ff50f9c0f1c0ec50e520dd20d790d090cca0c660bce0b8f0b500b040aa00a1609c00990094608f0089a085107fb07cc0775071f06d50696064d061d05ed05b00566051d04c70471044203df037c034d02f702bb028c025d022e01ff01d001ae018c014000f700ad00490000) else (if page < 17 then (0x35418a0a90500264123520a004f8264128087e203341920ad05482741157004001c40d806703080c0023c406002b813c03fe282b4122021f207103701840a0030014809801174013c09c03080873c18a0b0056828013a091e506282c0152099048f141fe0ee05d82c015e0adcba1c5066032000bfe0fc07d03c01dc0e006f030017c0b7de05b828013e09d047022f8817c03e81e40c202900ef102000ff077037815a099e203941aa0ad04cf102000ff072033c13f55038812e08e01b809e030017808003a011cf064830017c0bb05b82bc1580a604c82401095500dc05e02280f806002f010007c01c00d004eb10bc02000f207103401840b4037014fc83d81e80d806482a75785801fc08003081700a004f0228083e41980900308147880f907803241800b10570264121ac4ba41c40be047823809e04e024010007d03080f8040010e2018404201fba01c404880700317e01500980480027f01e00ed06602b2000fd07d03d01cc0adaa8110028013c08a030013808003a0110077803301720ae04ce802c013a0990488238109d80bc05d82c015a0a4045e6032c13809004682135019e0c704f8274136084e2835410b9741980c8062815408b4e037017809e04a024811401c009e205e01fa0e406e0334100079038819ffc1fa0e506682ec13bc407f83e41dc0de05782a411dc507502dc15e0a704575638185c00f20710320184092030017eb10b002000fe06102b01500a004d00cf102f012804001e40e202900bde010007903401840aa038aa81c409704a005e029008803f441920c505802a414d55008a01700500273813c0900478216c008003081780b004f01000472f83d81e80e806d02dc0f0048e203fc1c80bc05782a813e084f406a82f01700b205682172f83e41aa09d0260122e807101fe0f907b03b81a80b1057807b880af0548247701760a004e826411997438a0cc0640197141780ba05802b815a0858003f41e80da066032c17808a,0x165e161515cc1575151114d414a4143513f613a01357130012c1124411ee11971140110310b9102c0f950efb0e7b0e320db20d760d050c440c140bd50b960b5a0b100a830a4709f1099b095208fc08d9088d081c079e075506f106a7062705a7054304ec0486043d03fe03c2035e02f80294023e01f20172014200f900ba00640000) else (0x6a833417809d04d0233b81d00e706f034019e0c905e02c015a0a904702132e87142c00e004001840aa04f0106b132e87142c00d504001e40c204f02600830017c0b704f827413355023c05e02280f804001f0070034013fa0d4067832413e09d04c8213880f40520274133ac42f012805b82000f206a01b80c0053740aa81c408c03fc19e09d01c00bc040011007f403341920c505b82a414808aaa811e02f00ec06e02000f80440099e0c505f02dc1600af054e5d0e28214098048ba409e01780880240110078012e008003c81c40ce05002780c3f419a0ad05502a4119c507c03801700a004c8217fc19e0b704f8268132084e283541700a805002641216004001f40c2058028008003bac4ba455504c00633c18a0b705782b41520999701c409e03e01800bc04c00e8003fc1c80de06a02dc15fc407f83f41bc0cf05782b7880fd07c830015a0a904f826758858010007f030816809202000e8047880ff07e83a81c00c905682a4138099ea06682f016e0af05682a814fc407f83dc19e0cd05782b6aa04400e204901800bc04001d008802bab1c0caa81c409704a00e203e01d80c005e029008f101fa0e606482c415a0ab054f101a80cf04f8268132084da06a032416e09904a02235887102f00e003c81d80b4056e203fc1dc0d4068033c19a0910425c02b41520970488234111ac42c00f804001f40c205e0280083fc1c80d4068033c1920c505b02781300910470227b585f02f00fe07e0210100079034017007803801b6783141600ad04f8274123ac4cba160066032010007903081780a804f010007ffc1c80d4068033c1920c504b024411c089d6216007c038010005e028008003bc40b804e810007103581a007c03000d72033c17c0af0568244109c80d4067831415e0ad0500246e008003e81c40dc04f02680c358858010006102c014009e0450105f807202bc1560a701600a3fc1c80cf05b82c015e084d6211e08e018408a03e01d808003e01d0075540e284700c204d01e008003a01400365d0e283800be04f00fe282ec16e0ad0548246000ff072035019e0bb05beb10b802000f2071037013c09a030c906282bc15a0a90500264129b40d40648280132087dc06682b414009d04a6e03141780a004e8217fc1f20ee06f036c17609f,0x19f319aa19061893180617bd173d16da169d161d1583152014ad1457141813b2134e130512ae12581201119d115e110810a4104d0ff60f920f120e940e310dda0d5a0cb30c4f0bf80ba20b3c0acb0a750a02095e08b7086107ba073006bd063f05e90586052204af04560400037302f302a7025e02070194013100e8009f00560000)))) else (if page < 21 then (if page < 19 then (0x3ab1c0c25c07103200ec06e030017803b58955038807f03881900c205400f8077ab1c0c25007903881bc06e02f014eb109703c00c803b01b80c005e00ed6217103f81e40e206e03080f806fd58e0617c03e81c40cc06101d8076bf07102f207102800bc04001f008c001e40c205002680f003a01900655408801c40c2029010007c02200ced61c407e82f015e0ad04e8264109d58e0617003f81e40e206c02800c2aa05200d0058027812402200a0026b10b002000f2071030817809a020ff07203501a00cf066823809dbc0ad04f827413409904702131b17e41fc0c005d02b813c03fd621c403e81e40e206e0308047fc1ee0e405d82dc15e08e01beb10e201f40f207103701400616004001f40e206102a8064023ac438817904001fc0e2050017f2035019e0c505802b4140091e70630314152096048823810ffe0fd05d82b414009f04e822bfc1b00d705f02dc13208801b7d03a01c40d006102680f0061920b605802b815a0a904c821b681a80cf04f82741320860426b10e204780c205400f806802db80d805682a413e09d04cc700c204d01e0074028011e283f419e0af05682a4133a80cf05d82bc14009f04cf503a01c80b705802a4111c405c02a414009d04c82178a0fc07c027c13a099042f141fe0cf057827c13a0998c00dc05201f00c805002355038817f00f8074028011b002000c205e02480640230007f83b81c80de05d82dec007d03881840bc04d0104d816c07902b80ec06e01fba00c005f02dc0c202100ef3839019e0af05682a41171c02e013407601f00e8046e007903881b80d8061024df80fe079037018406e01fd806482a413a09904b76033c19a0c4048822ffc19e0af055029813fc506c027c13a099042e7832416e0af04c821ef807d03d01e40c201dc004e0260120061010db82c01520a4048821edc1600ad054824411bc408f007c03a011003f402b4152099048f101fe0fd07c8273e81e80e206102f01340418a0b705802bc152085afc11e02f013c07c03b01b808003e011002554088014009a030014808002200e,0x179617161696162315b0153d14ca145713e713741301128e121b11a8114510e2107c10160fb30f4d0ee90e830e200dbd0d5a0cf70c950c320bcf0b690b130abc0a650a0f09b90962090b08b4085d080407ad075606ff06a8064f05f905a2054b04f404ab0462041903cf0386033c02f302aa0261021701db019e0149010000730000) else (if page < 20 then (0x38811007f83f41ca0e005782b413809902800c0040011e203fc1fa0e505682a413bfe0d405d82dc13e0990470218109c407e835019e09f04e8213880f607303781ae0b805702a013e09de203f41f20e506a02bc15a09c04c7101f20e506d035015e0a80500264120084e203f81f20e5060026410a011e203f41f20e506a02bc15209cfd07a03b01b60bb04ec001fa0f4076035417609de203d81c00de067830015e09f04e024010997438a17007c0354100071032013c0610007903081780a0038010006402c014ae053827812008f045756381997438a17007f83f41f00e406782f816e0af04001c40a004f01875638185c0100071034014009e0450186b10e205c02c013a07f83f41f00f404001c40dc06102800f8060020eac7030bc03fc1f00f007703901c00de06002f81760b704001d00e203801bea033c16e0af04f8274132084aa8110028013c08a03001000440119a0c9054827410bd58e0617007202000f2071036014009e030e203fc1fa0e4066832415e0a904e8267d01c80cf05f02ec16e0b205782b413a099ff07c03d81e00ee07203801bc0c005f02ec16fc80cf05f02ec16e0af0568274109c407f83e41e00e4070033c1800bc05782a4133c407f83e419a0c905782b413a099e203e41c80cf06483001780af04d0047880ff07e83901800af04f8266fd1744aa81c4094044015e07102480e006002000f8047fc19e0c505d828013e09df906d035016e09904a0222aa04a02200710280124070030014808003e011aa81c40940460220071028013c06002901000640230007f83d81c80cf06682f81760b704e8230077c407f83f01f20f0072038019e0c005682a413b2e038813c06e03001780a8023c407f83ec1f20e406a02a413f7e8ba21c407c835413a02c0145d00e2027403c018e203f419a0ad04ef5638187102f012e07f83f41ee0e406a027c10007101f00e006002fe203fc1f80f007203801a80cf06002a78816009d02000c205b02800f8054020d6211e02a013c07c03b010007c03200e8003f81fa0d506282e813b55023c05e02780ec06e02000f801381839010007f03901c40c805e028013c07c02f008f030e205f82f012e07f02000f207101f00e005fc507f83901a80d006782ec16e0ad04e8238109ac4ba009804001840bc05a02800dc04001f00a65d0b8033019008003c81c40dc04f02280c32e85c01980c804001e40e206e032013c061a80cf06382d814009f04e826011c084e061780b801e40e206102480e006e030d6217e06a02000fe079032015009e03eaa81c408f0460220050018007c032011d6217e06a02000fe079032015005e01fcba1c50b8021410007903881b809e030e0617e04001fc0dc06402f00f8076037aa808003081540a003c01b8074032011e205e02780f806e029010007c032011,0x1ff61f441eed1e7d1e261da81d371cac1c481be41b9b1b441ab91a3919bc1973188b180b1730163b15d815651529149c141e139412fd128d11f51184110610a20fee0f980f420ea80e010d690cd10c6d0c090ba30b640b270a4c09ce095008d008790806075f06c5062d05930506047903fc037c02fc027c01fc017c00fc007c0000) else (0xec06682f015e0ad042dd02aa07100a004f01c00c003a0190088013880fe07c83801b40ce05782b414009f0427101800ae04e026010007f030814005c020008eb12e8155038809c04c02000fe061028008003a011ba21c407e83e41e80f006002b414009e04e026410007f03080c005e02000f0046bf155038805001800bc03a01900a0044009920b70500274132087e205e01f00c004e82000fe079038818406002f0100078023ac42c008003f818409a02000c80475887101fc0f8078038018009c040018406002000e6b131b174438812e07f03e010007103080c0058020008eb10e204b81f008003f81c40c205001800bc041ac438811d07f03f418008003c81840417403880c004f8060021ac4aa81c408e03800fe07903881b80c202000e80675887102380e003f81e40c202000e8064019ac43880f007002000fe079030814004001daa8110030813c060029010004401955003a011006801b58871025e0fe07e83001000790308083880de06a032413e0990470213880f405e02a4128085f407282f01700b204e8217ab1c0c2e008003e81c40de04f01800a7880ff07c839019e0c005782b413c09d0487101fe0f907282bc15a09f04eff83f01e00ee070030017c0bb05b82c015e0a604f825c077c407f83e41c80ce05782a413e09de203fc1f20e406782bc15209e04c7f83a81c80be05b82bc15408ee203fc1f20e406a033c15e099d6216004001f40e2061024808003fc407c83d019e0af0548274133f20e506b832416fc407e83e41e00cf06482bc13e09de203f41e80f006a033c1700af04f82772f87101fe0f9067833419209de203fc1f20f007203501920c005682a414809f04ee5f0b8032010007d038818406002fe203fc1f20e406f033c193c406f035419e0cd05f027c13b1802c011407002000c80174485c019808003c81c40c804f0186890b0038019808003c81c404001fe203b81c80de068033c19a0c9047013bf41aa0bc05c02c814809de203fc1fa0f807803901c00cf060027c13bac42e008003c81c40da04f02680c3f41aa0cd0648267ab1ac438817807f83f41f00f007703901c00de06683001000790388184071c407f83f41c80d40678277b01780af056829011997438a17007c039410007102780c3880ff06d82bc15a09de203fc1f20f406c82b415209904afc83d81ca0c905c0267880fa07b02f81700af04e8264109c407f83f41ca0af0568276000ff06a033c1760b7057ff839419e0c905f02ec16e0af054f283541780b8059029013bc407f833c1600af0427101fe0fd07282bc13a099,0x1d501d071c7a1bef1b571ab019ae192118d8181917a616ff164b15b1153114e5143e13b1132412b1127211f2118e114410ee106e0fe30f7f0ec10e500ddf0d7c0d180ca50c410c050b940b160ab00a0b0998094108dd0886081307a0072206cc064105ce0592049d044603fd038a034002cf0286021501be016700f700a100570000))) else (if page < 23 then (if page < 22 then (0xc0054027005001cc004e0240038010ce060024009c010c005d0240074010c0057024005c010c004f024003c010cc0600240098010c80600240090010c00540240050010c004c0240030010cc0640300098048c00560240058010c00560260058018c0056027805801ec005602a0058028c0057027805c01ec005702b005c02cc0057027005c01cc005702a005c028c0057026005c018cba1c50b0035410007f03c818409e020d6265d0e283f81a80cc06402000f206102780bc04001fba009c04c02000f206102f0170040008e202000fa079030808003a019eac7032aa07102f20e403c80bc052011d506682f015a09d04d756381955038812e09403900f203e01780a40235543880c004f8070031ac410007d03a01840ac054028013c076020d621c40be047810007d03080f804001f00b003b880ff07203501920bc055028413e09904265f0b003e018a08003f81e40c2054028013c08a020d6265e072030016c08003f81900bc054027808003e0110026b132e98d0aa81c507c039016c09e04202000fe061028013c04001f008eb132f174038a0c0057827c13208404001fc0fa0790308084039ac4cbc1c506a830014009f04e826410007f03e81e40bd7e438a17e06002e816c08003feb132f07141f00e4060027812008003f81840a002f01000475885801f008003d81840bc0500106b107f03f41f00e006a831418009d04001fc0dc061027811407c02000feb10e283901aa0c0057027813808003f81e40c2020bf021010007f03e81e40dc05e01f65d0e285f81f808404001fc0f206e032017807dc407f03901c00c00407101fc0e40700300100061ee07202f81760b705802bc11dac438811f07f03f418008003c818407c020e202c015e0ad04f82775887101f008003f81e40c204d00f8046c008003c81840bc04901000470017c0b704f8270120061010f101fa0e406782bc15a084fd06b035019e0cd05d827f58871010007f03881840a0030017808003a01900a6b10e2058410007f038814006002faaa0ce060013b58871022208003f81840a002000ff030e2044410007f03881840a004f0187101fa0f907a030015c0ad04f027413008003f818406002e0100047880fe078030015809e04c02000c20300160080023c407f03e41800ac04f027413208003080c005c02c0100047880cc06002b815009804802000fe06102800c005c020008f101fa0e4067833415e0ade203f81f20e0066030015e0ad054027813809904001fc0e2061018008003a011,0x1c901c541c181bdc1ba01b641b281aec1ab01a741a3819fc19c019841948190c18d018941858181c17e0176016ac162c15c8154814ff14651419138c12f2126711c010ff10170f490e950e2f0d6e0cfb0c130b6c0afb0a610a1709c0095d08d00886080607a2073f06e8069205eb0578054604d30453037a02d50216015701000000) else (0x3501920b7056828013a09904265e0e2030005c02c008555060024002155438a0d50606002b813809003880c4039c5072830000b9783880c004e00732f0300120010aaa0c80600122aa8300150028aaa0c005700baaa833018004caaa0c004e0072aa830013c01ec004f024009e02f007e603201800ba01d7141980c0054827811201e00c7141980c806002b805dc506603201800a801471419d8dc181978c6a0c0cb80c0e2813b1a830017403acbc0c005d00eae416e02800c6002d81500360146002d813803600e6002d815c0360176002d813c03600f6002e815003a0146002e813003a00c6002e815c03a0176002e813c03a00f64030015004801460027013001c00c60027813801e00e6002a013c02800f6002e813803a00e64030017404801d64030015c04801764030013c04800f6002a013002800c67030015804e01666030015804c01664030015804801667030013004e00c66030013004c00c64030013004800c6002b013802c00e67030015c04e01767030013c04e00f67032018004e02467030013804e00e66030013804c00e64030013804800e67033009c04ccc06002e809803acc06002d8098036cc06002b809802ecc060027809801ecc06002a0098028ce06002a009c028,0xe660e030db70d850d530cfd0ccd0c8e0c5c0c2a0bf80bc60b940b620b300ae70aab0a4709fd09b3099d0985096009480932090008ce089f0863082707eb07af0773073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d301970168012c00f000b40078003c0000)) else (if page < 24 then (0x358974023c0d404f02100bc05402780f804001d0026b132f858018a07903881900c20540278114060020e284401800ae02800c00400110067142f00cc06002d810007f03c81575887102c00f804001840a001f00eeb10e2047823806100f807402dc404001e40c20550280074033ac41f006102d01675887100f206100f8074033d00b705802a4148088d6216007c83d81d00d505c02000c2050010007f5885801f0080030814007602000f80775885801f0080030813404001f008eb132f87102f016007f83f41f00ee072033c180099030812004001fd6216008f03e010006102780f807602000f8047ab1c0c2e008003881b00c806102780c3880ff07d03b819e0b0057827f880ff07d03b819e0af054827f880ff07c833c1800af04f8243880fd07c839419a0af0548243880ff07c03b81c80e0067830015e09ff907b03541920b8054ff833c17c0bb04f8258117c407e83e41ca0cd05802a4121ac438817104001fc0e2064017f88303880c005402600c2028010eb10b003e010007f030817809e04d010728334132091042eb12e8071023c09e04c01f40f20610100047b59ac43880fe06001e40c8061017808003e00ed625d00e2047813c09804001fc0f2061e284b81ca0c005f827c0dc030017803aaa07102380fd072833c15a09f04c808003a011aa8110030813c060029010007402355038811c04f826c10802000e8050023c407283541780a904ceb10b003e010006102e013c04001d008dd00e204001fe0ee06a007b880c004f827012008003e81e40c201900875638184b80c804f01b80c005e02a008eb10e202000fa07903080c005202000c804758974038809e04e0260023c406002b813c09c04c024005dc407a02b4132085d620d7030817408a01d8003f41b60bb0500277f81800ba05b027807fac4ba009804001f40f2061027811404001dd621c507003501800ae04f026010007901f00b804001fee06b834019e0ca05c0280132094047634057027807e037cbe1c507f03e01c80e006a020007c020cbc0c005d02d807e01fee072033c16e0b005782a8109ac423c05402780ec06e02000f8047fc1a80bb05c02dc14009d04c80e806dc507c03801a80cd05d82a414009d04c8213901c00d4062830016c0a004e826412008404001f40f206402f01500a004501f00a403e010d625540bc04780fa07903081780a804f01f00dc04001f0026b10e283fc1c00c005f82bc13c08003e81e40c203e01000475897e423c0c005d02d80a804f010007c01dac42c00f804001f40c2050027811404174038a0ff057827c038018,0x1d6a1cc31c1c1bab1b3a1ac71a6119fd19be1965191c18821802178f16b4161a159a153614d2146e140a138c134312ed12891223120e11b7113710fb106e0fd40f540ed60e3c0dc90d490cff0c7f0c260b9b0b1b0a8e0a3509d10994094808fe08b50828077406f706b8063805ec058905160499040e02e80227016600d900590000) else (0x35887102e00ff07c83d01e00c8060027813807d03881b80c202f01000475887101f00e5060027813802f008eb10e203901800ae04f02735895502c206101f00ec03e01d008eb10be058025c11c05d82000fa071030814007c03c01d80dc06002f010007758871010007d03c81c40c203001780475887101fe0f9066030013c09c01f00bc023d58e0617007202000f207102680c005e011d621c406002b8021ac43880f9066030012007d037008003a010e203fc1f20e405702b413e099e203fc1fa0e4070035019a0c905682a414209f04e0267588710100079038818409e02000e8067ab1c0cc6c1c404f024410007f03881900c202c00e6b131b17443880f805702a01000710308134061ac42c008003c81c40c2058027808003fac4ba01c40b082440c201cd625d00e2027813807f03881900c2010e203fc1fa0e4067833415bc407f839015a0ab04c82135883000c1974aa81c509b03f816c07901f00ec06e01d00d80133014209b04802341097c04001f40f207103580efab1c0c25c07103200ec06e030017807c023fe0e5067833417c0bc05b82bc15a0aad621c407e02000fa079038819006002900f80675887102fa17004001e40e203e01800a4035dc0e406f034019e0c906282dc1600ad0548238109dc0e706f034019e0c905e02c015a0a90470213880f906a82b410bac438817107801fc0fa06eaf05682a413a08be283f81c80c806002c015e0ad0548290132088008f141800b005702b415209d04201fc07e02e00feb132f87141fe0fc07c03b81c80de06a03001600ae05682a413c09d04c021005c02000f803bd01760b705682a4129dc0e406f03501a00cf06282c015e0ad0548264109fa0e406a034018a0b705802b415209104765e062830015c0ad04f02440e203f018807f5887101e0081d6265f0e285f02f014e07f83901800ad04802000fa07902f007402000ebe02000fa074038813403bac4cbe0ff072033c1800b705601e40d2064d6265f0e285f02f00fc07802000f203700ceb132f85c018a08003c81c40dc04f02280c3ab1c0cbf00e405b82b412207903881a40c9d58e0617004001fc0f20720388134060011d625d10e2033018008003e81e4060011d621c407202000fa079038813c060011d621c4097030013c090032013c06002fd621c40b882000fa079038f5638185c01c808003e81e40e206f02780c358830005bb40c90548280132094d4067830017c09f04c0240108061010e0027812004f00780130012004f00f803c009ac42fc12e04001fc0e2064030817809e030017807f58997c2c00d406282000c2054027811404001d,0x1dca1ce21c6f1c161ba31aae1a2e19a1191418d5184817e4173216b2160b157114f11498141813c1136a1345129e125511fe117110f4105a0fcd0f290e920e550dfc0dc00d1b0c830b5a0b110a6d09e309560924083c07e5075806cb063e05b1052404a4042403a4034b02be0299025001d3018a0141009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1596 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9311 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000100000000000000000000000000008211000000000101000000005000000020024002000000000000800100020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9312 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9312 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9312 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9312 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9312 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9312 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9312 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9312 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9312 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9312 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9312 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9312 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9312 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9312 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9312 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9312 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9312 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9312 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9312 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9312 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9312 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9312 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9312 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9312 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 60, refAt (1536+i.val)<9312 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1596) : refAt i<9312 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9312, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1596) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9312, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1596
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77d81e481df609b6077d862781df604ce077d85e681df6184e077d855381df60f92077d81b481df606de077d810881df605ee077d829881df60126077d83b181df617d6077d837781df61602077d858681df609f2077d82a281df61642077d84ac81fca0ddf07970517416560f92059585e681656162a059584da82ce20adf000f02b7c313c0adf0bcd02b7c14c40adf009302b7c309c0adf0c0d02b7c1dec0adf037102b7c0db40adf052b02b7c0f240adf0b5302b7c0e940adf097902b7c13dc0adf05c302b7c16e40adf004d02b7c013c0adf004b02b7c2da40adf04c902b7c2c0c0adf037702b7c262c0adf04f9058f407c606de01f1817b807c6046a01f185e6807c6184e01f18606807c60a6201f183bd807c606e601f181b6807c6189e01f18133807c616ae01f181b0807c6048601f18424807c60faa01f183c0807c615ca01f181ad807c605ae01f181af807c609da01f185aa807c6025601f18518807c6165601f18074807c60b2a01f181c1807c6127601f182b7819d2025702d70095c0bdc02570a710095c07c4025706750095c04ac07f1034783f180d1e10ee0347862780d1e179a0347829880d1e18ce0347804980d1e046a0347861380d1e181a034783bd80d1e06e2034781b680d1e07920347826d80d1e0a560347829480d1e16ae034781b080d1e06ea0347814c80d1e18da034781b480d1e0e9a034783be80d1e070a0347857280d1e08320347830780d1e0fd60347800780d1e06b20347837880d1e12e6034785f380d1e164a034780fd80d1e105a034781a381bbe01ce06ef807581bbe188e06ef8377811f2068f0c0d01a3c131c068f035f01a3c2d54068f036501a3c0db4068f03c901a3c136c068f037501a3c0a64068f0c4f01a3c099c068f0bcd01a3c309c068f0aa701a3c14c4068f077b01a3c263c068f034703ffc18040fff00c503ffc0aec0fff027303ffc036c0fff045f03ffc132c0fff009903ffc2f9415cd034781e480d1e09b6034781ba80d1e189e0347813380d1e179a0347861380d1e154e0347860680d1e0a62034783bd80d1e06e2034781b780d1e06da0347829580d1e074a034784bc80d1e0b7a0347822680d1e0bee0347802e80d1e063a0347813680d1e15c6034784ee80d1e0f32034683bec0f240efb04db03bec2f340efb053103bec313c0efb0c0d03bec1dec0efb0c2703bec319c0efb037503bec31b40efb036903bec1d340efb026703bec2a9c0efb037303bec1f8c0efb02fd03bec21dc0efb009303bec0f440efb036f03bec14ac0efb0b5703bec26ac0efb093303bec18540efb0b0503bec0d6c0efb0c6903bec316c0efb035f03bec03d40efb02db03bec0bcc0efb0b5503bec1ffc0efb077d053ac288c14eb0365053ac14dc14eb0a190265424ce06da093381e4824ce09b6093381ba824ce0532093385e6824ce184e09338606824ce0a62093383bd824ce06e209338295824ce12660a758073829d601d60a758083829d6188e0a758377811f2126703c90499c136c12670bcd0499c14c412670c4f0499c30341267077b0499c309c126703750499c31b4126703690499c26ac126702670499c2a9c126703730499c0bf4126700930499c14ac12670b530499c0d8c12670c690499c2424126706010499c0314126700db0499c1a94126704b90499c09c412670a190499c1de4126701f9039d42426189e090985e6824260a620909804982426181a090983bd8242616d20909837882426001e090981e48242609b6090986138242606ea090986368242606d2090981b88242606da090982958242616a6090981b182426074a090984bc82426009e0909802e8242617c6090984ee824260ef204b883a6c0dcc0e9b07e303a6c0bf40e9b0c6703a6c08d40e9b0bcd03a6c309c0e9b0c0d03a6c14c40e9b077b03a6c0dbc0e9b0c4f03a6c099c0e9b0b5703a6c090c0e9b084903a6c1f540e9b078103a6c2b940e9b074d0484c0b5c121302f50484c2c14121304ed0484c316c1213093b0484c15bc0ce907e3843b81f8e189e07e385e681f8e0a6207e3863381f8e012607e3811a81f8e184e07e381e881f8e06e607e381b881f8e06de07e3860681f8e079207e3826d81f8e0a5607e385ab81f8e06c207e381ae81f8e0fa207e3863981f8e04d207e3848481f8e15c207e3856f81f8e16d607e3856e81f8e175207e3817d81f8e18e207e3817a81f8e17d207e383a481f8e046e07e3849981f8e0fc60a7581b5829d60f920a758108829d606d20a758507829d6147e0b2c8484c09a4121302350484c313c121302670484c0fdc12130b570484c0d841213035d0484c1f4412130bcd0484c14c4121300930484c309c12130c0d0484c1dec121303d10484c0dcc1213036f0484c0f24121304db0484c14ac12130c750484c0bdc121303310484c31ac121303690484c242414eb02ff053ac0dac14eb011b053ac2b9414eb0615053ac2cd414eb0749053ac29d4152b0237054ac2a540ac5011b81b88046e06da011b86238046e023607e28464c2f3411930c270464c0dc411930c4f0464c14c4119305410464c232418ef0b2b063bc2dbc18ef03b304be4213606de084d817b8213607a2084d83a4821360622084d8161821360906084d81708213606e6084d85e682136093a084d8426831de0e3e0c77841c80eea18d70c750635c0cc418d7036f0635c0bdc18d70bcd0635c14c418d703c90635c0a0418d7052b0635c0e6c18d702690635c2d5c18d703610635c0d7418d702350635c313c18d707d10635c303418d707ad0635c084418d70c6b063bc31e418ef0c77063dc142c18f70a0f063dc0e1417550c7985ab831e606c20c7981ae831e6046a0c798627831e60fa20c7985e6831e60a620c798049831e6184e0c798606831e60ef60c7983b1831e606e60c7981b8831e606da0c798295831e607920c798072831e601d60c79807a831e6022a0c798623831e618de0b34863bc2d5c18ef0361063bc0d7418ef0235063bc313c18ef07d1063bc1eb418ef0bcd063bc31dc0a61) (ReplayFast.packedGroup 4 0xcc319c003307e3000cc0d1c003303c9000cc136c00330c4f000cc099c00330bcd000cc309c00330aa7000cc1f2400330369000cc07c40033036f000cc0844003302f7000cc21dc00330531000cc024c00330235000cc30340033077b000cc0dcc00330371000cc0db40033077d000cc061c00330601000cc034c00330507000cc036c003306a7000cc09b4003300c7000cc1654003304d5000cc1bbc00330a91000cc2c04003306f1000cc13e40033087b000cc10ac00330b21000cc1c740033001902bac25640aeb04d102674061e0fc6018786338061e068e018781e48061e09b6018786278061e04ce018785e68061e184e018785538061e0f92018781b48061e03e2018783be8061e028a018780078061e06de018781088061e05ee018783108061e06e60187817e8061e10ee018782988061e01260187811a8061e181a018783bd8061e07a2018781b88061e06da018782958061e06fe018781d28061e12f2018782258061e009e018780878061e04e2018780678061e158a018781bd8061e0472018780c98061e0aea018780d28061e07c2018780c38109a0efb000f03bec0f240efb04db03bec313c0efb026703bec2f340efb0c2703bec2a9c0efb07c903bec0da40efb053103bec024c0efb0c0d03bec1dec0efb037103bec15bc0efb060103bec034c0efb02bd03bec141c0efb00db03bec1a9c0efb026d03bec031c0efb059503bec1df40fff00b303ffc02dc0fff011303ffc1fbc0751))
def a0 : List (Nat × Nat) := [(12,0xd621c40b803901800ae056827805e01f), (141,0x1d58e061c403f81c40c806101800bc03e011), (149,0x3e41920b7050027413208a), (248,0xd621c407c830013c09d03e80bc042011), (419,0x35887101f00e406002b813c02f), (695,0x35887102e00f9066030013a07d03200bc03e011), (887,0x7101fe0f9072035019e0c9), (934,0x35887101fa0f806002b813c021), (1009,0xd621c406002b813c09c), (1062,0xe203e41d80e506603141800bc05702b4138090), (1124,0x6b10e205802380c806002780fe0640100074028011), (1156,0x1ac438817007f83e01980c0056819009803e017808003e011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3730026c0bf4009b036f0026c2864009b07790026c07e4009b0c2f0026c1cec009b0adb0026c09c40da9001981e48006609b6001981ba80066189e0019813380066179a0019861380066154e001980078006615c200198424800660a620019863380066012600198606800660ef6001981b98006606e2001981b78006606da0019813d8006612be0019860a800660572001982198006604e60019858c80066125e001984468006604ca0019812d800661162001982d680066020a0019835e8135a001f07e30007c21dc001f0c670007c08d4001f0c0d0007c2f34001f05310007c1dec001f03710007c0db4001f0c4f0007c0f24001f04db0007c14ac001f0b570007c0d84001f00190007c09a4001f000f0026c0134009f03850027c2b94009f04190027c1f54009f011b0027c311c009f036b0027c03ac009f07c90027c013c06d1004d81988013606de004d817b8013604d2004d81b98013605fa004d811a80136179a004d861380136181a004d8298801360ef6004d81e88013606e2004d81b680136189e004d81e48013609b6004d8295801360a52004d82938013616ae004d81b08013606ba004d8170801360e92004d847880136046e004d835f80136009a005d80718017601d2005d807580176179e005d86238017612f2005d81b5801760c2a005d85b2801760ac6005d847180176103a005d810880176052e005d81da801760002005d81c1801761656005d82238017604be08528026c0f44009b036f0026c0bdc009b03730026c0bf4009b02e10026c2814009b03310026c2944009b0bcd0026c14c4009b03c90026c0a04009b052b0026c0e6c009b0c4f0026c024c009b0c270026c3034009b077b0026c136c009b044d0026c112c009b026d0026c09c4009b041f0026c0f14009b004d002ec0da400bb09ab002ec27b400bb0305002ec28ec0f19004d862780136046a004d81988013605c2004d8478801360d7e004d85e6801360a62004d81e4801360502004d8295801360736004d804980136184e004d8606801360ef6004d827b801360b72004d802680176160a005d828582caa009b036f0026c3034009b0bcd0026c14c4009b077b0026c0f24009b02810026c14ac009b039b0026c309c009b0c4f0026c024c009b044d0026c09b4009b03310026c1eb4009b07870026c097c009b05b90026c0bdc009b03730026c0bf4009b03d10026c1d24009b02370026c0b84009b08f10026c09a4009b03710026c0db4009b0c470026c15bc009b004d002ec142c00bb0587058e4003e179a000f82988003e0792000f81408003e0a56000f800c8003e0736000f81348003e10ee000f86278003e18ce000f80498003e184e000f86068003e0ef6000f81b88003e06da000f826d8003e16ae000f81b08003e06ea000f86368003e06d2000f81998003e0e9a000f80878003e070a000f85728003e0fd6000f800780176188e005d8378801761786005d80758017600ba09dc8087c0f24021f04db0087c2f34021f05310087c313c021f0c0d0087c1dec021f0c270087c319c021f03750087c31b4021f03690087c1d34021f036d0087c0a64021f02810087c14ac021f00190087c0e6c021f02690087c1f8c021f08770087c0dc4021f0b570087c26ac021f010f00c3c048c030f00eb00c3c041c030f099b00c3c311c030f09fd00c3c1854030f0c5b05824043e0792010f826d8043e06ea010f86278043e179a010f82988043e0126010f86138043e181a010f83bd8043e0a56010f82268043e0fda010f81d18043e160a010f84848043e0236036a800cc1f8c00330877000cc319c00330235000cc2f3400330c27000cc303400330531000cc1dec00330371000cc0db400330c4f000cc099c003303c9000cc136c0033052b000cc2a9c00330347000cc1f2400330369000cc07c4003300190087c2b94021f04190087c003c021f010f00c3c039c030f00eb00c3c0454030f0c4700c3c1fbc0751010f86068043e15ca010f85e68043e184e010f82988043e0792010f826d8043e189e010f81338043e154e010f83e48043e06d2010f80498043e0ef6010f85ab8043e06c2010f81c28043e0fd6010f83788043e147e010f85918043e06de010f81088043e05ee010f80278043e0c02010f80698043e01b6010f83538043e164e010f81368043e09aa06ee8027c3034009f0ae50027c2f34009f0c270027c14c4009f0c4f0027c024c009f077b0027c2d5c009f03610027c0e14009f07eb0027c1bc4009f0a3f0027c2c8c009f000f0027c0dc4009f036d0027c14ac009f03c90027c0e94009f0c470027c170c009f004f0087c043c030f0ae300c3c2b14030f048d03904006607920019826d80066189e0019813380066179a0019861380066154e001981a3800660f92001981b4800660fc60019843b8006618ce0019811a80066181a00198298800660ef6001981b98006606e2001981b6800660a560019800c8061e16ca018780c3815d601d205758075815d6022a0575845f815d61666057584da815d6162e05758609815d613660575802c80ea2030f061500c3c0d6c030f035f00c3c2d54030f03c900c3c136c030f0c4f00c3c099c030f0bcd00c3c309c030f0aa700c3c1f24030f036900c3c0dbc030f021100c3c0bdc030f053100c3c024c030f0c0d00c3c1dec030f0a3100c3c061c0aeb060102bac034c0aeb00db02bac1a9c0aeb0b1702bac09b40aeb04d503774061e06e60187817e8061e189e018785e68061e0a62018780498061e184e018786068061e0ef6018782958061e0792018781bf8061e074a018782258061e09ee018782e18061e04e2018780678061e160a018785998061e06f6018780a28061e05b6018780c980f8200330c67000cc1f8c00330347000cc0f24003304db000cc313c00330267000cc2f3400330c27000cc2a9c003307c9000cc0da4003301f1000cc303400330531000cc1dec00330371000cc0db40033052b000cc003c0033001900c3c039c030f00eb00c3c0454030f0c4700c3c1fbc0751) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1981e48006609b6001982988006606ea0019800c8013606d2004d84d580136144e004d807a80136001e004d86068013615be004d83f1801360792004d826d801360032004d81b4801361356004d85838013606ea004d862780136179a004d82988013618ce004d804980136184e004d83bd801360a56004d80268013e1632004f850f8274a009b07e30026c003c009b0b6b0026c2b84009b0c4f0026c2f34009b05310026c319c009b00930026c2124009b0c270026c099c009b03c90026c136c009b03750026c12fc009b0b550026c0d94009b0c0d0026c2b7c009b00190026c0da4009b09ab0026c289c009b00af0026c02cc009b077b0026c02b4009b098b0026c2b64009b02d70026c2a9c009b) (ReplayFast.packedGroup 2 0x26c024c009b052b0026c0f24009b00a10026c035c009b04f70026c21e4009b073d0026c14bc009b05230026c241c009b02b70026c044c009b01110026c1fcc009b05c5023540066001e0019825f8006616aa001981b280066189e00198570800661092001986068006615be001983f180066179a001986138006604ce))))
def a1 : List (Nat × Nat) := [(7,0xd621c406002b813c02f), (12,0x1ac43880f8072030015c09e), (38,0x6b10b802000fa071032018409a03b018008003e011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7630087c0dcc021f036f0087c14ac021f0a1b0087c2734021f00fd0087c0e2c021f02170087c1474021f02370087c0a24021f08bd0087c08b4021f0c2f0087c2c84021f06b70087c0cd41171002b814c800ae0126002b804b800ae131e002b807e800ae020a002b81c5800ae09ce002b801581182020702730081c313c020702670081c2f3402070c270081c2a9c0207036d0081c0f24020704db0081c0dd4020702990081c003c020706230081c14c402070c670081c024c020703730081c0dbc0207052b0081c2b3c0207097b0081c276c020700b50081c09940d2d00c381e48030e09b600c385e68030e0a6200c386278030e181a00c383bd8030e184e00c386338030e18da00c381b48030e041a00c381338030e154e00c386298030e06de00c3811a8030e001e00c383118030e153600c381b98030e05fe00c383588030e012600c381b88030e0a5600c381d28030e104a00c382268030e0bee00c381368030e0fda00c380618040e04de010380248040e0b7a0103810b8040e003a0103816d8040e05e6010383e38040e0f32010383618040e084a0103833d8040e045a010383678040e0dbe010383a882c52003b0c4f000ec099c003b0bcd000ec309c003b0aa7000ec314c003b0373000ec0bfc003b0623000ec0dbc003b0531000ec14a4003b0b57000ec0d84003b0aff000ec0e0c003b0b39000ec2c04003b060f000ec317c003b03c3000ec1f04003b0509000ec2874003b0c5105614006607920019829580066179a0019829880066181a001983bd80066184e001986338006609b6001981ba8006618d2001986278006604ce001985538006618da001981b48006606da0019814c80066001e00198311800660126001983bf800660ec6001981b98006606de001985a98006606c6001982648006616d2001981b2800660032001d8300800760576001d83128007604e6001d806d800760972001d80ff800760ef2001d84ed800760206001d8567800760716001d83b480076046e0c2e800cc0f240033052b000cc2f3400330531000cc30340033077b000cc309c00330c67000cc31a4003304c9000cc0d9400330b55000cc0d7c003304db000cc313c00330c6d000cc0da400330373000cc099c00330aa7000cc0874003302ff000cc003c00330623000cc024c003303d1000cc0dbc003303a5000cc20940033044d000cc112c003305f7000cc2bac0033026d000cc1fb4003300c3000cc09c4003304c5000cc09bc003305bd000cc0b6c003302f3000cc1f1c00330217000cc123c00330751000cc1b0c0033012d000cc18240359000f86278003e179a000f82988003e18ce000f80498003e184e000f86068003e0ef6000f81e88003e06e6000f81b78003e06da000f81e48003e09b6000f85ab8003e10ee000f83f18003e05fa000f80078006615c20019856f80066070e001984248006606b60019800c8007605c2001d800e8043e05ee010f81988043e0e92010f84788043e046e010f856c8043e0e42010f82d48043e00ba010f81b48043e0f92010f854580daa00bb0849002ec024c00bb0371002ec134400bb04d7002ec256400bb00af03f440076179a001d8613800760792001d826d800760a62001d81ba8007600ba001d81b4800761822001c802ec303400bb000f002ec2b7c00bb0019002ec0b8400bb04bf002ec2d5400bb0365002ec313c00bb0ae1002ec212400bb0b6b002ec1f8c00bb0c67002ec2f3400bb0c27002ec099c00bb0531002ec0ccc00bb09ab002ec23c400bb0a27002ec2b6400bb00af002ec02cc00bb0105002ec1b5c0b55001d81e48007609b6001d81ba800760032001d813480076189e001d80078007615c2001d842480076181a001d856f8007606e6001d83f18007605fa001d863380076179a001d8613800760a62001d83bd8007606e2001d8133800760a56001d813d8007612be001d830180076009a001d82198007604e6001d81cf800760c42001d8583800761632001d80a280076092a001d80d3800760352001d856681dba0033000f000cc12fc00330b55000cc313c00330ae1000cc212400330b6b000cc303400330adf000cc1f8c00330bcd000cc14c400330c67000cc024c00330c27000cc1dec00330763000cc0dcc00330371000cc0dbc00330267000cc0f24003304db000cc2a9c00330019000ec1f24003b0369000ec007400bb00e3002ec039c00bb00e1002ec03d400bb0115002ec262c00bb0a3f002ec2b6400bb0b2d002ec0b5c00bb057d002ec2b6c00bb096f002ec08c400bb004f002ec2c1c00bb080d002ec28d400bb04fd002ec2c6400bb09bd002ec004400bb022d02a64013e01ae004f82cc8013e0a36004f82578135a003b03c9000ec136c003b0c4f000ec099c003b0bcd000ec309c003b0aa7000ec0064003b07c9000ec0da4003b036f000ec0844003b02f7000ec2d5c003b000f000ec0e1c003b035b000ec2b84003b0849000ec1f8c003b0877000ec14c4003b0c67000ec024c003b0c0d000ec1dec003b0371000ec0db4003b004f000ec034c003b0507000ec1a94003b0b2d000ec09b4003b00c7000ec1354003b0adb000ec1bbc003b04f9000ec2c64003b0ad9000ec1c84003b00a9000ec1624003b0725000ec1344003b0997000ec02cc003b001d040a4013e0792004f826d8013e189e004f81338013e179a004f86138013e154e004f800c8013e0f92004f81b48013e001e004f825f8013e16aa004f85708013e1092004f86068013e15be004f83f18013e18ce004f82988013e0ef6004f81b98013e06e2004f82958013e06fe004f80268013e160e004f80a28013e009e005d81cf801761632005d84da80176146a005d82b98017615b6005d85968017606f6005d806680176055e06a48027c3034009f000f0027c2b7c009f03730027c1f8c009f02fd0027c313c009f0bcd0027c14c4009f0c670027c024c009f0c270027c1dec009f052b0027c0f24009f044b0027c170c009f02710027c033c009f0adb0027c0dec009f02db0027c064c07c1) (ReplayFast.packedGroup 3 0xc383118030e153600c381e48030e09b600c385e68030e0a6200c386068030e0ef600c386138030e06ea00c386368030e06d200c381b98030e04ce00c385538030e043a00c3817f8030e012600c383bf8030e0ec600c381b68030e003200c386298030e0186010f83008043e0576010f83128043e04e6010f806d8043e1626010f85488043e0206010f85808043e0056010f858a8043e021e011183ca80446066a011180fb81daa021f03c90087c136c021f0bcd0087c14c4021f0c4f0087c3034021f077b0087c309c021f0c670087c0dd4021f0c6d0087c0da4021f020d0087c1f1c021f02670087c2a9c021f0c530087c2a44021f036d0087c0a64021f000f0087c188c021f00930087c1dfc021f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35f0087c2d54021f0c4f0087c099c021f0bcd0087c309c021f0aa70087c1ac4021f05310087c024c021f077b0087c0dc4021f036f0087c14ac021f03c90087c0e94021f044d0087c17dc021f026d0087c1fb4021f0c210087c2b8c021f026f0087c0124021f0b270087c24f4021f022d036f4030e06de00c386338030e046a00c386278030e001e) (ReplayFast.packedGroup 0 0x21f0c0d0087c131c021f))))
def a2 : List (Nat × Nat) := [(7,0x6b10e2030015c09e), (12,0xd621c40b803e01c80cc06002b815a02f), (14,0xd621c407e839019a0c005682a013e09c03c8120050020), (21,0xe065540b802000f2074038818409203c01b80c806002f012008003a011), (39,0x1ac42f816004001f40e206102680f0076020), (46,0x358871010007d03881840ac03e00f806402c011), (97,0xd621c40b803e01c80c005702b413802f), (129,0x6b12aa07101f00e406002b80e806f01780a404001d), (135,0x35887102e00e406002c015807903200bc040011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x970015c2694005702490015c0f7c005703e10015c109c005702310015c30bc005706450015c1d1c005702c10015c2cdc00570a5505874006607920019826d80066179a0019829880066189e00198606800660ef6001986138006618ce001986368006606d2001981b98006605fe001981998006604120019839d8006605c200198140800660a56001981cd8006604d20019818c80066001e001983118006601260019811a8006606e2001981b78006604ce0019841280066089a001982fb8006604da001983f680066083e001981d180066061a001983ca800660032002b80f9800ae0382002b80dc800ae03be002b80ec800ae03b6002b859c800ae092a002b83d5800ae185e002b80d3800ae0322002b80158030e0f1a00c381db8030e090600c380ae8030e0cea00c3810c81dca005707950015c0dcc0057036f0015c120400570a970015c1db40057067f0015c0794005704350015c072413f5001981b98006605fe001981998006604120019839d80066061a0019818d8006606de001985818006615d60019861780066118e001980de8120a000303730000c0f24000304db0000c2f34000305310000c313c00030c0d0000c1dec00030c270000c319c000303750000c31b4000303690000c0bfc0003000f0000c188c000303d10000c0db4000302670000c2d5c000303610000c2a9c0003021d0000c0064000300eb0000c0004005703850015c00ac018706130061c058c01870a210061c06b401870b270061c09241365002b8633800ae046a002b8627800ae181a002b85ab800ae06c2002b8000800ae070a002b83ea800ae0fd6002b800c800ae020e002b807a800ae01d6002b8070800ae01ca002b8133800ae179a002b8613800ae154e002b81b6800ae0792002b826d800ae06ea002b814c800ae001e002b8311800ae0a62002b8049800ae0ef6002b81b9800ae06de002b8295800ae0a3a002b834b800ae04ca002b800e800ae018a002b815d800ae103e002b84ed800ae0a6e002b83c982c9a003b0c67000ec08d4003b0c4f000ec3034003b0b57000ec0d84003b0385000ec1f54003b07eb000ec003c003b0bcd000ec14c4003b077b000ec0dc4003b036f000ec0db4003b052b000ec0f24003b03a5000ec25e4003b085b000ec002c003b000d000ec1384003b0b27000ec1404003b03af000ec0a2c003b0ae7000ec2ee411b50001800c80006020e000180758000601c2000180718000607920001826d80006179a0001829880006189e00018606800060ef6000186138000618ce000181ba8000618da000181b48000606e60001813380006154e0001810e8000605fe00018007800060c46000180498000607a2000181b78000606da000185a98000606c60001800e8000611ee000180b1800061442000184d580006035a00018124800060322000184d98000612a20001859080006097200018548800060486000182d58000609e60001800081382003b0019000ec041c003b00f5000ec03ac003b0c4f000ec099c003b0bcd000ec309c003b0aa7000ec1ac4003b036d000ec0f24003b04db000ec0dd4003b0299000ec003c003b0623000ec14c4003b0c67000ec024c003b0235000ec3034003b077b000ec0dcc003b0371000ec0dbc003b052b000ec2a6c003b001d0015c25fc005702bb0015c11f4005700570015c2344005704670015c09cc005709db0015c0994005701ff0015c22941625001d81b78007618ce001d811a80076189e001d8007800760c46001d854d800760032001d807a8007601d6001d80748007601c2001d813380076179a001d861380076154e001d81b9800760792001d826d800760a62001d8606800760ef6001d81ba8007618da001d81b48007605fe001d8358800760126001d81e8800760a56001d85a9800760466001d8009800760016001d8006800760056001d8629800761626001d8265800761522001d834b800761182001d81bb800761596001d81d7800760fce001d813280076003a00c3836c8030e164200c385a58030e05b600c381d38318200570c670015c004c005702330015c0064005700e50015c1d8c00570c4f0015c2d4c005703630015c00ac01870b130061c12e401870a910061c250c0187028b0270400ae0032002b8083800ae01d6002b81e4800ae09b6002b85e6800ae0a62002b8627800ae181a002b83bd800ae184e002b8633800ae06ea002b8636800ae06d2002b81b9800ae04ce002b8553800ae043a002b817f800ae0d62002b81b6800ae0532002b8007800ae0c46002b811a800ae07a2002b81b7800ae0a56002b83c9800ae03fe002b83bc800ae139a002b810b800ae0346002b80cf800ae1352002b83de800ae08e2002b81f9800ae101e002b8208800ae1896002b8187800ae0f6e002b86178109a00330c4f000cc099c00330bcd000cc309c00330aa7000cc0f24003304db000cc14c400330c0d000cc1dec00330c67000cc0dd400330c6d000cc0da40033000f000cc024c00330235000cc2d5c00330361000cc00ac00330a21000cc0064018703850061c106401870b270061c1f540187010f0061c036c0c01001980158006607920019826d80066179a0019829880066189e00198606800660ef6001986138006618ce001981ba8006618da001981b480066135600188015c0f240057052b0015c2f34005705310015c30340057077b0015c309c00570c670015c136c005703750015c31a400570c4f0015c099c00570aa70015c0dcc00570c6d0015c0da4005702ff0015c0db4005702990015c003c005706230015c024c005702350015c1dfc005707630015c0f440057036f0015c2d5c005703610015c2a6c005700c30015c0e1400570b1b0015c106400570b250015c1fac0057010f0015c1804005702bb0015c1894005702730015c036c005701030015c00ac02230b270088c2b8c02230b230088c07fc022302f30088c07a402230a1b0088c273402230a250088c0e2c022302190088c19fc022302370088c2a5c022305cf0088c0cd405e1) (ReplayFast.packedGroup 3 0x19829880066189e00198606800660ef6001986138006618ce001981ba8006618da001981b480066001e001983118006601260019811a8006606de0019854d800660032002b81b5800ae14ae0a66800cc0dbc00330c67000cc08d400330c4f000cc003c00330623000cc2a6c00330001000cc0f24003304db000cc2f3400330531000cc30340033077b000cc309c00330375000cc31b400330369000cc0824003302e1000cc0ccc00330269000cc0dcc003302ff000cc1ac400330093000cc0dc40033036d000cc2d5c00330361000cc0d740033073b000cc098c003300190015c0394005700eb0015c03bc005700f50015c25e40057033d0015c1184005702330015c0994005700990015c2fc40057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19829580066003200c3847b8030e135600c380158030e06d600c385e78030e12ae00c3860c8030e14de00c3801c82c7a005703730015c058c005702090015c0ccc005703190015c0bfc005706230015c0f4400570bcd0015c08740057073b0015c27f4005701ad0015c109c005701910015c1edc0057016f04a84006607920019826d80066179a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19829880066189e00198606800660ef6001986138006618ce001981ba8006618da001981b480066001e001983118006604820019804980066046a001981b7800660bfe) (ReplayFast.packedGroup 0 0x660002001981348006607920019826d80066179a))))))
def a3 : List (Nat × Nat) := [(0,0x1ac43880f8072030015c02f), (12,0x1ac43880f806002b815a02f), (14,0x358871025c11c07f830015c0ac03200bc03a009), (21,0x3880ff07e83941800ae056827c13a090)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadf000cc0064008b02690022c0114018700c30081c26ac0207002b0081c2c1c0207036b0081c1f4c0207005f0081c25dc183100c385ab8030e000200c381c38030e06b600c380078030e048200c380228030e135a00c386068030e15be00c3800c8030e05c200c386338030e046a00c386278030e0faa00c381b98030e05f600c381e48030e09b600c381ba8030e179a00c386138030e0a6200c383bd8030e07a200c381b78030e04ce00c381b48030e0e8600c382198030e12be00c385d68030e04e600c3856d8030e176600c3817982812008b00190022c319c008b02350022c313c008b0b570022c0004008b03870022c0d6c008b07d50022c0dcc008b0c0d0022c2b7c008b02fb0022c2dac008b03c90022c136c008b03750022c003c008b0bcd0022c14c4008b00930022c309c008b02670022c184c008b0a5d0022c0dac008b00450061c0ccc018702090061c1cec018702630061c030c020700e50081c03d402070bb50081c118402070b190081c026402070bbd056c4030e16ae00c380008030e070e00c381ad8030e0c2600c380228030e003200c381348030e063600c3818c8030e097e00c385aa8030e06ca00c381e48030e09b600c381ba8030e189e00c385e68030e0a6200c386338030e012600c386138030e181a00c383bd8030e050200c382958030e01860103858c8040e0a7a010385148040e0e26010382fb8040e165a010382b582b6a01870b570061c0004018703870061c0d6c018706130061c0114018703730061c303401870adf0061c0bec018700190061c0824018703c90061c136c01870bcd0061c309c01870c4f0061c14c401870c670061c024c018703750061c08d4018707d50061c099c01870a5d0061c0dac018703330061c1cec0187021d0061c0b840187000f0061c188c0187077b0061c0dbc018701ff0061c030c020701f70081c2a5c020702190081c055c020704130081c2f4c020702730081c1134020707130081c17dc0207026d0081c2cb402070adb0081c23ac083d00c385ab8030e070e00c381ad8030e0c2600c383b18030e06e600c381b78030e04ce00c385838030e001200c384b88030e15b200c3842f8030e174e00c382048030e02ce08da8022c0f24008b04db0022c2f34008b0c270022c313c008b05310022c319c008b00930022c0dd4008b02350022c2d5c008b00010022c0e1c008b035b0022c1f54008b02670022c2974008b036b0022c0064008b0c0d0022c2b7c008b000f0022c0904008b03690022c10cc008b095f0022c2b44008b02730022c2b64008b085f05d94006618ce0019811a80066189e001985ab800660002001981c38006606b6001983ea8006616d6001986068006615be001981e48006609b6001981ba80066001e0019812080066179a0019829880066012600198613800660ef600198133800660a5600198553800660032004580228030e144200c384d58030e135a00c3858c8030e160e00c382788030e01c200c3850f8274a008b00190022c319c008b02350022c313c008b0b570022c0004008b03870022c0d6c008b07d50022c3034008b0adf0022c0f24008b04db0022c0dd4008b000f0022c2f34008b05310022c024c008b0c270022c184c008b00c30022c2c64008b00450081c03d4020706970081c2ed40207009f029b40116001e004583118011606de0045800080116179a0045829880116189e004586138011616ae004581c38011606b6004583098011618ce0045811a801160faa004581e48011609b6004581ba801160126004586068011615be0045800c8011601860045858c8011618be0045856c801160f820045817a8011604ce004585538011606e60045817d8011616d6004581b6801160532004583bd8011607a2004582958011613a60045850f80116160e00458081801160552004583008011605760045813980116008a010f856d8043e05b6010f81d38043e0f2a010f86308043e13b6010f85968043e01fa05028022c2eec008b00450087c03f411dd010386278040e179a010382988040e18ce010380498040e07920103826d8040e06ea010386068040e0ef6010386138040e0002010380078040e15be0103800c8040e01860103858c8040e11c2010385ab8040e070e010381ad8040e0c260103811a8040e0faa0103862f8040e15b2010381338040e154e010382958040e073e010382de8040e0e26010382fb8040e063a010385968040e118e0ada8061c2d5c018703870061c0d6c018706130061c099c01870aa70061c0dcc0187021d0061c0bec018706230061c08d4018707630061c0dbc01870bcd0061c1e4c01870c530061c07fc018707790061c2c1c018709cd0061c0024018702170061c25c40187078b0061c1ef401870ad90061c064c0187041d0061c2e9c018708370061c1eac018703e10061c0b6c084d001986278006604ce001985e680066184e00198553800660002001981e48006609b6001981ba80066001e0019863380066181a00198298800660ef6001981b48006608660019860a8006610ba0b188000c0db4000303c90000c136c000303750000c0a6400030c670000c08d400030bcd0000c309c00030c0d0000c14c40003077b0000c0dc400030c4f0000c099c00030b570000c0d84000306b10000c000400330269000cc0064018703850061c1fac018707d50061c030c020700e50081c038c020701230081c0384020700eb0081c041c020709790081c040c021f07f90087c004c021f06130087c23b4164d010386338040e046a010386278040e181a010385ab8040e06c2010381c28040e0faa010383f58040e179a010382988040e0126010386138040e0ef6010381338040e07920103826d8040e14ba010381b58040e003a051c8061c2f34018705310061c0f24018702810061c14ac0187039b0061c09a4018704db0061c313c01870c0d0061c1dec01870c270061c31b4018703690061c024c018708250061c1134018705f70061c2c8c018707ed0061c2b8c0187056b0061c0e8c1649) (ReplayFast.packedGroup 3 0xc381188030e0f5600c381f08030e05b604268022c313c008b0bcd0022c14c4008b00930022c3034008b077b0022c14a4008b04cb0022c2c84008b0b130022c2a44008b03650022c0a24008b0b550022c0d7c008b035b0022c183c008b03590022c29cc008b02830022c0a14008b00070022c1f9c008b002f02394006606e60019817d800660f92001983118006606e2001985e6800660f26001980ff800660eda001983dd800660cc60019816f8006618760019818e800660352001984d880066084e04b48000c003c00030c670000c08d400030bcd0000c309c00030c0d0000c14c40003077b0000c0dc40003036d0000c313c000303c90000c136c000305ff0000c14ac000303750000c00040033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b82988012e01b6004b81b98012e05f6004b81e48012e09b6004b80008012e189e004b81338012e184e004b85538012e0f92004b81b48012e0126004b811a8012e181a004b83bd8012e06e2004b81b68012e0a56004b81a18012e0c02004b84bf8012e04e2004b80678012e0a42004b81bf8012e009600c381358030e06f600c382248030e0326) (ReplayFast.packedGroup 0 0x12e18ce004b80098012e179a))))
def a4 : List (Nat × Nat) := [(0,0x6b10e203e01800ae), (12,0x7101fe0f9072033c1800ae056828013e090), (34,0x1ac43880ce060027013007d02700bc040011), (37,0xd621c40b803901800ae056813c05e020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb130067c1b8c019f03af0067c0e0c019f076d0067c080c019f07070067c28440869004581988011605ee00458226801160896004581368011604e2004583c380116083e00458303801160586004582418011602be07c0801fc1ac4007f0001001fc003c007f0623001fc319c007f0235001fc2f34007f0c27001fc3034007f0531001fc1dec007f0763001fc0dcc007f0371001fc0db4007f0c4f001fc099c007f03c9001fc136c007f052b001fc2d5c007f0361001fc2a9c007f07c9001fc0da4007f003f0022c0114019f03850067c1fac019f07d50067c033c01df00e90077c03ac01df00f50077c045401df00590077c22fc01df004f0077c2c9c01df0ae30077c2c9401df01ff0077c28b4134d00cf86068033e008a00cf82638033e06be00cf85aa8033e06e600cf80078033e007e00cf80b18033e05fa00cf81e48033e09b600cf80008033e189e00cf81338033e179a00cf86138033e154e00cf83e48033e06d200cf81b78033e042200cf817b8033e0c4600cf82988033e18ce00cf80498033e0ef600cf81e88033e0a5600cf85188033e04aa00cf80618033e164e00cf806d8033e113a00cf81a18033e0c0200cf82e18033e164a00cf84068033e019e00ef81bf803be15c600ef84ea803be136200ef81bd803be0d8600ef833a803be032e01ac8022c0dcc008b000f0022c00fc008b01630022c0dbc008b06230022c23dc008b02fd0022c0f24008b04db0022c0004008b0c4f0022c099c008b0bcd0022c309c008b0aa70022c1f24008b03690022c1ac4008b05310022c319c008b00930022c3034008b077b0022c1d8c008b03d10022c0dc4008b036d0022c14ac008b0b530022c0d8c008b00450077c038c01df00e90077c03ac01df00ef0081c03d4020701150081c012c020701030087c013c021f00590087c2c84021f04b90087c043c02230acd0088c0b6c022309b10088c28cc022301ad0088c2c54022302490088c26940ecd0059808a8016601d60059806d801660026005983a08016612fe0059802c80ea2021f06b10087c3034021f0bcd0087c14c4021f077b0087c0dc4021f052b0087c0f24021f0a910087c22fc1601010380228040e01d6010380748040e06e60103801f8040e05fa0103811f8040e06de010380008040e189e010381338040e179a010386138040e154e010381088040e0d62010380078040e18ce0103811a8040e181a010382988040e0ef6010381b88040e0a56010381e48040e16ae010381b08040e0486010383ea8040e0072010382758040e15920103845f8040e135e010381c18040e1362075c8025c0dcc0097000f0025c058c009702fd0025c0f24009704db0025c000400970c4f0025c099c00970bcd0025c309c00970aa70025c1f24009703690025c188c00970c670025c08d4009703710025c0dbc009705310025c14ac009707930025c26d4009701ff0025c109c009707bb0025c198c0097031d0025c09ac009701a90025c148c009704b50025c098c009702ed0025c0b7c00970759039440116007e004581e48011609b60045800080116189e0045813380116179a0045861380116154e004583e48011606d2004581b78011604220045817b80116001e004582988011618ce0045804980116181a004583bd801160a56004580228012e0206004b80258043e021e011181d28044601a601118283804460d4e0111858a8044604da011180638044609aa011185808044605b60a328087c0dcc021f000f0087c058c021f02fd0087c0f24021f04db0087c0004021f0c4f0087c099c021f0bcd0087c309c021f0aa70087c1f24021f03690087c14c4021f0c670087c024c021f0c0d0087c1dec021f052b0087c2d4c021f03630087c13dc021f05b90087c170c021f04b90087c2c54021f0b010087c2b34021f02db05194040e008a010381b78040e001e010383118040e007e0103847b8040e07920103826d8040e0002010386278040e04ce010385e68040e184e010385538040e0f92010381b48040e0a62010386338040e01260103811a8040e181a010383bd8040e0a56010385ab8040e06c2010383ea8040e0072010381ad8040e1642010381af8040e01b60103844e8040e16aa010382dc8040e0b86010385188040e101a010381c18040e05b60a328022c00fc008b03c90022c136c008b00010022c313c008b02670022c2f34008b0c270022c2a9c008b07c90022c0da4008b000f0022c14c4008b0c670022c024c008b0c0d0022c1dec008b052b0022c26d4008b01ff0022c030c008b07bb0022c28c4008b026b0022c2d54008b05210022c0d7c008b06a70022c112c008b04c50022c031c0749003f81e4800fe09b6003f8000800fe189e003f8133800fe179a003f8613800fe154e003f83e4800fe06d2003f8358800fe001e003f8311800fe0a62003f8633800fe0126003f811a800fe181a003f83bd800fe0ec6003f81b9800fe06e2003f81b7800fe06da003f854d800fe008a003f858d800fe007e010380728040e01d60103807a8040e022a0c6e801fc3034007f0045001fc131c007f035f001fc2d54007f0b57001fc0d84007f0385001fc1fac007f0b1b001fc2f34007f0c67001fc08d4007f0419001fc0dbc007f0c4f001fc003c007f0623001fc2a6c007f03c9001fc136c007f0001001fc099c007f0c27001fc2a9c007f07c9001fc0da4007f06b1001fc14c4007f0093001fc1dec007f0371001fc0db4007f052b001fc28c4007f00c3001fc2c9c007f00db001fc004c007f0343001fc170c007f0521001fc2b8c007f003f0081c1234020705390081c16bc15cd00c380ff828ba008b036f0022c319c008b02350022c313c008b000f0022c188c008b0a9b0022c0f24008b04db0022c0004008b02670022c2f34008b0c270022c2a9c008b07c90022c0da4008b0c0d0022c14c4008b077b0022c0dcc008b03710022c0db4008b0c630022c10d4008b00190022c0114018700db0061c004c0187004b0061c03ac018701150061c1d04018709790061c01640751) (ReplayFast.packedGroup 3 0xd813680036083e000d8426800360622000d8161800360906000d846580036084e000d83aa800360f56000d80d48003603be076a8005c00fc0017036f0005c0004001702f70005c0f44001703730005c0bec001707490005c0b8400170c670005c08d400170c4f0005c003c001706230005c2a6c001703310005c2f34001705310005c0f24001702810005c14ac0017039b0005c09a4001706b10005c024c00170c270005c30340017077b0005c1d8c001703710005c0db4001702670005c136c00170b570005c0d84001707c90005c0844001703690005c0114001700e50005c03a4001700eb0005c03d4001701150005c0164001709790005c31bc0017000b0006c0034019f0b670067c184c019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb83118002e1536000b80008002e007e000b81988002e179a000b82988002e0792000b81408002e0a56000b81cd8002e04d2000b818d8002e0632000b817b8002e0126000b86138002e181a000b83bd8002e07a2000b81b98002e06e2000b826d8002e05f6000b81708002e0e92000b80058003606d6000d835980036179e000d810480036089a) (ReplayFast.packedGroup 0 0x2e06de000b86338002e046a000b86278002e001e))))
def a5 : List (Nat × Nat) := [(5,0x1ac43880c005702b413802f), (31,0xd621c4072030015c02f), (34,0x2e00ff07c83941800be05e02dc1640a404f827012a08003881b80a0030), (37,0x6b10e205f01c80cf06002b815a09d), (44,0x75638185c417608003e81c409e03b01b80c005e011), (97,0x7101fe0f9072033c19209f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2c8006c001c001b03c90006c136c001b00010006c313c001b02670006c2f34001b0c270006c2a9c001b07c90006c0da4001b036f0006c0844001b0c0d0006c002c001b0adf0006c0bdc001b000f0006c14c4001b0c670006c024c001b077b0006c14ac001b000d000ec0074007702db001dc26d400770b19001dc0e7c007700d3001dc141c007706a5001dc2cb40077026d001dc13541465001d800680076000e001d81e48007609b6001d800080076189e001d813380076179a001d861380076154e001d83e48007606d2001d800580076001e001d86068007615be001d86318007615b2001d863380076046a001d85ab80076070e001d81ad800760faa001d8298800760ef6001d82958007615b6001d842280076149e001d858c800760186001d802580076165a001d806681672001b00070006c0f24001b04db0006c0004001b0c4f0006c099c001b0bcd0006c309c001b0aa70006c1f24001b03690006c002c001b04bf0006c2d54001b0c0d0006c2b7c001b000f0006c14c4001b0c670006c024c001b077b0006c14ac001b06010006c1414001b05c30006c13dc001b0b2d0006c2034001b0adb0006c0b6c1465000781b68001e0016000780078001e181a0007856f8001e189e000781338001e179a000786138001e154e000780008001e18c60007856c8001e052e000781e48001e09b6000783e48001e06d2000785ab8001e070e000781ad8001e16d6000782988001e18ce000780498001e046a000783bd8001e0ec60007856e8001e086a000784c18001e00320007858c8001e14fa0007829b8001e000e05468005c003c001706230005c319c001702350005c2f3400170c270005c3034001705310005c1dec001703710005c0dbc0017036d0005c313c001703c90005c136c00170b570005c0d840017003f0005c09a40017000b0006c23dc001b001d0006c0e14001b0ae70006c1fac001b07d50006c0a5c001b000d001dc038c007700eb001dc2f3c00770979001dc0dac00770013001dc23b4164d000d860680036003a000d82638003606be000d85aa8003618ce000d811a80036189e000d85ab8003606c2000d81c2800360faa000d81b780036001e000d8311800360016000d847b8003615ce000d85e6800360832000d81e880036007e000d80008003605ee000d81988003606e6000d817e8003614a2000d8298800360792000d8140800360a56000d81cd800360d62000d804980036184e000d83bd8003606da000d826d80036089a000d8006800ee06d2003b83e4800ee06d6003b8549800ee14da003b8592800ee17a2003b825d800ee0c36003b8066800ee164e003b8406827e2001b0bcd0006c14c4001b03c90006c0a04001b052b0006c0e6c001b0c4f0006c024c001b0c270006c3034001b077b0006c13dc001b000d05924007607a2001d801f8007606de001d80008007605ee001d81988007606e6001d80058007605fa001d852880076001e001d80b18007604d2001d831180076179a001d861380076181a001d8298800760ef6001d81b88007606da001d81e48007609b6001d817080076140a001d800e800ee01d6003b85e7800ee12f2003b81b5800ee0466003b83ca800ee080a003b80ab800ee02aa003b83c6800ee0cea003b8111800ee032201ac800ec0dbc003b0001000ec0bdc003b03d1000ec002c003b003f000ec0dcc003b02fd000ec0b84003b0a05000ec0cc4003b0a51000ec2f34003b0531000ec0f24003b0281000ec14ac003b039b000ec313c003b0c67000ec024c003b0c27000ec3034003b077b000ec1134003b044b000ec09b4003b0271000ec107c003b001d001dc1844007709ab001dc27b40077049d001dc28ec0f19001d85e6800760a62001d81e4800760502001d829580076007e001d81cd80076184e001d8606800760ef6001d86278007618ce001d8049800760896001d81388007605c2001d81e88007606de001d80008007605ee001d81988007606e6001d80058007605fa001d8528800760632001d800780076046a001d81b88007609b6001d83e4800760422001d81b48007609ee001d82e180076003a003b83ae800ee0d86003b80d4800ee0cea003b809c80f82003b0bcd000ec109c003b0b03000ec05140f55000b80008002e007e000b81988002e179a000b82988002e0792000b81408002e0a56000b81cd8002e04d2000b80078002e0c46000b86278002e18ce000b80498002e046a000b86138002e181a000b83bd8002e06e6000b81b78002e09b6000b85ab8002e06c2000b854d8002e0016001d81c2800760832001d858d800760fd6001d800e800ee06d6003b8359800ee179e003b853b800ee05fe003b8226800ee0896003b8136800ee04e2003b801d8033e15c600cf816e8033e17a200cf82468033e0a22041e801dc2f3400770531001dc0f2400770281001dc14ac0077003f001dc0e6c00770c27001dc30340077077b001dc313c00770c67001dc024c00770269001dc136c0077001d001dc0dac00770bcf001dc112c0077044d001dc2d5c00770361001dc002c00770385001dc2c6c007707eb001dc0dbc00770235001dc003c00770623001dc2a6c00770a77001dc1ac400770001001dc0bdc00770371001dc0db40077003b0067c165c019f00cd0067c14bc019f0b230067c0124019f02b10067c283c019f027503a740076181a001d85ab8007606c2001d800580076070a001d83f5800761636001d81b78007618ce001d811a80076189e001d8007800760c46001d854d800760002001d801f800760662001d85e6800760a62001d81e4800760502001d8295800760736001d8134800760126001d8613800760ef6001d826d800760f92001d81b4800760a1e001d859280076001a001d80728007601c2001d807580076003a051c8006c3034001b04c70006c0d7c001b0b550006c2f34001b05310006c0f24001b02810006c14ac001b039b0006c309c001b077b0006c313c001b044b0006c170c001b0a310006c09c4001b0ae30006c06e4072d) (ReplayFast.packedGroup 4 0x36189e000d81e48003609b6000d8000800360f92000d81b480036014a000d81b7800360422000d81b980036181a000d80058003615be000d817d8003605ee000d81e880036000e000d83a480036046e000d8170800360662000d81348003618ce000d811a8003616ae000d81c38003606b6000d83ea80036097e000d85aa8003604ee000d8007800360c46000d85e6800360a62000d804980036184e000d83bd800360ec6000d81b8800360a56000d813980036073e000d858c8003603fe000d8331800361102000d813c800360352000d800680076084e001d8101800760e0e001d84098007604be001d83d18007611ae001d82ab8007615b2001d805780076000603d88006c0bec001b0b6b0006c0f7c001b05cd0006c1434001b02710006c08c4001b0b070006c1b9408e5000786338001e046a000786278001e16ae000780058001e070e000781ad8001e0faa000781b98001e181a0007856f8001e05f6000785b58001e0002000780078001e179a000782988001e0126000786138001e0ef6000783b18001e06e2000781338001e07920007826d8001e154e000786318001e0f920007856c8001e06d2000780038003602c6000d80068007601c6001d80708007601d2001d807a80076022a001d84ac800760096001d8027800761632001d8583800761372001d829b80076159a001d856d800761262001d816d800761466))
def a6 : List (Nat × Nat) := [(3,0x6b10e203901800ae), (5,0x6b10e2030015c02f), (6,0x1ac43880ff06002b80de01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b85738016e0096005b85f48016e0162005b80598016e016a005b80828016e18e2005b85fa8016e0c32005b84108016e10120ae28025c303400970b570025c0d84009703850025c313c009702670025c2f3400970c270025c2a9c009700010025c14c4009702590025c024c0097008f0025c02440097008d0025c186400970b250025c2c8c00970b270025c20240097014b0025c04bc009709650025c06dc009701ef0025c1a8c009704170025c0c9c07d1000786278001e04ce000785e68001e184e000785538001e0002000783ce8001e0c5a000781b98001e06de000781e48001e09b60007817d8001e0f62000780c58001e000e004b85eb8012e1022004b854d8012e007e004b815f8012e001a004b81b48012e043a004b835b8012e0c92004b80258016e040e005b820e8016e14fe038e8025c1e7400970bcd0025c1e2c00970a430025c085c0097017504e64001e06e6000780008001e0316000783d88001e0eb6000781e48001e09b6000781ba8001e189e000781338001e179a000786138001e154e000783168001e181a000782988001e0ef6000781b78001e06da000780038012e01d2004b807a8012e020e004b86088012e06d2004b810e8012e003a004b83248012e007e004b80258016e001e005b80658016e11de005b842a8016e04de005b81308016e1486005b81678121a00970b570025c0d840097035d0025c313c009707d10025c2f3400970c270025c0dc400970afd0025c2fa415e9003f8627800fe179a003f8298800fe0126003f804682bea000f0b570003c0d84000f035d0003c0004000f07b10003c313c000f07d10003c0dcc000f018b0003c1d6c000f03c90003c136c000f03750003c099c000f0bcd0003c309c000f0aa70003c1e74000f062d0003c0dbc000f05310003c001c007f000b001fc0034007f0369001fc0874007f0649001fc003c007f06d5001fc09c4007f003b001fc121c007f048b001fc0c5c007f09cd001fc1074007f021703c5400ee0f3a003b8167800ee05aa003b820e8290a003b0373000ec0874003b0649000ec2334003b0a99000ec0afc0915000f85e68003e184e000f81b88003e189e000f85998003e15fe000f85b68003e0c72000f863882fda001b036d0006c0f24001b04db0006c0dd4001b02990006c313c001b02670006c2f34001b0c270006c2a9c001b00010006c1e74001b03730006c0dc4001b036f0006c14c4001b027b0006c0ae4001b04330006c24bc001b02650006c22c4001b05ad0006c0414001b01130006c2fc4001b06e70006c031408bd000b80008002e0f62000b83ad8002e0792000b826d8002e06ea000b85e68002e184e000b86068002e0a62000b83bd8002e06de000b81b68002e189e000b857e8002e15de000b857a8002e0196000b82fb8002e17ee000b819c8002e016a000b80828002e055e08ee8003c0004000f07b10003c1d6c000f0bcd0003c309c000f0c0d0003c14c4000f077b0003c0dc4000f0c4f0003c0f24000f04db0003c024c000f008f0003c0234000f0afd0003c2bbc000f0af50003c2bcc000f0afb0003c18e4000f00210003c2a0c000f0c410003c218c06d1000185e680006184e00018606800060a62000183bd8000606e6000181b780006189e000181e48000609b6000185ab8000618ce0001811a80006012600018007800060c46000180008001e00160007856f8001e070e0007817d8001e06b6000783ea8001e000e000d818c80036001a001d847b80076003a003b81b5800ee0c22003b83ab800ee13560a84800ec0dbc003b0001000ec0bdc003b03d1000ec3034003b000b000ec2b7c003b0007000ec0b84003b0373000ec0bec003b000d000ec2814003b0b57000ec0e1c003b035b000ec003c003b0241000ec26b4003b0331000ec2944003b0163000ec319c003b0235000ec313c003b07d5000ec2dac003b0623000ec2f34003b0531000ec024c003b0c27000ec1dec003b05e3000ec00ec003b0427000ec2b6c003b001d001fc15ec007f00e3001fc0384007f00e9001fc1ca4007f09b9058c400ee0792003b826d800ee0f92003b81b4800ee06de003b8108800ee05ee003b81e8800ee05c2003b81b9800ee05f6003b8502800ee0662003b8528800ee0ec6003b81b8800ee06da003b8101800ee0d86003b8383800ee0eba003b833a800ee04be003b813c800ee0352003b8111800ee045e003b809c800ee0aa6003b83c6800ee0a02003b82d3800ee07c2003b8267800ee0216003b813881612003b03c9000ec136c003b0001000ec1f24003b0369000ec0dbc003b02f7000ec0f44003b0c0d000ec002c003b0adf000ec001c003b02e1000ec0dcc003b02fb000ec0034003b0a05000ec2d5c003b0387000ec0d6c003b000f000ec0904003b05e3000ec0844003b0319000ec313c003b0bcd000ec14c4003b0c67000ec024c003b0c27000ec1dec003b052b000ec2b6c003b09f7000ec170c003b078d000ec09cc1101000d8606800360016000d856f80036000e000d81708003618ce000d811a80036189e000d85ab80036070e000d81ad800360faa000d81b98003605f6000d85b5800360002000d800780036179a000d8298800360126000d8613800360ef6000d81b8800360792000d826d8003615ba000d80068007606d6001d83088007614f2001d8104800761196001d842f8007613e2001d82138007607be001d81f1800761072001d80d3800760776001d845d800760a16001d858c80076165a001d85468140a001b000b0006c2b74001b03730006c3034001b0adf0006c0bec001b036f0006c0004001b02f70006c0f44001b00070006c1d24001b02370006c0b84001b0c670006c08d4001b0c4f0006c2d5c001b03870006c0d6c001b07d50006c003c001b06230006c2f34001b05310006c024c001b0c270006c1dec001b03710006c0f24001b04db0006c1f24001b03690006c0294001b000d000ec0114003b00e5000ec03d4003b0115000ec1504003b06db000ec11dc003b005b000ec15dc09ad) (ReplayFast.packedGroup 3 0x5b81338016e179a005b86138016e154e005b80008016e06e6005b81b78016e0a62005b80498016e0122005b84278016e007e005b85788016e0ae6005b827d81e2a000f0c4f0003c099c000f0bcd0003c309c000f0aa70003c0004000f079d0003c18b4000f036f0003c3034000f03c90003c136c000f05310003c2d5c000f03610003c0dd4000f0007002dc0e1400b70b1b002dc24a400b7005b0062c2b94018b0bd70062c2c9c018b008d0062c317c018b000d0062c2b9c018b09c301b44016e181a005b85ab8016e06c2005b81c28016e0002005b83168016e06de005b86278016e1252005b83f58016e0792005b826d8016e06ea005b85e68016e184e005b81b88016e0a62005b831c8016e17de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf86278033e04ce00cf85e68033e184e00cf85538033e181a00cf82988033e0ef600cf81b98033e06e200cf82958033e079200cf82e18033e018a00cf81578033e01a600cf806b8033e06fe00cf85798033e0ae6037a8062c0f24018b052b0062c170c018b03390062c167c018b02ad0062c031c018b07f30062c1cf40de5005b829a8016e189e) (ReplayFast.packedGroup 0 0x33e000200cf83ad8033e15de))))
def a7 : List (Nat × Nat) := [(0,0x35887101800ae), (3,0xd621c407c039018009c), (5,0xd621c40b803e01800ad04f02700a0010), (6,0x35887101f00e406001f40a0020), (7,0xd621c407c030015009e04e0140050011), (14,0x1c407f83f41c80cf05782b413c09c), (29,0x1fe0fa076039017c0b705782a813608b), (31,0x6b10670300120051), (37,0x35887101f00e406002b0132051), (45,0x1ac43880f9072030015a051), (98,0xd6217004001f40e206c0308140076030014808003e01d), (103,0xd621c40b8039019e0c005682400fa050010007c03a010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb86068002e0a62000b83bd8002e06da000b82958002e1822000b815c8002e12b6000b80058003e001e00c5836a8031604e200c58157803160a4200c581f0803160e3200c582a780316046200c580808031601fa00c5808b803160b6600c5859a8031616ce096e801dc0dcc00770001001dc062c007707b1001dc0bec00770007001dc0dbc00770c4f001dc2d5c00770361001dc0d7400770529001dc183400770bcd001dc14c400770093001dc023c00770091001dc00fc00770afd001dc145400770af5001dc2bcc00770af1001dc2fbc00770495001dc0e0400770917033d4001e0002000785e68001e184e000786068001e0a62000783bd8001e189e000781338001e07920007826d8001e0a56000785ab8001e06c2000785538001e0f3a00078003800ee0a6a003b83e4800ee06d2003b801d80316070a00c5858d8031615d200c583f5803160faa00c5804980316018a00d385728034e17b600d385938034e01a60103825d8040e1776010380708033a01a70c0d0069c000401a705350069c2b9401a70bdb0069c2c9c01a70ae90069c2d5c01a703610069c0e1401a7036f0069c084401a702f70069c2f3401a70c270069c0db401a70c4f0069c1d1401a706bb0069c202c01a7014f0069c2f5401a703d70069c2b9c01a70b230069c0a5c01a7028902f84033e149e05c28062c313c018b0bcd0062c14c4018b0c0d0062c14d4018b0ae90062c024c018b03c90062c136c018b02670062c309c018b0aa70062c1f24018b03690062c0294018b0b570062c0d84018b03850062c1f54018b07eb0062c0dc4018b06390062c31c4018b033d0062c28fc018b02650062c02a4018b0b230062c28bc164d003b8627800ee04ce003b85e6800ee184e003b8553800ee000e003b83e4800ee0002003b83ce800ee0c5a003b81b9800ee06de003b817d800ee0316003b801d80316102200c5816f80316187600c583ca803160cc600c5844080316044200c583c680316096a00c580ab81e0a00770007001dc016c00770001001dc1d6c007703c9001dc136c00770c4f001dc099c00770bcd001dc309c00770aa7001dc1f2400770369001dc14d400770c0d001dc14c40077077b001dc0dc40077036d001dc2d5c00770361001dc0d74007707d1001dc033c0077003b0062c031401a700e50069c039c01a700e10069c03a401a700f50069c045401a700c70069c2cd401a70b670069c2c4c01a700110069c02a401a704dd04cf4031e179a00c786138031e181a00c782988031e0ef600c781b88031e06da00c786278031e0a5600c781e48031e014a00c782d98031e0b4200c784ba8031e08ee00c782588031e09ae00c781d982cca018b003b0062c033c018b0b570062c0d84018b035d0062c001c018b05350062c313c018b07d10062c016c018b00010062c1d6c018b03c90062c136c018b02670062c2f34018b0c270062c2a9c018b07c90062c0da4018b0c0d0062c14c4018b077b0062c14ac018b00c50063c2c4c018f0aff0063c293c0b8500c5802d80316000200c583ad80316079200c5826d80316189e00c5813380316179a00c5861380316154e00c583e48031606d200c581b880316014a00c580628031e166600c785b68031e160200c7831c8031e18e200c7805480cf2018b03c90062c136c018b0c4f0062c099c018b0bcd0062c309c018b0aa70062c1f24018b03690062c0294018b00010062c1e74018b062d0062c3034018b05310062c1dec018b03730062c0dc4018b052b0062c170c018b0a4f0062c2c5c018b0a910062c18e4018b00c50063c31c4018f02af0063c034c018f033d0063c0dfc018f02650063c0dec018f02210331400ee16ae003b81b0800ee06ba003b8003800ee0a6a003b8627800ee0fa2003b802d800ee0792003b826d800ee04ce003b85e6800ee184e003b8553800ee0f92003b81b4800ee0002003b83b1800ee06e6003b81b8800ee06de003b8298800ee0a56003b801d8031e01ea00c7808a8031e009e00c780638040e166a010385b98040e16220103851f8040e0ae6010382668040e09f6078a8063c136c018f07c90063c0da4018f03710063c0294018f09750063c0cf4018f026b0063c09940f75003b8067800ee000e003b802d800ee0002003b83ad800ee0792003b826d800ee189e003b8133800ee179a003b8613800ee154e003b83e4800ee06d2003b8606800ee0a62003b83bd800ee06de003b8295800ee0206003b85b9800ee15fe003b82e1800ee007600c783528031e10f200c780638042e019a010b82de8042e09f604cc8081c033c02070b570081c0d840207035d0081c001c020705350081c313c020707d10081c016c020700010081c1d6c020703c90081c136c020702670081c2f3402070c270081c2a9c020707c90081c0da4020703710081c3034020700a50081c040c021707890085c2ccc02170b6d0085c2eac021706390085c31c402170a410085c0cf40217025b03f94040e019e010385ab8040e06c2010381ae8040e000e0103829a8040e189e010383e88040e00b6010381e48040e09b6010381338040e179a010386138040e154e010383e48040e06d2010380008040e181a010382988040e0ef6010381b88040e06de010382958040e0b860103801d8040e0d4a0103843c8040e018a010380638040e019a010382de8040e09f60b2a801dc0dcc0077018b001dc0bec007704db001dc1f2400770369001dc18b40077036f001dc09c4007702af001dc034c00770521001dc0dfc0077026b001dc0dec007707bb001dc088400770785001dc00ec091500cf85ab8033e06c200cf81ae8033e000e00cf829a8033e189e00cf83e88033e00b600cf80008033e0eb600cf81e48033e09b600cf81338033e179a00cf86138033e154e00cf83e48033e06d200cf81258033e181a00cf82988033e0ef600cf82958033e16fa00cf857e8033e15ea00cf85778033e06ca00cf831c8033e01de00cf82e18033e019e010385278132a01df07d10077c039401df00e70077c04541095) (ReplayFast.packedGroup 3 0xbcd001dc14c400770093001dc02440077084f001dc142c15e1000b85ab8002e06c2000b81ae8002e0002000b83d88002e189e000b83e88002e000e000b81708002e06e6000b80c58002e05f6000b85e68002e184e000b86068002e0a62000b83bd8002e04ce000b81e48002e09b6000b81ba8002e0076000b80058031606d200c5819980316041200c581f080316001e00c581b58031614ba0a6a8007c0dcc001f02fb0007c0874001f073b0007c1924001f03150007c0b2c090d000b81e48002e09b6000b81ba8002e0076000b85ab8002e06c2000b81ae8002e0002000b83d88002e189e000b83e88002e000e000b81708002e06e6000b80c58002e0eb6000b817d8002e04d2000b85e68002e184e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc581b78031605ee00c581e8803160e9200c5811b80316031600c583ad803160c5a00c585e680316184e00c58606803160a6200c583bd803160ec600c581b8803160a5600c581e48031615fa00c5857a8031615de00c58052803160c7200c582528031601de00c5805880316021a00c5806780316009e00c5857d80316188a0af2801dc313c0077) (ReplayFast.packedGroup 1 0x31616ae00c581b08031606ba00c58000803160f6200c58627803160fa200c58005803160f5a00c5800380316007600c581b98031605f6))))
def a8 : List (Nat × Nat) := [(3,0x6b10e2039018009c), (5,0x1ac43880f806002b413c09c), (7,0x3880ff07e83d01d80af056827813808d), (29,0x1ac41f20e506002b4120051), (98,0x35887101800ad04f02700fa010), (99,0x6b10e205f02c012808e030015009e03e814004001d), (103,0xeac7030b802000fa071028013c060029)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc780ff82332018b00010062c1d6c018b002f0062c2bfc018b0bcd0062c309c018b0c4f0062c099c018b0c0d0062c14c4018b077b0062c0dbc018b07b10062c18b4018b000b0062c2a6c018b0a6b0062c184c018b00330062c024c018b03c90062c136c018b03750062c0dcc018b018b0062c0bec018b00070062c14ac018b0c110062c305c018b00cf0062c31141625002f8627800be179a002f8298800be0066002f8049800be0792002f826d800be06ea002f81b7800be0002002f83d8800be0c5a002f8005800be1536002f8003800be05c2002f81b9800be0316002f817d800be184e002f8606800be0ef6002f8133800be14ba002f81b5800be018a002f81b4800be0666002f8104800be043a002f839d800be07c2002f8324800be04c6002f8118800be047a002f82eb800be0d5a002f80178031e016200c781328031e13fe00c785da8031e08c200c784668031e01320b208062c0f24018b04db0062c2f34018b0c270062c313c018b03750062c099c018b0a5d0062c0dac018b03730062c0004018b018b0062c09a4018b062d0062c3034018b05310062c1dec018b036f0062c0db4018b052b0062c09ec018b095b0062c2b44018b04330062c09cc018b039f0062c011c018b0b210062c217c018b079504304011e03fe0047848d8011e034203f48019c0f24006704db0019c0dd40067036f0019c313c006700010019c1ec40067062d0019c002c00670a9b0019c001c006702e10019c0dcc0067018b0019c1d6c006702fb0019c2f3400670c270019c3034006705310019c1dec0067036d0019c099c00670afd0019c2bbc006700cb0019c00cc008f0a5d0023c0dac008f00c50023c0da4008f03330023c0824008f021d0023c1cec008f03e10023c1924008f02630023c08c4008f023d0023c175c008f00470063c0394018f01010063c17dc018f03390063c0abc11dd00c585e6803160a6200c58000803160f6200c583ad8031615de00c580658031615fa00c581b680316053200c581b780316189e00c5831680316001600c5854d80316000e00c5818d80316063200c5861380316181a00c583bd803160ec600c581e480316050200c582958031616ae00c581b08031606ba00c5860880316057200c584ad80316176200c58318803160a2600c584a68031604e600c582b28031615e200c5857d8031615e600c5842f81e7a006703c90019c136c006703750019c0dcc006700010019c062c006707b10019c0bec0067062d0019c2f3400670c270019c0dbc00670c4f0019c099c006705310019c023c006700910019c00fc00670af30019c2bc4006704950019c19ec00670c450019c08c4006709170019c0dac006707430019c299400670a5f05764002e000e000b81708002e06e6000b80008002e0316000b83d88002e0eb6000b817d8002e179a000b86138002e189e000b81e48002e09b6000b82988002e16ae000b81b08002e06ba000b83e88002e00160033801d800ce006600c581b4803160f9200c581048031606d600c581f080316046200c580628031e018e00ef859a803be16ce00ef857f803be151e096e8063c0314018f0bcd0063c14c4018f00070063c09a4018f000b0063c0f24018f04db0063c00cc018f03690063c1f24018f07d30063c0dac018f02090063c0004018f07b10063c00ec018f03730063c0bec018f036f0063c0bdc018f03d10063c1d24018f02370063c0cc4018f0b570063c0d84018f035d0063c313c018f07d10063c0b84018f0c270063c3034018f077b0063c031c01df041f0077c09b401df02010077c113401df00e50077c03d4119100c780628031e06e600c7817d8031e000e00c781b78031e001600c7817b8031e07a200c783a48031e000200c780c58031e05c200c781e48031e09b600c780198031e06d200c781048031e07c200c781608031e0f9200c781b58031e066200c783d88031e189e00c781338031e07ee00c785ab8031e06c200c781ae8031e0fa200c783ad8031e179a00c786138031e181a00c782988031e0ef600c781888031e13ea00c785408031e13e600c780ef8031e043e04108062c0f24018b04db0062c002c018b00330062c0da4018b07c90062c0dac018b00010062c1ec4018b075b0062c001c018b02690062c313c018b0bcd0062c14c4018b052b0062c2bf4018b0b7b0062c2bd4018b0aef0062c16ec12f900338003800ce0002003383d8800ce00160033801d800ce06e60033817d800ce06de0033817b800ce07a2003383a4800ce046e003385ab800ce06c2003381ae800ce189e003383e8800ce0316003383ad800ce0c5a003385e6800ce184e00338606800ce0a62003383bd800ce06e2003381b6800ce0f5a00338108800ce018a003380198031e166a00c785b38031e16e600c783098031e15fe00c781b28031e052a00c78063803be01c600ef8070803be01d200ef849a803be138200ef859b803be141e0b0e8063c09a4018f052b0063c0f24018f004d0063c033c018f04c90063c3114099500338062800ce16ae003381b0800ce06ba00338000800ce0f6200338627800ce0fa200338005800ce0f5a00338003800ce0076003381b9800ce05f6003381b7800ce05ee003381e8800ce0e920033811b800ce0eb600338134800ce179a00338613800ce014a00338069800ce006600c780728031e01d200c7807a8031e022a00c68069c0dbc01a702110069c0dcc01a702fb0069c0bdc01a703d10069c1d2401a702370069c0cc401a702e10069c062c01a7031b0069c18b401a707630069c082c01a704950069c231401a70a7f0069c19ec01a702310069c069401a7033b0069c0b1c01a707cf0069c097c01a703bd0069c192401a70229030e400ce181a003385e6800ce0a62003383bd800ce189e003380198034e16ca00d385828034e01ae00d383728163200670c4f0019c029400670bcd0019c309c00670c0d0019c14c40067077b0019c0dc4006704a50019c01340067002f0019c00cc01a70b030069c2da401a7096f0069c243414b1) (ReplayFast.packedGroup 3 0xd782878035e01c200d785818035e16d20bba8062c313c018b0bcd0062c14c4018b0a910062c2c34018b00d70062c1b940b190033818d800ce0632003381e4800ce0502003385e6800ce0a6200338295800ce15f60033829e83192005f036f0017c313c005f00010017c1ec4005f062d0017c002c005f0a9b0017c001c005f02e10017c0dcc005f018b0017c1d6c005f02fb0017c0c6c005f03190017c2f34005f0c270017c3034005f05310017c1dec005f02670017c0f24005f04db0017c0a04005f052b0017c0dd4005f00330017c024c005f002f0062c2d9c018b0a6b0062c2bfc018b00c50072c0da401cb02090072c0f8401cb02310072c031c01cb0b130072c14f401cb0a5b0072c03840bed))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3381e8800ce0e920033811b800ce0002003383d8800ce007600338627800ce0c5a00338005800ce153600338170800ce0eb60033818d800ce0632003385e6800ce184e00338606800ce0a62003383bd800ce07920033826d800ce050200338295800ce0f92003385ed800ce06d200338052800ce01a60033801980116018a0045829e80116008a) (ReplayFast.packedGroup 0 0x3381b9800ce05f600338003800ce06de00338017800ce05ee))))
def a9 : List (Nat × Nat) := [(5,0xd621c406002b413c09c), (23,0xd621c407c030015a09c), (25,0x1ac43880ff06002b413801d), (35,0x2000ff077033c17c0b705782a813e037), (99,0x7101fe0fd06782bc15a09f), (105,0x3880ff07c839419a0af056827010006102e014004001d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91800580246005e0091829a8024615d20091804980246000e009181988024616ae009181b080246070a00918000802460c5a009181b780246163600918494802460fd600918613802460ef6009181e48024609b6009183e4802460422009185ed8024606d200918593802460122009f80708027e01ea009f85dd8027e0a06009f846b8027e15c6009f85918027e04be08528048c002c01230c0d0048c0f24012304db0048c00bc012307c90048c0da401230bcd0048c309c01230b1b0048c14c40123077b0048c2d5c012303610048c0e14012300010048c18b40123036f0048c313c012309290048c14d401230ae90048c14ac012302810048c001c0123031b0048c0c64012300330048c2f6c01230b270048c14f40123050f0048c2c94012300930048c0cc4012302690048c033c012306650048c112c01230ae30048c2c8c012302710048c06e4072d00338627800ce179a00338298800ce181a00338005800ce005e0033829a800ce15d200338049800ce16ae003381b0800ce070a00338000800ce0c5a003381b7800ce163600338494800ce0fd600338003800ce04d200338613800ce06e2003381e4800ce09b600338572800ce0c7200338638800ce0066009181b580246015600918313825f200670c4f0019c0dc400670c0d0019c002c0067002f0019c14d400670ae90019c2b94006706390019c2d5c006703610019c0e14006707eb0019c2c6c00670c710019c2eac0067036f0019c0bdc006700010019c18b4006709290019c001c00670bcd0019c309c006703c90019c136c006705310019c1f24006702110019c0da400670a0f0019c28fc1645002f8606800be16ae002f81b0800be0016002f81c2800be0002002f8316800be06de002f8627800be1636002f8494800be0fd6002f8003800be04d2002f85e6800be184e002f8133800be0792002f826d800be0a62002f81ba800be005e003380198024606d6009183e9802460e86009185328024614ba009185308024601260a628019c00bc006703c90019c136c006703750019c303400670b570019c0d840067000b0019c0e14006700010019c18b40067036f0019c313c00670b1b0019c24a4006700070019c0c6c006703190019c2f3400670c270019c099c006702810019c14c40067052b0019c00cc01230091004fc08d4013f00d7004fc2c9c013f053d004fc257c013f0369004fc0394013f00f5004fc2294013f0bb5004fc027c0a6d00e5829580396079200e5814080396000e00e5818d80396063200e585e6803960a6200e5829e80396181a00e5800580396098e00e581af8039616aa00e581b28039604d200e58613803960ef600e582fb80396145200e5839b8039615c600e582b582c8a01af062d006bc0dcc01af0371006bc0dbc01af036d006bc2f3401af020f006bc031401af021d006bc2f7c01af0bdd020d40316041e00c580ff80316179a00c582198031610ce00c580d48011a0123002f0048c0f24012304db0048c0dd401230c0d0048c2d5c012303610048c002c012303850048c00040123062d0048c0dbc01230c4f0048c2c6c012309290048c2f3401230c270048c0dc40123036d0048c14c4012306190048c298c012308090048c026401230bf30048c0a24012304bb0048c1c9c012300cb0048c2154012304d70048c03fc08f100338017800ce07920033826d800ce06ea00338606800ce16ae003381b0800ce0016003381c2800ce000200338316800ce06de00338627800ce163600338494800ce000e003385e6800ce184e003381b9800ce0a6200338049800ce011e00338048800ce011a0033830c800ce14c600338592800ce164600338593800ce028e00338568800ce041e003381b4800ce0f420033817f800ce043a003380fb81a6a005f03c90017c136c005f03750017c3034005f000b0017c2c6c005f0b570017c0d84005f03850017c001c005f02690017c2f34005f0c270017c313c005f05310017c2b94005f0bef0017c2b9c005f00330017c2fdc005f00930017c00bc018b0c5501b5400ce0c7200338606800ce16ae003381b0800ce0016003381c2800ce0fd60033858d800ce0002003385e6800ce184e003381b8800ce189e00338298800ce016200338059800ce016a00338082800ce18e2003385fa800ce0c3200338410800ce10120ae28017c3034005f0b570017c0d84005f000b0017c0e14005f00070017c0004005f036f0017c313c005f0bcd0017c14c4005f02590017c024c005f008f0017c0244005f008d0017c1864005f0b250017c2c8c005f0b270017c2f1c005f012f0017c06e4005f09170017c083c005f08b50017c19d4005f01ef0017c2474005f031f01ff4002e000e000b80008002e0c5a000b85e68002e184e000b86068002e0a62000b83bd8002e0ec6000b81b98002e06e2000b81b78002e189e000b81e48002e09b6000b82958002e16ae000b81b08002e06ba000b817d8002e0eb6000b83d88002e0316000b8005800be1536002f8017800ce007600338062800ce0f92003385ed800ce006600d781b48035e162600d782b48035e16ce00d7857f8035e019e00d780708035e01ea00d7808a8035e14b600d780278035e046200d7824a82c42018b00070062c0004018b07b10062c00bc018b003b0062c0dcc018b02fb0062c0dbc018b02f70062c0f44018b07490062c0cc4018b0c4f0062c18b4018b000b0062c2a6c018b02e10062c062c018b02690062c0c6c018b0bcd0062c309c018b0c0d0062c14c4018b077b0062c0dc4018b036d0062c0f24018b04db0062c0dac018b07d30062c1acc018b005f0062c0824018b06b70062c0f84018b02c10062c1a14018b00c5006bc27d401af078d006bc1f0401af07a3006bc084c01af04ff006bc105401af08c5006bc09b401af0c4b006bc113401af04f5006bc048c01af026504c24031604d200c5812d8031607b600c5830380316061e00c58188803160ce600c5831580316024600c5813681132008b036f0022c1e3c008b078d0022c084c13d1) (ReplayFast.packedGroup 3 0x783168001e179a000786138001e181a000782988001e0ef6000781b98001e06e2000781b78001e06da000786278001e07920007826d8001e16ae000781b08001e000e000b818c8002e0636000b81348002e0016002f81c2800be1636002f83f5800be1252002f8017800ce0a6a00338574800ce0126003380198015e0122005781b58015e0fa6005783598015e14ee005784f88015e0d0a005780558015e09760057820d8015e007a005783448015e16460057804f80d32007b005f001ec0334007b0581001ec1134007b0057001ec00f401cb01230072c1c6c0a5d00ab81b9802ae05fe00ab85db827ba013f02f7004fc283c013f01a1042c4024600660091862780246179a0091829880246181a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f8513800be0c92002f807a800be016a002f805d800be020a002f811e800be114608ee8005c0dcc001700010005c062c001707b10005c001c001702fd0005c18b4001703710005c0dbc00170c4f0005c099c00170bcd0005c14c4001700930005c023c0017003f0005c2bcc00170c450005c0514001709ab0005c230c0017043304db4001e0002) (ReplayFast.packedGroup 0 0xbe0c72002f8065800be06e6002f81b7800be06da002f84d5800be043a))))
def a10 : List (Nat × Nat) := [(3,0x358871018009c), (5,0x1ac43880ff07c030015a051), (23,0x3589a243880ff07e838015e0ad04e82000f207101800a404001f), (30,0xd620b704001fc0e206e032014009203b01b80c0052011), (34,0xe203e41c00da06a033c1800af04f8270120084), (79,0x1f20e506783241800be05d82dc15e0ac04c8240108037), (85,0xe203f41f20e505782a4138099), (98,0xff07e03e01c00cf06002f81760b7057827c076037), (107,0x3880ff07c038019e0c005782b013e090)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb55005ac0d7c016b035b005ac016c016b0b15005ac271c016b04df005ac2c84016b0721005ac1e34016b025d002e4016e147e005b80568016e016a09ba8027c2f34009f0c270027c1d8c009f03710027c0db4009f0c4f0027c14c4009f0b530027c0d8c009f005b0027c039c009f00f50027c0454009f004f005dc2c14017704b9005dc2e44017700a903134016e179a005b86138016e181a005b82988016e0ef6005b81b88016e189e005b82958016e0792005b80678016e162e005b85868016e0b26004c801dc1ec40077036f001dc090c00770781001dc0b5c00770717001dc30ec0f4d00338005800ce005e003381e4800ce09b6003383e4800ce06d200338000800ce0f62003383ad800ce000e003385e6800ce184e00338606800ce0a62003383bd800ce06e2003381b6800ce189e00338295800ce16ae003381b0800ce06ba003385bd800ce15de0033857a800ce15f600338424800ce015200338067800ce01c600338073800ce01ea003384cf800ce147e00338496800ce0dba00338578800ce15e6003384e381592005f00010017c1ec4005f003b002d4002e0002000b83ad8002e06e6000b80038002e05fa000b83168002e179a000b86138002e181a000b82988002e0ef6000b81b88002e06de000b81b68002e189e000b81338002e0792000b826d8002e0502000b82958002e06ea000b8005800be005e00338019802ee11ee00bb80b1802ee0f0a00bb8324802ee043a00bb81b4802ee018a00bb84ad802ee017600cd818c803360a7a00cd858080336164200cd801c82eb2017703c9005dc136c01770373005dc000401770007005dc00cc01770163005dc19240177021d005dc0da40177000b005dc062c017702fd005dc20440177000d005dc090c09d500338017800ce0016003381e4800ce09b6003381ba800ce06e600338000800ce0316003383ad800ce000e003385e6800ce184e00338627800ce006600bb84d5802ee043a00bb8505802ee0c9200bb811e802ee00ae00bb805d8033601ce00cd80708033601d200cd807a80336020e00cd806680356166600d585f382c0a019b036d0066c0a64019b00010066c18b4019b0bcd0066c309c019b0c0d0066c14c4019b077b0066c0dbc019b0c4f0066c032c019b08ef0066c2084019b081f0066c09bc019b09470066c290c019b0b650066c2c14019b02330480402ee189e00bb8133802ee000200bb8003802ee006600bb8048802ee141600bb84d5802ee001600bb81e4802ee09b600bb81ba802ee0eb600bb85e6802ee184e00bb8606802ee0a6200bb83bd802ee0a5600bb805d80336160200cd858180336143e09d2805dc000401770007005dc0dcc017702fd005dc00cc0177021d005dc1a8401770a13005dc26ac01770c4f005dc099c01770091005dc0e3c01770a0b005dc1e7401770649005dc00bc0177000b005dc0f24017704db005dc0dd40177018b005dc1ec40177062d005dc2f3401770c27005dc303401770531005dc1dec0177036f005dc14ac017700cb005dc17dc017706d5005dc09c4017702af005dc1d2c0177041d005dc0dec01770a43005dc0dfc01770817005dc1894017700d5005dc1c5c01770643058f402461416009183d8802460c5a009181e88024606e6009181b7802461396009183bc80246119a0091850c802460286009184e78024603fa009180fc80246085607b2802bc0dcc00af0001002bc062c00af07b1002bc001c00af02fd002bc313c00af0267002bc0f2400af04db002bc090c00af0781002bc25b400af02df002bc050c00af0ba7002bc201c00af022701f0400ce005e00338005800ce07920033826d800ce06ea003381b9800ce0002003380c5800ce000e0033817e800ce179a00338613800ce181a00338298800ce0ef6003381b8800ce189e00338140800ce0a56003385a9800ce06c6003381b4800ce1822003384ad800ce00660057818c8015e0636005781348015e0a7a0057802b80246012200bb858b802ee009a00bb825c802ee028a04948048c015c012300330048c2f3401230c4f0048c099c012304330048c0f24012304db0048c0da40123002f0048c002c012303750048c0dcc012300010048c062c012300070048c0bf40123062d0048c309c01230c0d0048c14c40123077b0048c0dbc01230c450048c282401230c170048c096c0123085f0048c1854012307f30048c2f14012300b304584015e0a56005781e48015e0502005780058015e181a005785e68015e0a62005783bd8015e09b6005781ba8015e06d2005784ad8015e00660057818c8015e06360057829e8015e005e005781b98015e0002005780c58015e0f62005780038015e05fa005783168015e184e005781b78015e189e005784248015e0faa0057858b8015e188a0c168019c002c00670c0d0019c2f34006705310019c1dec006703c90019c136c006703750019c0da40067095b0019c09cc00670c4f0019c099c006704330019c00bc006700010019c1ec4006700070019c309c006703730019c0dbc0067000d0019c30540067092f0019c090c006708490019c1f5400670b170019c07f40067073f060b400be0016002f81e4800be09b6002f81ba800be0002002f83d8800be0eb6002f8003800be0c5a002f85e6800be184e002f8606800be0a62002f83bd800be06e6002f81b8800be06de002f81b6800be189e002f8133800be0a56002f8294800be16ae002f81b0800be06ba002f828a800be15de002f81ac800be005e00338305800ce02c600338324800ce043a003381b4800ce018a00338608800ce019e0afa8017c0f24005f04db0017c0dd4005f0bcd0017c14c4005f00010017c1ec4005f075b0017c2bbc005f00cb0017c3034005f024b0017c2df4005f03650017c002c005f03730017c062c005f00070017c0bf4005f062d0017c309c005f077b0017c1d8c005f036f0017c313c005f02670017c14ac005f08490017c00bc006703690019c3044006702b90019c0034006700cf0019c253400670afb0019c311415e5) (ReplayFast.packedGroup 4 0x4d8627801360002004d83ad801360f62004d800580136000e004d852680136016a004d8580801361666004d8054801360c72004d8606801360496004d83af8013616aa004d85ab8013606c2004d83c4801360066004d8133801361426004d801d80136005e004d81e48013609b6004d83e48013606d2004d85e680136184e004d8298801360ef6004d83b18013606e2004d81b6801360a56004d802680356160600d5806680356101a00d58266803560f1a00d584e38035604ba00d5830b803560e42005c8066c141c0cc9004d802680336057a0544805ac0004016b07b1005ac002c016b0007005ac2934016b0033005ac313c016b0267005ac284c016b003b005ac00bc016b03c9005ac136c016b07c9005ac0da4016b0bcd005ac309c016b0c0d005ac14c4016b077b005ac0dc4016b036d005ac14ac016b0b57005ac0d84016b035d005ac0a54016b004f005ac02d4019b00cf0066c038c019b00e70066c0384019b00e90066c03d4019b00bb0066c1854019b0b650066c0d6c019b09b90066c0d7c019b05630066c2d54019b09c70066c0d94019b0b2b0066c1364019b04d302f0402ee015200bb831382e42016b03c9005ac136c016b000b005ac1f24016b0369005ac00bc016b0c4f005ac099c016b0001005ac001c016b0a13005ac00ec016b0033005ac013c016b036d005ac0a54016b0bcd005ac309c016b0c0d005ac14c4016b077b005ac2c5c016b04cb005ac2a44016b0639005ac0d94016b))
def a11 : List (Nat × Nat) := [(5,0xd621c407f83e01800ad), (23,0xd621c407c830015a051), (25,0x35887101fe0ce06002b413c010), (29,0x3880f907003681800af056827813a021), (38,0x35887102e00ff072030015a09e), (39,0x1ac43880ce066030013c07d02800a4040011), (43,0x1ac43880fd06002b413c021), (45,0xd6255404001f40e20610280124070030014808003e011), (72,0x3880ff07e838019e0c005782b413c09d), (90,0x35887101fe0e406002b413c029), (93,0x358858023c080030814009e03b01b808003e011), (102,0xeac7030b802000fa071028013c092030)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3610019c002c006703850019c0034006702410019c26b4006700990019c1ebc006702670019c0004006700d70019c00fc00670b270019c0dcc006702fd0019c058c006707850019c1f54006707b50019c18b400670bcd0019c309c006705310019c1dec0067036f0019c14ac0067079d0019c1e2c00670c150019c085c006703690019c2734006702650019c1e54006704650019c07e4006703350019c03d40067073b0019c09c413a5000d81e48003609b6000d81ba800360016000d860680036179a000d8298800360ef6000d82958003615ca000d8006800ce04d200338019800ee0076004b81b48012e0096004d84ad80136073e0b26801dc30340077000b001dc2f3400770531001dc313c00770c27001dc001c00770b57001dc0d8400770385001dc131c0077035f001dc2d5400770365001dc00cc0077003b0026c2ba4009b08490026c1fac009b00010026c1dec009b03730026c099c009b082b0026c2804009b0a270026c2b9c009b00af0026c02cc009b00ad04c54012e0792004b826d8012e06ea004b86068012e0016004b85728012e001a004b80198012e189e004b84248012e0002004b85e68012e184e004b81b98012e06e2004b81b78012e06da004b81338012e06d2004b82198012e0572004b85048012e04b6004b83f98012e1162004b82d68012e020a004b835e8135a00770849001dc08fc00770373001dc099c007703c9001dc136c00770847001dc315c00770099001dc289c00770777001dc20ac007704ef01b4400ce04d200338606800ce16ae003381b0800ce0016003381c2800ce000e0033811f800ce0002003385e6800ce184e00338298800ce0ef6003381b9800ce189e003381e4800ce09b600338049800ce011e0033830c800ce164a00338404800ce108e00338415800ce09760033862180da2001b0c4f0006c3034001b000b0006c2b94001b08490006c18e4001b03c90006c136c001b03750006c131c001b035f0006c2d54001b03650006c14a4001b0b570006c0d84001b03850006c183c001b03590006c001c001b00010006c2f34001b0c270006c14c4001b077b0006c0dcc001b03710006c0db4001b02670006c00cc001b000d001dc0da40077021d001dc00ec00970ae90025c012c009b0b270026c02a4009b004d0072c2b8c01cb004f0072c289c01cb0a9d0072c119401cb0b230072c026401cb09d105734013e0022004f80598013e015a004f826e8240a009b0c4f0026c3034009b000b0026c2b94009b0b270026c02a4009b0ae90026c0004009b079d0026c2124009b06390026c0dcc009b00070026c0bf4009b062d0026c0dbc009b036d0026c2f34009b05310026c091c009b09810026c106c009b0ae70026c1d94009b0aa50026c0bd4009b01950026c205c009b078b0026c085c1419004b80008012e000e004b81b98012e05fa004b81e48012e09b6004b86278012e1092004b80068012e06d2004b810e8012e0d42004b83ce8012e0016004b83168012e07a2004b81b78012e06da004b86068012e1432004b816c8012e066a004b80258013615c6004d83a28013602f6004d81798013614a6004d8511801360f72004d833a801360cee004d80c480136032a004d84ae801360f16004d80e581082009703c90025c136c00970c4f0025c21240097000d0025c0da4009703730025c001c009702fd0025c2864009701f90025c0cd40097073b0025c09c40097025b0025c1fcc00970c0d0025c002c009703750025c00ec00970ae90025c00040097079d0025c0db4009702990025c131c0097035f0025c2d5400970b570025c0d84009703850025c1fac00970bcd0025c14c40097077b0025c1bdc009706d50025c2b9c009700e10025c03a4009700f50025c041c009709bb05f2400ee189e003b8424800ee181a003b85ab800ee06c2003b8005800ee070a003b8003800ee047e003b85e6800ee184e003b8298800ee108e003b862b800ee0132003b83bb800ee18b2003b812d800ee14320b268019c313c00670c0d0019c002c00670ae50019c2124006703c90019c136c006703750019c2d5c006703610019c0e14006703730019c001c006702fd0019c000400670bcd0019c309c0067036d0019c14c4006702590019c024c0067008f0019c02340067004b0019c186400670b250019c2c9c00670ae70019c1c84006708090019c052c0067013f0019c12ec006709650019c032c0067025b0019c23fc006707750019c08f4128d000b81b98002e000e000b817e8002e0002000b83168002e06de000b80c58002e001600338019800ee1542003b8525800ee02c6003b8408800ee0f0a003b861d800ee09d6003b8521800ee0f2a003b80b881e0a0067000b0019c00bc006703c90019c136c006707c90019c0da40067036f0019c0bdc006703730019c00040067018b0019c1ec40067075b0019c001c00670a130019c0bf400670bcd0019c309c006703d10019c0db400670c4f0019c099c00670c0d0019c14c400670b570019c0d840067003b0019c00cc009b02e10026c0cc4009b07490026c2814009b08f10026c08dc009b078d0026c10ac009b025d0026c28ec009b004d0027c02d4009f00d50027c013c01cb07890072c2ccc01cb0b290072c1c8401cb0639002e40356028a0494805ac0dbc016b0a13005ac0b84016b03d1005ac0bdc016b0373005ac0bf4016b0a05005ac1e34016b0a3b005ac0cc4016b0a51005ac0c6c016b07c9005ac062c016b07b1005ac18b4016b0371005ac1204016b020f005ac3114016b0797005ac19dc016b0407005ac0f9c016b0493005ac078c016b01ab005ac0e34016b013901d840136179a004d86138013606da004d8627801360a62004d857a8013615da004d857880136147e004d805781b4a00670c4f0019c099c006700010019c001c00670a130019c002c0067003b0019c00bc006707b10019c1d6c00670bcd0019c309c006703710019c0db400670a4d0019c00cc009b00b50026c2ccc009b0b010026c013401ab00e7006ac03d40175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2950019c016c0067041b0019c2c8c00670aa50019c28bc006704fb0019c2714006701e10019c1e2c006701a7023a40036181a000d800580036098e000d81af8003616aa000d81b28003616ae000d81b080036070a000d83f58003606e6000d80038003605fa000d800080036179a000d8613800360a62000d83bd80036189e000d8133800360792000d826d800360502000d82958003606ea000d8006800ce0482003383d7800ce02c60033806b800ce0f6a003384d6800ce0faa003383c2800ce164e00338019800ee0632003b8134800ee0a7a003b84af800ee06d2003b8415800ee164a003b8514800ee01c204f08019c0f24006704db0019c0dd400670c4f0019c001c00670c0d0019c2d5c0067) (ReplayFast.packedGroup 2 0x6700010019c1e7400670c4f0019c2f34006705310019c30340067000b0019c0034006705350019c2ba4006700930019c0f24006704db0019c1f24006703690019c2d5c006703610019c0e14006707d50019c1fac006703730019c001c006702fd0019c18b400670c270019c1dec006703710019c0dbc0067036d0019c091c0067))))
def a12 : List (Nat × Nat) := [(5,0x6b10e203fc1800ad), (6,0x6b10e203fc1f00c0), (25,0x6b10e203fc1d80e4067830005201f), (39,0x2bf05840bc05002780f8076037018008003e011), (90,0x7101fe0f907803941c00cf05782b414009d), (106,0x1ca0cd05e02b415409d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f829a800be05ee002f8198800be14a2002f8026800be11ee002f8342800be005e005f81c28017e15d2005f85738017e0fd6005f83ea8017e0126005f83088017e00be008f81a68023e164e008f83448023e151a008f820d8023e09e2008f85ec82c9200bf000b002fc003400bf0c0d002fc14d400bf002f002fc2ba400bf0611002fc0dbc00bf0001002fc18b400bf0007002fc013400bf08f7002fc2b9c00bf0c4f002fc099c00bf0bcd002fc309c00bf0aa9002fc0cc400bf02f7002fc09a400bf03c9002fc136c00bf036b002fc14c400bf052b002fc28e400bf0a37002fc2c8c00bf03db002fc24c400bf01210299400be06de002f8000800be0c5a002f8003800be009a002f847b800be07a2002f8627800be04ce002f85e6800be184e002f8005800be1552002f8006800be0662002f81b9800be05fa002f817b800be14a2002f818c800be0a62002f81e4800be0502002f8295800be09b6002f81b5800be0732002f8606800be0ef6002f83ad800be05c2002f80178017e0e92005f85028017e00b6005f81b48017e0d66005f802b82f2a00b70373002dc062c00b7036f002dc0bdc00b702fd002dc1ef400b706b7002dc28dc00b70a17002dc05b414f5005786138015e0a62005782958015e07920057861c8170a009b000d0026c14d4009b000b0026c001c009b00010026c092c009b0bcd0026c309c009b0c0d0026c14c4009b077b0026c313c009b0b570026c0d84009b004d002bc0e1400af0ae9002bc1f5400af0a8705444013607a2004d800380136189e004d813380136179a004d8613801360016004d855480136001a004d81988013606e6004d817e8013606de004d817b8013614a2004d829a801360632004d8000801360c5a004d81e48013609b6004d81708013611e2004d8502801360d7e004d8359801360f7a004d84f680136142e004d83c6801360272004d8109801360cea004d80ac80136030601a48006c0dc4001b036d0006c0f24001b04db0006c002c001b036b0006c017c001b0bcd0006c14c4001b02810006c313c001b02670006c309c001b0aa90006c14ac001b03990006c001c001b00010006c18b4001b0c0d0006c1dec001b03730006c0dbc001b05ff0006c0dd4001b042f0006c1d0c001b09770006c157c001b000d0026c1ebc009b00330026c2c94009b0c190574400ce02c600338199800ce096e0033818c800ce05fa00338170800ce0f7a0033850b800ce085a003384f5800ce0286003380b7800ce0f1a00338342800ce02ae03f08006c313c001b02670006c2f34001b0c270006c002c001b0aa90006c1d0c001b00070006c10bc001b055f0006c0f24001b04db0006c0dd4001b02690006c0dac001b023f0006c3034001b05310006c14ac001b0b570006c3174001b000d0019c2c9400670ae50019c2a7c15d1000d85ab800360792000d829580036179a000d829880036181a000d862780036184e000d826d800360016000d81b580036000e000d811f8003604ce000d85548003604d2000d862e80036085e000d83a18003606e6000d819980036096e000d81b68003606ea000d807c800360632000d81b88003600be000d8140800360732000d83bd8003605c2000d83de800361082000d802b8003611e2000d84f58003604f2000d852b800361546000d83c68003608d2000d85e08003604ba000d80928003614d2000d845b8003615ea000d832a82bb2001703730005c001c001702fd0005c000400170bcd0005c309c00170c0d0005c14c40017077b0005c313c001702670005c0f24001704db0005c14ac00170b570005c0d840017000b0006c0e14001b07eb0006c0034006705350019c1f2400670ae90019c1f54006703690019c024c006700330026c0904009b0bdb0026c26b4009b0b270026c012c009b07f10026c12ec009b00cf0026c038c009b00e10026c03a41371004b81b98012e05fa004b80b18012e0f0a004b829a8012e17b6004b81b78012e0422004b83e48012e05ee004b83168012e07a2004b81b88012e179a004b83ce8012e148e004b83c58012e0836004b80c28012e149201a48019c313c00670bcd0019c14c400670c0d0019c002c0067000d0019c14d400670ae90019c024c006703c90019c136c006707c90019c0da400670b570019c0d84006703850019c1f540067036f0019c0844006702f70019c14a40067060f0019c0d64006700070019c000400670c270019c1dec006703710019c0db4006702670019c2b94006706390019c00cc0097003f0025c2c9c009700a90025c013c00970a3f0025c119400970b230025c097c0881003f81e8800fe06de003f817b800fe06e6003f817e800fe0662003f8528800fe0a6a003f8316800fe179a003f8107800fe0cee003f8501800fe0836003f816e800fe140e003f8101800fe147a003f8414800fe140a003f832581e1a00670c0d0019c002c00670ae50019c18e400670c4f0019c2f34006705310019c0034006705350019c2ba4006700930019c0f24006704db0019c1f24006703690019c2d5c006703610019c0e14006707d50019c0dbc006702110019c131c0067035f0019c2d54006705290019c183c006703590019c0dcc006700070019c0bf4006700010019c309c0067077b0019c0dc40067036d0019c14ac00670033001fc2c9c007f00a9001fc013c007f0627001fc28fc007f00bb001fc0cf4007f092d001fc2c8c007f00e7001fc0274007f0b25001fc2034007f00cf001fc133c007f0ae3001fc1e34007f017b001fc1aec007f0205001fc27540fad00338606800ce001600338572800ce189e003385e6800ce0a6200338006800ce0a6a00338574800ce0126003381e4800ce09b6003383e4800ce06d2003385ab800ce06c2003381c2800ce0faa00338263800ce06be003385aa800ce0fd6003381b9800ce000e0033817e800ce000200338613800ce0ef6003381b6800ce04ce0033801d800ce09760033814a800ce00b600338019800fe1646003f851a8210a00770bcd001dc27241489) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f813f800be04fa002f85e6800be0a62002f85a9800be04b6002f85bc800be1066002f82f2800be0376002f85aa800be1852002f8434800be0df204c08006c0934001b0b570006c0d84001b035d0006c313c001b00010006c001c001b0b590006c099c001b0bcd0006c14c4001b072b0006c1cb4001b06130006c2d54001b0c230006c0d94001b05e90006c1a4c001b04c90006c19e4001b014101c94002e181e05b68003c21d40fa1000186278000604ce000186068000607920001826d80006179a000182988000616ae000181b08000606de000181b98000607a2000183bd80006184e000180008001e0c5a000780038002e05fa000b80058003606d6000d8554800360632000d818d80036001a) (ReplayFast.packedGroup 2 0x9b00010026c09fc009b02db0026c1264009b06830026c223c009b0b590026c1e4c009b0c4f0026c099c009b0bcd0026c1e5c009b09550026c10a4009b02f90026c242c009b05bf0026c1814009b04910026c0734009b01cf0026c19e4009b078b0026c079c009b01930026c0ca40a49002f8000800be16a2))))
def a13 : List (Nat × Nat) := [(0,0x1ac43880c0), (3,0x174838a0ad04f02700c2021), (5,0x1d58e0617007202000fa079038814009e030), (6,0x6b10be030015c0ad054027813809104001f40e8031), (23,0x6b108f03541980c005b02b815a09e04880c404001f), (25,0x2000fd07282f81760b705782b413e09d), (29,0x7101fe0f9072038019e0c005e02bc15209e), (31,0x3880ff07c83941c00cf06002bc15809d), (37,0x3880ff07c83901c00c005782b013e09d), (38,0xd620ff07c03901a80c005d82c015c0ad0548278138091), (43,0x6b10e203c00fe07d0370140060029), (45,0xe203f81fa0f907a03c01cc0e006a02bc15a0a404f827412a084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f85828023e0462008f809b8023e1676008f80518023e0bae008f801280de2005f000d0017c2d5c005f03610017c0d74005f0c4f0017c0004005f00070017c2f34005f05310017c0f24005f04db0017c0dd4005f01270017c2d44005f008d0017c09f4005f02670017c14ac005f0b530017c2244005f002f0047c0d04011f06ab0047c017c011f024d0047c0104011f00f50047c277c011f00cb0047c03241671004185e6801060a62004186278010607920041826d8010606ea00418093801060002004185a880106011a004181338010616a60041847d80106114a004182ef82c3a005f00010017c313c005f02670017c2d4c005f0b510017c2244005f000d0017c0c0c005f0b570017c0d84005f035d0017c001c005f0b590017c1e4c005f027f0017c01c4005f00b10017c02cc005f008f0017c0934005f001f0017c0b6c005f002f0020c200c008300410049c19e4012703370049c18f4012700930052c1e5c014b03070052c2554014b07f70052c30ac014b0c3d0052c10a4014b094b0052c1e2c014b07bd0052c071c014b03df0052c0cbc03cd009380008024e189e009381338024e16a6009385a88024e1122009385ab8024e06c2009381ae8024e000e0093813f8024e04fa009385e68024e0a62009385bc8024e0bca009380dd8024e0fb6009386148024e169a009382a482c3a005f0b570017c0d84005f035d0017c313c005f00010017c001c005f02670017c2d4c005f0b510017c2244005f00710017c02c4005f008f0017c007c005f024d0017c02cc005f027f0017c223c005f002f00264007e049a001f85ab8007e06c2001f81ae8007e189e001f80008007e000e001f85ac8007e04ce001f85e68007e0a62001f83958007e0e5a001f83f58007e0c26001f85aa8007e06ca001f82f48007e0ce2001f83498007e0992001f833c8007e0726001f80518007e0462001f809b8007e0bae001f800f80de2011f0b570047c0d84011f035d0047c313c011f00010047c001c011f02670047c2d4c011f0b510047c2244011f00710047c03d4011f0bcd0047c14c4011f03c90047c136c011f03750047c049c011f008d0047c09f4011f052b0047c274c011f05c70047c277c011f0a1f0047c279c011f00cb0047c2c0c011f00410047c06740099007185e6801c60a6200718627801c607920071826d801c606ea00718093801c60002007185a8801c6011a00718133801c6114a007184b382c42001b0b570006c0d84001b035d0006c313c001b00010006c001c001b0b590006c1e4c001b0bcd0006c14c4001b03c90006c136c001b03750006c049c001b0b510006c0234001b027d0006c099c001b052b0006c2d4c001b03690006c10cc001b0b830006c02c4001b00b30006c03d4001b00c10006c0414001b01130006c002c001b000d0038c01c4011f00530047c2ddc011f04bf0047c0e1c011f0ae10047c11ec011f09150047c2d54011f035b0047c2244011f02790047c17a4011f06290047c1794011f0bff0047c094c0edd007185e6801c60a6200718627801c6024e00718000801c616a200718133801c616a60071857b801c615fa007185b8801c615ea007185b1801c611220c248006c0f24001b052b0006c2f34001b05310006c0004001b0b510006c313c001b008d0006c136c001b03750006c049c001b03690006c2d5c001b03610006c0d74001b00070006c09f4001b0b830006c03d4001b000b0006c0934001b01130006c0ae4001b000d0038c094400e302fb0038c017c00e300710047c2cd4011f0c230582401c60002007185a8801c6189e00718133801c6179a00718298801c616a600718448801c60a8a0040802fc2d5c00bf0361002fc0d7400bf0c4f002fc000400bf0007002fc2d6400bf0267002fc12cc00bf0141002fc07ac00bf067901c940106016600418058801060002004185a88010604fa00418627801061622004185838010616160041800a8010600c208948006c2f34001b05310006c313c001b03c90006c136c001b03750006c049c001b03690006c0ae4001b00010006c2d44001b008d0006c2d5c001b03610006c0d74001b00070006c09f4001b0b830006c044c001b052b0006c03d4001b000b0006c003400830041002fc2cd400bf02a3002fc029400bf0915002fc308c00bf05ed002fc0e8400bf02b1002fc2c1400bf052f002fc09ac0f51004181e4801060a56004185e6801060a62004180008010616a20041862780106011a0041826d8010606ea004180938010606d2004185ab8010606c2004181ae80106000e0041813e8010617060041807a801060016004181268010604ce004182198010616b20041813f8010600be00418401801060cf200418020801c60282007180f580e4a008300010020c2d640083027f0020c0f240083052b0020c2f34008305310020c2d4400830c4f0020c0234008301270020c03d40083000b0020c0934008308030020c19e4008302b90020c044c0083000d0020c2d5c008303610020c0d74008300070020c1e4c008302670020c010400e307970038c255400e307f70038c0c1c00e304290038c30fc00e30c3d0038c0be400e3043d0038c1e2c00e307230038c1dbc00e3032d00f34010605b6004181e4801060a56004185e6801060a62004180008010616a20041862780106011a004180938010601ea0041800580106049a004180898010601660041815c8010604fe0041813e8010616a60041812d8010616f2004182f2801060376004180178010616aa004185a680106100a004184348010616ba004184888010606be0041862480106158e004181d2801060a5e004181ab8010618360041807d80106008200718038812a200bf0bcd002fc14c400bf0c4f002fc0f2400bf04db002fc0dd400bf0127002fc0ae400bf0001002fc2d4400bf008d002fc2d5c00bf0361002fc0d7400bf0007002fc09f400bf0b83002fc044c00bf052b002fc03d400bf000b002fc003400bf024d002fc02cc00bf027f002fc223c00bf004d002fc06fc005d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3c90026c136c009b03750026c049c009b00010026c2d44009b008d0026c09f4009b052b0026c2d4c009b09d30026c2384009b09df0026c287c009b06ff0026c0374009b0af30026c2c44009b0b690026c2c1c009b02b50026c168c009b083f0228400be16ae002f81b0800be06ba002f8627800be0002002f8003800be179a002f8298800be0792002f826d800be06ea002f8093800be16b2002f85a8800be04fe002f813e800be04ce002f8017801360c2a004d85b28013615c2004d859a8013606b6004d806d8013606be004d85aa801360bd2004d8314801360ce2004d82f2801360d26004d833c801361802004d80588013601ea004d860e80136049a004d83958013600be004d81c980136009a) (ReplayFast.packedGroup 2 0x49c313c012700a30049c00040127063d0049c0f2c01270bcd0049c14c401270b510049c0234012707710049c09ac0127052f0049c03440127007b0049c1174012702310049c0024012700050049c173401270b710049c2dec012703b90049c0644012705e90049c08ac0ce9008f85798023e00a60b068026c2f34009b05310026c313c009b))))
def a14 : List (Nat × Nat) := [(6,0xd620ff07e03e01c80c005702b413c09c), (15,0x35884701980c005702b415009e04e024406201f), (23,0xd620ff07c03901800ae0568278138091), (32,0x35885801f00c806002700bc020), (38,0x6b10b804b82200f807203301800ae04e0240060020), (47,0x35883341800b00568278138091), (56,0x35885801f00cc06002700bc020), (71,0x3301800ae04801c4098031), (73,0x35885301fa0e406002ec1600ad052024009a01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43819b8010e16b2004383c98010e10d6004386278010e024e004380468010e0146004380218022605b600898363802260f16008981bd80226124e008980bf8022601a20089803d802260bf60089822e8022604da0089800480226000a008983848022616f60089857880226025a03788021c2f34008705310021c313c008701270021c000400870b510021c14ac008703c90021c0f2c0087039f0021c222c0087008d0021c09f4008700430044c0024011300890077c196c15dd00e5800080396189e00e581338039616a600e585a880396112200e5807a80396179a00e5829880396079200e5826d8039606ea00e5809380396011a00e585ac8039604fe00e582958039615e600e585888039616d200e5826480396161600e581b2803960dd600e585aa8039604a600e585ca8039606be00e584f08039611ce00e5802a8131200e30bcd0038c14c400e30c4f0038c049c00e300010038c2d4400e3008d0038c09f400e3052b0038c0f2400e3024d0038c066400e309d30038c277c00e30a1f0038c032c1605002180068008616ae002181b08008606ba00218627800860002002180038008616b2002183c98008604ce002180cd800860296002184358008600be0021801780086016200218010801c616ca0071859a801c6167600718582801c601460071819b801c60c7a00718595801c607ba007180f6801c6072600718118801c6026e007182eb801c6004a03788010c00340043019b0010c017c00430b570010c0d840043035d0010c313c004300010010c001c0043002f0010c03d4004300710010c0414004300b30010c02c400430b590010c1e4c0043086b0010c2f34004305310010c0f24004304db0010c0dd4004301270010c2d440043027f0010c099c00430b530010c2244004300b90010c038c0043089f0010c10a4004301350010c2504004300210072c0cdc01cb063d0072c039401df00430077c2d9c01df0b0f0077c2cc401df099f0077c0f7401df089705a34010e179a004382988010e189e004380938010e0002004385ac8010e0146004382c88010e0bae004385a68010e169e004385a08010e0046004382f48010e008600ef842a803be112e04c08072c14ac01cb0bcd0072c14c401cb03c90072c000401cb0b510072c0f2c01cb039f0072c313c01cb008d0072c2d6401cb027d0072c08c401cb00890072c17cc01cb065b0072c07b416b50021800080086189e002181338008616a6002185a8800861122002185ac800860f26002180cd8008610d6002180a58008604fa002185888008616d2002182648008616160021801080396053e00e581b28039606aa00e585aa803960fb600e584cf80396112a00e582608039604a600e5844b80396069e00e5832780396057e00e580c78209a01c70b590071c2d4401c7027f0071c09f401c70b530071c2de401c708330071c179401c701bb0071c225c01c70b550071c2d3401c708690071c267c098100b98000802e6189e00b98133802e616a600b985a8802e6112200b98017802e6017200e380588038e079200e3826d8038e06ea00e385ac8038e179a00e382988038e06d200e382198038e057200e38071803960f2e00e584678039601ca00ef832f803be0a8a00ef815082cc201cb02b90072c2f3401cb05310072c313c01cb01270072c000401cb0b510072c023401cb027d0072c2c4401cb0b0b0072c2c2401cb06370072c24ac158d00e3815c8038e179a00e382988038e189e00e380938038e000200e385a88038e011a00e385ac8038e04b600e384198038e0bca00e3844b8038e16aa00e385a68038e098200e3849582b1a00e3019b0038c2f3400e305310038c313c00e303c90038c136c00e303750038c049c00e300010038c2d4400e3008d0038c09fc00e3027d0038c14ac00e30b530038c274c00e308e10038c277c00e305c70038c287c00e305bd0038c032c00e300c90038c279c00e30b030038c2bac00e302db0038c0f040bd5002f85e6800be0a62002f8627800be0792002f826d800be06ea002f8093800be0002002f85a8800be04ce002f85a9800be11f6002f829b801c2001b0b570006c0d84001b035d0006c313c001b00010006c001c001b0bcd0006c14c4001b03c90006c136c001b03750006c049c001b0b510006c09fc001b027d0006c0034005f002f0071c038c01cb06150072c2bd401cb0ae10072c0d6c01cb00530072c036c01cb035f0072c2d5401cb05d50072c18a401cb0c1d0072c03d417f900e381818038e079200e3826d8038e06ea00e380008038e16b200e385a88038e04fe00e3813e8038e189e00e381338038e179a00e385a98038e112200e380548038e068200e381068038e037e00e380208038e0f2e00e380568038e01ea00e3805b8038e01ba00e381268038e0d9a00e383578038e05b600e382ee8038e0bb600e381f18038e059a00e3833d8038e03be00e3807180396091200e5818e80396043600e581f6803960ed600e581748127a01c703030071c083401c702db0071c0f8c01c7067b0071c1e4c01c707a50071c1cec01c701cb0071c0ba401c7039100f340376179a00dd829880376189e00dd809380376000200dd85a880376011a00dd813e803760a5600dd81e48037613a600dd84708037613be00dd82e3803760a5e00dd80648037601ba00e3815a8038e161e00e385788038e165a00e385b78038e0b4600e3841f81142015300010054c313c015302670054c2d4c01530b510054c22440153027f0054c09f401530bcd0054c14c4015300710054c02c4015300b30054c02b4015300f50054c02dc015300bf0054c01340153024d0054c2ddc015306cd0054c0b6c0153008f0054c18f40153006b0054c028c015300930054c0294015300610054c014c01530925059e401860002006185a880186180a006186278018604ce006185a98018611220061857b8018616f60061857c8018600c2055c8052c0004014b027f0052c09f4014b0bcd0052c14c4014b05e50052c06ec014b0b710052c014c16b9) (ReplayFast.packedGroup 3 0x43813e8010e005e004380588010e015a0043807a8010e00e2004384358010e0086008985b28022615ea0089859a802261676008985828022600120089814f80226066e008982718022612e2008982728022616560089802a802260ac60089811b8022611120b328021c000400870b590021c1e4c008703c90021c136c008703750021c00bc008700f50021c01c40087086b0021c0414008700bf0021c02cc008700b10021c2d440087027f0021c09f4008700b90021c0394008703370021c18f40087006b0021c3014008700430044c184c01130b0f0044c0d6c011303dd0044c225c1709004382958010e179a004382988010e0792004380008010e16a2004381e58010e073e004381bf8010e0c7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc4f0020c0f24008304db0020c0dd4008301270020c000400830b510020c099c00830b530020c23ec0083053700204010e189e004381338010e0042004381fb8010e001a004385ab8010e06c2004381ae8010e0002004380038010e16b2004383c98010e179a004382988010e07920043826d8010e06ea004380938010e16a2004380468010e04fe) (ReplayFast.packedGroup 0 0x830bcd0020c14c40083))))
def a15 : List (Nat × Nat) := [(6,0x6b107f83e01c80c005702b413c09c), (16,0x6b107f83e01c80c00568278138091), (23,0x1ac42c00f80660300138020), (32,0x1ac42c00f80640300138020), (33,0x6b107f83e01c80cc06002b413c09c), (48,0x6b108f03501800ba05702400a802000f8074020004), (56,0x6b10b803901980c005882bc15a079), (82,0x1ac41aa0cc06002b8120031), (84,0x35883f41f00e4066030015c0ad04e024004001f), (110,0x6b10b804b82200e4064030015c09c04801e4060020), (113,0x1c508f03fc1c80d506603001740b0057817804001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7580f6801d602620075833c8100a002b0c4f000ac0004002b0b51000ac09f4002b027f000ac01ac002b0537000ac14ac002b0bcd000ac14c4002b03c9000ac0f2c002b039f000ac18f4002b013d000ac0c04002b0b59000ac1e4c002b0015003ac200c00eb0679003ac01d400f302db003cc125c00f30519003cc196400f30271003cc0cac00f302d3003cc17ec00f3078b003cc0f9400f30561003cc09b400f30797003cc1fdc00f308fd0183401d60002007585ac801d60cf2007585a8801d604fe007585e6801d60a62007585ab801d60e5600758396801d60cd6007585aa801d6169e007582f2801d60d260075830f801d60a7e00758201801d6047208a6800ac0004002b027f000ac2d64002b086f000ac05e4002b0b51000ac2f34002b0531000ac01d4002b0b55000ac0d7c002b04bf000ac1cb4002b035b000ac005400f3088f003cc185c00f306330260401d604fe007585ac801d610de007580bc801d6027a007582f4801d60bca00758349801d60c3e0075833c801d60806007584cc822ba00cf0bcd0033c14c400cf0c4f0033c049c00cf00010033c2d4400cf008d0033c09f400cf02670033c14ac00cf03c90033c2d4c00cf0b050033c2c1c00cf04c90033c2c7c00cf08910033c036c00cf00150033c0d9400cf029d0033c026400cf06330033c2d5400cf06610033c2c2400cf035f0033c306c00cf033f0033c113c00cf072d0033c09c4092d003585e6800d60a6200358627800d6024e00358000800d616a200358046800d604fa00358295800d6079200358126800d6033a003582e3800d617c2003584ef800d6143e0035806582c0a00530bcd0014c14c400530c4f0014c049c005300010014c2d440053008d0014c09f4005302670014c2d4c005308fb0014c226c005305370014c02640053033d0014c259c00530b1f0014c098c0739001b80008006e16b2001b83c98006e179a001b82988006e189e001b80938006e16a2001b80468006e04fe001b813e8006e04ce001b82958006e0792001b85ab8006e06c2001b81218006e10ea001b83c08006e0d3e001b816b8006e06b6001b81af8006e16aa001b81b28006e0bd2001b82ea8006e0c52001b83388006e0bca001b81cf8006e0a6e001b86038006e00ce001b830f8006e0992001b80218006e16fe001b84448006e0712001b81c18006e0196001b80348006e10d6001b85a78006e0052001b801a8006e0036007585bd801d601ea00758060801d6020a00758227801d610aa00758042801d601a200758130801d601160075832b801d6110e0075803a80d5a00530bcd0014c14c4005300cb0014c313c005301270014c000400530b510014c2d9400530af50014c01540053088b0014c03a4005301070014c1f94005308550014c0d5c0053026104434006e0002001b85ac8006e0f96001b81298006e179a001b82988006e0196001b81218006e16fe001b86278006e16a2001b829b8006e0a56001b81e48006e073e001b81bf8006e05ae001b843a8006e0f26001b80938006e011a001b813f8006e04fa001b81338006e09b6001b801a8006e1716001b85bd8006e06d2001b803c8006e0bf6001b80738006e020e001b842a8006e04c2001b80148006e110e001b822b8006e00360356803cc09c400f30087003cc034400f30463003cc0dec00f3025f003cc1b1c00f3018f003cc086c00f3041d003cc0b9400f30705003cc075c0d1d006985e6801a60a6200698065801a616aa006981b2801a6099200698000801a60c3e00698627801a616a200698314801a60a6e006982f2801a60baa006982f4801a605ae00698180801a6024e00698046801a6049a00698038801a601d200698078801a6020e00698354801a610aa00698297801a604c20069803c801a6013600698068801a6110e0069822e801a60cea00698118801a609da00698218801a6169e0069811e801a6021204ac8033c000400cf035f0033c2d5400cf05e50033c18a400cf037d0033c313c00cf0b510033c14dc00cf02d70033c0c0400cf0bcd0033c14c400cf01270033c023400cf027f0033c09f400cf03c90033c136c00cf0b570033c095c00cf01450033c221400cf05cb0033c193400cf02630033c07ec00cf00970033c130c00cf03690033c118c00cf02b90033c041400cf01130033c162c00cf05830033c093c00cf02990033c2d3c00cf0b8f01c44010e0a56004385e68010e0a62004381e48010e0002004385a88010e189e0043843a8010e0d3e004381ad8010e06be004385aa8010e0baa004381cf8010e0bca004382f48010e06ca004381338010e0f020043816b8010e0486004380938010e011a0043813f8010e16ae004381b08010e0c3e004382648010e107a004385bf8010e07120043814c8010e0042004383668010e07060043828b8010e1116004380658010e10e6004383208010e020e004381168010e0522004381fc8010e04be045e8010c0b6c00430c0b0010c04cc0043069d0010c0c240043040d0010c0744004304850010c0b240849000d80008003616b2000d83c9800360792000d826d8003606ea000d85a88003604fe000d813e80036189e000d85e6800360a62000d85ab8003606c2000d81ae80036000e000d8006800860042004380218019e0682006782598019e037e006780208019e01620067807a8019e017a006780828019e0112006784358019e112e006783e58019e04a600678033801a61686006985b2801a615ea0069859a801a6167600698595801a605320069804b801a6019200698034802e60b1600b984b4802e60526058e8033c02cc00cf00010033c2d4400cf027f0033c09f400cf0c4f0033c099c00cf0b530033c224400cf00b90033c01a400cf00670072c301401cb0b850072c0d6c01cb0bff0309402e6189e00b98578802e616de00b98597802e618e20b0e8044c2f34011305310044c313c011301270044c000401130b510044c02340113027d0044c14ac011303c90044c0934011301990044c277c011300cb0044c03241671) (ReplayFast.packedGroup 3 0x3183cb800c601b6003185aa800c600620075848f801d60cde00758581801d604ea0075810c801d60196007582fb801d60b8206528018c2f34006305310018c000400630b510018c2c1c006300db0018c2c14006300110018c2da400630c4f0018c02340063027d0018c08e4006301530018c115400630b090018c00c400eb0b99003ac2fec00eb085704eb4005600360015818080056179a0015829880056189e00158093800560002001585ac8005616a20015813f800560a56001581e48005616ae0015809e800560052001580598005601ea0015808280056006a001584378005602f20015803380056066e001581e580056073e0015844580056002a0075830a801d6165600758395801d607ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x318627800c607920031826d800c606ea00318093800c60002003185a8800c6011a003185ac800c604fe0031813e800c604ce003185a9800c611f60031844d800c60bbe0031829b800c604be0031804c800c617e20031819e800c612ce00318130800c6054e0031847c800c615e600318583800c6011e0031858f800c60b9600318575800c60f1a) (ReplayFast.packedGroup 0 0x3185e6800c60a62))))
def a16 : List (Nat × Nat) := [(6,0x35883fc1f00e406002b413c09c), (10,0x1ac41fe0e4066030015c0ad04f0274122079), (13,0x6b107f83901800ad04f02740f2021), (16,0x1920c505c02d815a0a90500278132094), (20,0xd62160066030017809d04882300f2020), (24,0x1ac42c00ff07c03301800ae04f0274120020), (26,0x35885c01980c005882b4122079), (33,0x6b1066030015c0ad04f02740f2021), (51,0x6b10bc05c023c0e406603001780ae056827813009104601e4098020), (52,0xd6263507203301800b105782b414009d04c81e406e029), (68,0x35885c01900c005882bc15a079)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb09007fc08b4129d00fd800d803f6060200fd85e6803f60a6200fd8627803f6024e00fd8000803f616a200fd8046803f616b200fd813f803f6181a00fd8295803f6079200fd85a9803f6033600fd809e803f6005200fd8437803f6016600fd807a803f602f200fd8077803f60c3e00fd8402803f6012a00fd85aa803f6073e00fd8123803f6186e00fd824b803f60a3200fd81af803f60d0600fd8138803f6113200fd8227803f604da07088077c2d6401df014b0077c066c01df027f0077c09f401df03dd0077c06ec01df01ed0077c225c01df08af02f9402560002009585ac802560f26009580cd8025610d60095818080256189e009585e6802560a62009585a880256011a0095813f8025604fa00958295802560792009585a9802560c3e00958402802561062009585ad8025616aa009581cf802560a6e0095832d8025606be009581388025606b60095824d802560c2a009581718025605ca009581778025601c607dc800ac0f24002b04db000ac0dd4002b000d000ac006c002b0301000ac0004002b0b59000ac1e4c002b0bcd000ac14c4002b0c4f000ac049c002b0b51000ac0234002b027f000ac09f4002b052b000ac0054012b0257004ac0d04012b0145004ac06fc012b0797004ac03bc012b0095007ec02b401fb00f5007ec02dc01fb00f1007ec03ec01fb02db007ec0f8c01fb0271007ec274c01fb00e5007ec175401fb05cb007ec0e7c124500fb85e6803ee0a6200fb8627803ee024e00fb8000803ee16a200fb8046803ee04fa00fb8295803ee079200fb8366803ee13be00fb8065803ee01920b388078c2f3401e305310078c313c01e301270078c000401e30b510078c023401e3027f0078c09f401e3052b0078c0f2401e3024d0078c109c01e305c70078c2f8401e309df0078c238401e302db0078c0e7c01e3052f0078c09b401e300c90078c16f401e30c1d0078c0ad401e30b2d0078c2bc401e30b6f0078c2d5401e30baf0078c275c01e304c10078c08b401e302f30078c06040849009580008025604fa0095813f80256037e009580a2802560966009581a0802560602009585e6802560a62009586278025607920095826d8025606ea009580938025616a2009580468025604ce009585a98025611f6009585c1802561136009582ef8025606d20095812f8025601320095804a803c6041a00f180fd803c6163a00f1825e803c605ae00f1838a803c601e200fb8213803ee07c600fb8336803ee05de00fb8112810fa01e308df0078c0be401e302d30078c19d401e301290078c054407f900ef80a2803be000200ef8259803be068200ef812b803be060200ef81e4803be09b600ef81ba803be16b200ef813f803be03d600ef833c803be006200ef807a803be00f200ef841d803be080600ef8116803be010a00ef8052803be05b600ef824b803be0f5200ef82b8803be0d0600ef82ed803be03ba00ef8169803be03ce00ef81a880e52014b00010052c2d44014b027f0052c09f4014b0c4f0052c099c014b0bcd0052c14c4014b0b570052c2d4c014b072b0052c1cb4014b06150052c185c014b0b550052c2244014b05a502e5402160002008581a080216179a0085829880216189e008580938021616a2008580468021604fa008581e48021609b600858295802160016008584ef8021606d2008580658021601920085835582ce200f30bcd003cc14c400f30c4f003cc049c00f30001003cc2d4400f3008d003cc09f400f3052b003cc0f2400f3024d003cc067400f309df003cc032c00f300c9059c400c60002003181a0800c6179a00318298800c6189e003181e4800c609b6003181ba800c6024e003185a8800c6011a0031813e800c604ce003185a9800c611f6003185c1800c61136003182ef800c606d20031804c800c60d720b1c800ac0f24002b04db000ac0dd4002b000d000ac006c002b0bcd000ac14c4002b0c4f000ac049c002b0001000ac2d44002b052b000ac005400630031003cc02cc00f300ad003cc03d400f300b7003cc01d400f300790042c0f2c010b039f0042c222c010b00850052c2bd4014b0053057040216179a008582988021607920085826d8021606ea0085800680216002a0085800d8021600620085807a80216189e00858093802160002008585a88021601660085805680216016e0085803a8021600f200858295802160796008581cf802161116008580728021604fe0085836680216066e008580428029616b200a583c980296014a00ef83cb803be017200ef8068803be07ba00ef813e803be00d600ef829b803be0c7a00ef8603803be011a00ef8133803be01d200ef8029803be16d600ef856c803be186200ef85ce803be168a00ef837d803be04a600ef81d6803be167a00ef813a803be043a07c28074c2d5c01d303610074c0d7401d30af70074c159401d3063301e94039616aa00e585b88039600a604be8068c0b6c01a3083d0068c04cc01a3094b0068c18ec01a304230068c0b2401a301d1048f402e607ba00b9816d802e6060200b985ac802e604fe00b98179802e60bb200b9831d802e6187e00b984f1802e605a200b9809c80eaa010b00010042c2f34010b05310042c2d74010b00530578401e6179a00798298801e6189e00798093801e60002007985a8801e6011a0079813e801e604ce00798295801e60792007985a9801e615e600798582801e616d200798583801e6099200798047801e60022007985fd801e613ae00798448801e601b6007981b2801e60b8e007984ef801e611c20079847a801e60bee007985aa801e604da007982de801e604a6007985cc801e61606007982a882c2200eb0bcd003ac14c400eb0c4f003ac049c00eb0001003ac2d4400eb008d003ac09f400eb052b003ac0f2400eb0b53003ac093400eb0427003ac171c00eb0be1003ac277c00eb08e1003ac0b6c00eb039f003ac264c00eb0a1f003ac1fb400eb05bd003ac261c00eb0af3003ac2da400eb0b07003ac0ad400eb0559003ac2ebc00eb022d003ac123c1611) (ReplayFast.packedGroup 3 0xff8627803fe024e00ff8000803fe16a200ff813e803fe0a5600ff81e4803fe16a600ff830f803fe100a00ff85ad803fe16e200ff81cf803fe00aa09948073c0f2401cf04db0073c0dd401cf000d0073c005401cf00fd0073c006c01cf0bcd0073c14c401cf0c4f0073c049c01cf00010073c2d4401cf008d0073c2d6401cf027d0073c099c01cf052b0073c2d4c01cf08fb0073c2e0c01cf089b0073c14dc01cf03690073c097c01cf00990073c2fc401cf033d0073c259c01cf02610073c0a9c01cf08f90073c2c1401cf0b690073c2c7c01cf0af30073c1e3401cf09410073c004401cf0b030073c032c01cf00550073c277c01cf00e7007fc038401ff0453007fc1ad401ff09d7007fc094c01ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b80358042e0a6e010b80858043600aa010d85998043616da010d85a08043611d20b488085c2dec02170af50085c2be40217099f01e94040e15e60103802a82c0a02030bcd0080c14c402030c4f0080c049c020300010080c2d440203008d0080c09f40203052b0080c0f24020309df0080c274c020300cb0080c287c160500ff85e6803fe0a62) (ReplayFast.packedGroup 1 0x6b8000801ae16b2006b85a8801ae04fe006b813e801ae189e006b85e6801ae0a62006b807f801ae07ba006b844b801ae0202006b8081801ae0c7a))))
def a17 : List (Nat × Nat) := [(10,0x35883fc1f00e406002b815a09e), (24,0x35885801f00cd0600274122020), (53,0x1ac42e011e07f83901980c005d02c015e0a804f02400f2020), (58,0x6b10b804b82200e406603001620ae05682400f2020), (60,0x35885c01900c005882b4122079), (66,0x6b10b8039019a0c005682440f2030), (74,0x35885c023c0ff07203301900c005782b415009e04e8244100020), (82,0x1ac41800ae054027813007902600c4040008), (92,0x1c507703901bc0c905b82c015c0ad054827813a090), (104,0x3c01980c906282d81600ae05682a413a099), (114,0xcbc0c005702400e2031), (115,0x6b10b003fc1f00e4066030015a09e), (116,0x4781800b6057026012005e010007c02000e), (119,0x38a0ff072032415e0ad04f026012208c), (120,0x6b10b804b82200e406403001620ae05682400f2020), (125,0x35885c01900c005702a0120079), (126,0x1ac41fe0e4066030015e0ad04f0274122079), (127,0x35885c01980c806002a0120079), (128,0x35885c01c80cc06002a00f2030), (129,0x3301800a804801c4098031)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2386278008e000e002385a88008e07920023826d8008e001a002381b58008e014e002385e68008e0a620023806c8008e06ea002380938008e04fe0023813e8008e04ce002380178008e0162002380598008e02420023807a8008e00e2002380118009e07ba002780dd8009e0f96002781298009e172e002782a58009e0942002785aa8009e09820027807b8009e06be002783438009e06b6002785a68009e0c2a002783098009e0c6e002783748135a00470b570011c0d840047035d0011c313c004700010011c001c00470b510011c2f34004705310011c036400470b590011c09fc0047027d0011c2d4c0047061f0011c21a400470b550011c0d7c0047035b0011c1fac004706150011c184c004707db0011c2484004704c10011c1a1c00470b610011c018c1129001f85ab8007e06c2001f81ae8007e189e001f80008007e000e001f85a88007e0792001f826d8007e001a001f81b58007e014e001f85e68007e0a62001f806c8007e06ea001f80938007e04fe001f813e8007e0a56001f85578007e003e0023812b8008e0682002380208008e015a0023807a8008e016e0023805e8008e020a002380358008e01ba002385bb8008e01ca002382ea8008e0c52002383388008e0b960023804b8008e0192002384918008e0b6a002382bc8008e0cd2002381598008e05620023826b8008e174a002382538008e004600278013802a616ca00a984b482bd200d700010035c0d0400d70079002f4007e0792001f826d8007e001a001f81b58007e0002001f85ab8007e06c2001f81ae8007e189e001f80038007e06ea001f85e68007e0a62001f80938007e155e001f85a88007e014e001f81338007e005e001f80588007e0242001f80568007e01ea001f805b8007e017e001f80828007e003e006b8026801ae00ea006b85bb801ae01ca006b8366801ae011e006b85cb801ae05b6006b832f801ae06d2006b8054801ae0126006b830a801ae12c2035a800fc0004003f03c9000fc136c003f036b000fc2d5c003f0361000fc0d74003f0c4f000fc001c003f0bcd000fc14c4003f0127000fc2abc003f001b000fc0f74003f0b51000fc029c003f00d9000fc0234003f0b59000fc09fc003f027d000fc099c003f0035000fc2554003f0429000fc04d4003f083d000fc07b4003f0679000fc0e4c003f001f0035c0b6c00d7090b0035c243c00d708b30035c124400d7026d0035c074400d70bf90035c1e2c00d7044f0035c0ff400d702710035c0aac00d702eb0035c199c00d703df0035c064c1741001f85e68007e0a62001f85ab8007e0202001f83958007e003e0614800dc000400370b51000dc313c003700a7000dc2f3400370531000dc036400370127000dc09fc0037027d000dc2d4c0037061f000dc201400370831000dc265400370015033340036179a000d829880036189e000d81e48003609b6000d81ba80036024e000d80008003616a2000d80468003604fe000d813e8003616a6000d80068006e0bce001b81a48006e0696001b85ba8006e0e1e001b81918006e038a001b81908006e064a001b85aa8006e0a6e001b81af8006e06b6001b830a8006e0cd6001b800d801ae0602006b8035803f6093600fd850b803f60d3e00fd85b8803f6046200fd809c803f6115200fd833a803f6015a00fd807a803f608b600fd8044803f601fe00fd8116803f602fa07088035c006c00d703010035c000400d7000d0035c179c00d70b550035c0d7c00d7035b0035c185400d70c4f0035c2d4400d70b530035c1c3c00d705370035c0d2c00d703490035c2f3400d705310035c0f2400d704db0035c0dd400d701270035c09fc00d700430035c22a400d700f50035c285400d7024d0035c039400d7013d038f4006e0002001b80068006e0bce001b85aa8006e06be001b81ad8006e0c2a001b86278006e16a2001b85a98006e0e1e001b829b8006e04fe001b81928006e04fa001b80e28006e0386001b81918006e16ea001b81a48006e0636001b85e68006e0a62001b81e48006e09b6001b81ba8006e024e001b85ac8006e16ae001b81b08006e06ba001b80038006e0082001b83098006e0166001b807a8006e17fe001b850a8006e04a6001b81268006e0e5e001b800a8006e0cee001b83688006e0d22001b81df8006e172a001b80c68209a002b0b55000ac0d7c002b035b000ac1854002b0001000ac09fc002b0bcd000ac14c4002b0c29007240036179a000d829880036189e000d81e48003609b6000d81ba80036024e000d80008003616a2000d80468003616b2000d813f8003604fa000d81338003616a6000d80068005600360015800a801ae00d600fd81a0803f6096600fd80df803f60f2e00fd8071803f601ce00fd81b4803f6086600fd85c1803f6119e00fd8059803f601ea00fd8082803f6011200fd83e5803f604a600fd85c3803f616e200fd85bd803f615ea00fd81e9803f60c5200fd8338803f611220b888073c051401cf03010073c083401cf01fb0073c285c01cf02ef0073c10fc01cf022503b54038e16b200e382598038e0cee00e380a28038e04fe00e380cd8038e03d600e3841d8038e0be600e380718039e186e06828071c2d6401c704b30071c228401c7019b0071c09f401c7027f0071c06fc01c707970071c19dc01c703410071c1e4c01c703eb0071c1c0401c703cd0071c100401c702c50071c063c01c707fb0071c1f3401c7078b0071c085401c701d503c6401ae002a006b81e4801ae09b6006b81ba801ae001a006b800d801ae0002006b85ac801ae0f26006b807e801ae01ce006b8059801ae01ea006b8038801ae10d6006b80358038e05b600e3861b8038e01c6010b81ee8042e0cfa010b833b8042e0cea010b82f58042e02fa010b83c58042e031e04008071c000401c70b510071c09fc01c7027d0071c313c01c70b530071c187c01c708690071c20c401c70b610071c2d5401c70b710071c14dc01c7035f0071c0d6c01c707eb0071c185401c700e30085c23a4021703070085c24140981) (ReplayFast.packedGroup 3 0x2385e48008e10a20023831f8008e1566002385828008e160e002381538008e0afe002380328008e02320458800fc0004003f0b51000fc313c003f03c9000fc136c003f000d000fc0dac003f00a7000fc2f34003f0531000fc0364003f0375000fc049c003f0b59000fc09fc003f027d000fc099c003f0b57000fc0d84003f035d000fc001c003f001f0011c1e44004700230013c0d04004f04b30013c06fc004f00410013c0484004f00f50013c0224004f006b0013c1f2c004f02530013c2e5c004f054b0013c2d54004f0b710013c0d7c004f04c10013c0d6c004f06870013c1fac004f06150013c184c004f06eb05a64008e0002002385ac8008e003e002383c88008e16ae002381b08008e06ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x88b000dc0f2c00370337000dc0484003700a7000dc09fc0037027d000dc099c00370b53000dc187c0037001b0013c2cac004f00150013c20cc004f0ab105554008e0002002385a88008e189e002381e48008e09b6002381b58008e014e002385e68008e0a620023806c8008e06ea002380938008e011a0023813e8008e16a6002381b18008e06ce) (ReplayFast.packedGroup 1 0xdc0034003703c9000dc136c00370375000dc010c00370023000dc03d400370bcd000dc14c400370c4f000dc049c00370001000dc2d440037036b000dc03640037))))
def a18 : List (Nat × Nat) := [(6,0xd620ff07c030015a09e), (10,0x35899781800ae056827807e031), (13,0xd620f806603201800ae056827813a04d), (15,0x1ac41f00e406002b413c09c), (17,0x6b10b003f81f00cc06002b813c020), (113,0x38a0ff07c03c01c80cd05782b413a091), (115,0x1fe0fd06682bc15a09d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d90011c076c00470a170011c1e34004702e505cd400460002001185ac80046002e001183c880046003e001185a880046189e001181e48004609b6001180068004606d60011805380046179a001182988004601b20011813380046085e001181ba80046024e0011813f8004604fa00118011800460022002780598009e02420027807a8009e00e2002780188009e004e006581ee801960376006583e58019604a6006585cb801960a96006582508019616aa006585b88019609820065813a8019606be006585c98019606b6006580c6801960ff60065830a801960cea006580e9801960b120065811c8166a004f00710013c0004004f0b590013c1e44004f0b510013c313c004f03c90013c136c004f036b0013c029c004f0bcd0013c14c4004f01270013c09fc004f027d0013c2d4c004f061f0013c2014004f08690013c20c4004f00ff0013c009c00cb0b710032c0b6c00cb08d30032c08ec00cb0c350032c2afc16bd003181e4800c609b6003181ba800c6002e00318008800c601ea00318038800c6024200318059800c6001a00318627800c604ce003185e6800c6085e0031800f800c6004600318000800c616b2003183c8800c616a2003181b5800c6014e00318298800c601b200318093800c604fe0031813e800c6027a00318437800c602f200318013800c607ba003180dd800c603da003183e5800c60be600318129800c60d1a003185cb800c60a96003180c6800c616aa003185c981302004f00010013c2d44004f0bcd0013c14c4004f00d90013c2d64004f027f0013c09f4004f0c4f0013c2d4c004f061f0013c21a4004f08310013c2d54004f035f0013c0d6c004f07eb0013c1854004f06170013c1f6c004f09210013c1304004f06870013c2d84004f006304d14004607920011826d8004606ea0011800680046189e0011813380046179a0011821780046003e0011800b800460046001180008004616a2001181b580046014e0011829880046024e001180468004616b20011813f8004604fa001182958004616a60011847d8004615ae001185e480046170600118251800460bbe0011831f800461582001185828004616d2001181b4800460132001185758004611ca001181308004616aa0011858f8004606be0011816b80046128200118262800460196001180138004615e60011808180046157a00118008800c613be0031845c800c601c20031811680d4a004f03010013c04f40051002380008008e16a2002385e68008e0a62002381e48008e09b6002381b58008e01b2002385ac8008e04fe002386278008e04ce002385ab8008e06c2002381218008e10ea002383c08008e0d3e0023816b8008e06b6002381af8008e16aa002381b28008e0bd2002382f28008e0c3e002382648008e16fe002384448008e0712002381c18008e0532002380348008e01f2002380658008e0f96002383768008e0876002381b48008e1746002382768008e110e0674800bc007c002f0301000bc0004002f0b51000bc2f34002f0531000bc0f24002f04db000bc0034002f036b000bc0364002f0375000bc313c002f008d000bc09fc002f027d000bc14ac002f00170011c095c004703410011c0514004700230013c009c006300ad0018c03d4006300b70018c044c006300310032c03ec00cb00f10032c0b6c00cb03e30032c09c400cb096b0032c248c00cb05cb0072400c6028a00318000800c60966003181a0800c604ae00318180800c616a2003185e6800c60a620031806c800c616b20031813f800c6189e003181e4800c609b600318295800c603d60031803c800c610de00318042800c60cf2003180bc800c6080600318116800c6014a0031816d800c60d56003183d4800c6092e00318341800c606d200318135800c604e200318362800c6057200318491800c60b620b2e8013c0004004f03410013c2f34004f05310013c313c004f03c90013c136c004f03750013c049c004f0b510013c0234004f027f0013c09f4004f02670013c2d4c004f08fb0013c177c004f00310013c2b04004f0af10013c2ad41659002380008008e04fa0023813f8008e037e002380a28008e0966002381a08008e04ae002381808008e16a2002386278008e07920023826d8008e001a002381b58008e014e002385e68008e0a620023806c8008e06ea002380938008e011a002381338008e16ae002381218008e10ea002383c08008e0d3e0023829d8008e06b6002381318008e03f6002381af8008e070e002381b48008e16aa002383708008e0b96002385a78008e012e002385c68008e08c60023807a803ea002f001f000bc0f24002f04db000bc0034002f036b000bc2f34002f0531000bc313c002f0375000bc049c002f05ff000bc14ac002f0043000bc008c002f0121000bc02b4002f00f5000bc02dc002f00170013c01d4004f00270032c2bd400cb0ae10032c2c1400cb0053060c4009e00020027813e8009e04fe002781e48009e09b6002781ba8009e16a2002785e68009e0a62002781b58009e01b20027800d8009e0376002781ee8009e189e002780938009e04ce002780138019601ca00658366801960baa0065831480196172e006584c4830ca004f00010013c2d44004f0c4f0013c029c004f0bcd0013c14c4004f00d90013c049c004f008d0013c09f4004f05c70013c222c004f0c0305834006e179a001b82988006e189e001b80938006e0002001b85a88006e04fa001b85a98006e0c3e001b807282652002f000d000bc0f24002f04db000bc0dd4002f001f000bc010c002f0023000bc0414002f00f5000bc02cc002f00af000bc0c04002f0001000bc2d44002f0bcd000bc14c4002f036b000bc0364002f0c4f000bc049c002f0b59000bc09fc002f0b57000bc04f4002f0035000bc21bc002f0179000bc019c002f063d000bc222c002f001b000bc0f74002f01ed000bc19e4002f0403000bc08b4002f0131000bc1a34002f072b000bc08bc002f07eb000bc1854002f0617000bc0ee4002f0099000bc005c086d) (ReplayFast.packedGroup 3 0x1780008005e16a2001785a98005e16ba0017856a8005e008608708008c000400230b510008c313c002303c90008c136c0023000d0008c0dac002300a70008c2f34002305310008c0364002302670008c10bc002303750008c049c0023008d0008c2d640023027d0008c007c002300170008c1e44002300110011c0d04004704b30011c008c006300270018c0da400630b830018c0484006300f50018c2ab4006300890018c094c0f95002780a28009e0602002781068009e0bea002781778285a004700010011c2d64004704b30011c19dc0047027d0011c09fc004701bf0011c0514004703010011c313c004702670011c090c004708750011c1e040047053b0011c0b5c004701dd0011c07d40047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd80068004606d60011806c80046014e001180088005e0bce001781a48005e0696001783878005e0646001780e18005e064a001785aa8005e06be001781ad8005e0c2a0017800b8008e003e002384548008e02420023807a8008e0ffa002380448008e00c60023836882d32003f0875034f4005e0c2a001785e68005e0a62001786278005e024e) (ReplayFast.packedGroup 1 0x36179a000d829880036189e000d81e48003609b6000d81ba80036024e000d80008003616a2000d813f8003604fa000d81338003616a6))))
def a19 : List (Nat × Nat) := [(6,0x6b107c030015a09e), (13,0x6b10b803301900c005702400f206e), (15,0xba01c505682780c2021), (19,0x2000fd06682bc15a09d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f000dc005c003701bf000dc12cc00370341000dc21d400370243000dc003400370bcd000dc14c400370c4f000dc0f24003704db000dc0dd400370127000dc2d440037008d000dc2d6400370913000dc0044003707c5000dc175400370629000dc19c4003704cd000dc094c00370537000dc025c0037001b0011c048c004700eb0011c03d40047065d0011c2ddc004700230018c2634006301b301b54006e179a001b82988006e0792001b826d8006e06ea001b80008006e002e001b81a08006e189e001b843a8006e0022001b82668006e0192001b804b8006e16a2001b83148006e0a6e001b82958006e0baa001b81cf8006e0ce2001b84898006e0966001b81a58006e024e001b80468006e04fe001b813e8006e01f6001b860e8006e05b6001b817c8006e049a001b85bb8006e0c0a001b832e8006e006e001b81168006e0252001b805e8006e16f6001b82368006e00de0356800bc0004002f0875000bc090c002f000d000bc0f24002f04db000bc0dd4002f0b59000bc2d44002f027f000bc09f4002f0b57000bc0d84002f035d000bc14a4002f060d000bc0a04002f0bcd000bc14c4002f052b000bc149c002f0017000dc00c400370319000dc0c6c003705e7000dc0d2400370b75000dc070c003701c5000dc14f4003700e5000dc2d74003707df000dc1e6c0037001b0024c03ac177d0031800b800c6060200318000800c610ea00318121800c6001a003185e6800c60a6200318627800c607920031826d800c606ea00318093800c616b2003185a8800c604fe0031813e800c616ae003181b0800c606ba00318294800c60c1a00318295800c60a4e003180188012607ba004980dd801260cfe004983c7801260f36004981298012600ce004980318012606b6004981af80126070e004985aa8012601b6004982ea801260c5200498338801260fbe004980328012602420049807a80126016e0049808280126131a0049860e8012606d600498126801260e5e004983668012600a6004984df801260e720049857680126169e004981c4801260132004981ea801260cae004982de8012600920069861e801a60ca2006981228206a00cb0c4f0032c000400cb0b510032c21d400cb02430032c0f7400cb027d0032c09fc00cb01bb0032c2d6400cb067f0032c1e3c00cb00670032c018c00cb035b0032c0d7c00cb0b550032c18a400cb05370032c095400cb05cb0032c175400cb0bcd0032c14c400cb0b570032c0e1c00cb00db0032c1e6c00cb02530032c049c00cb008d0032c0f2400cb04db0032c17fc00cb00690032c0dac00cb06670032c267400cb01230032c049400cb0aed0032c307400cb00650035c208c00d7024d0035c1b3400d708650035c15e400d702db0035c0bcc0ea500698000801a610ea006985ab801a606c2006981ae801a60a5200698306801a60a4e006985a8801a6189e00698121801a607ba0069813e801a604fe006980dd801a616b20069833f801a60f1e00698033801a600c6006981ad801a6070e006981af801a616aa00698338801a60fbe00698314801a60a6e0069812a801a60b96006982ea801a6179a00698298801a601b6006983cd801a604a600698093801a6011a006984df801a60e72006985a7801a6071200698032801a6053200698146801a601d600698076801a601e6006984bc801a600a600698576801a60bde0069804d801a6010600698323801a6078e008a8033c258c00cf01610033c059400cf0887033a4019600020065813e8019604fe006580dd801960c52006581be80196189e006585a8801960a6e0065829580196179a00658298801960792006582ea80196073e0065812a801960b96006585ac801960f1e006581ee801960cfe0065843a8019604860065809380196011a0065826d8019616ae0065860e80196049a006583668019605b6006580688019600c6006581ad80196070e006580298019615da006582f78019601420065804d80196010e006581b48019609860065826780196089e00658364801960dfa0065817381d4a00c706190031c00e40c2d004381af8010e097e004381ad8010e00a606188018c005c006300010018c21d4006302430018c00340063027f0018c313c006302670018c2f340063061f0018c2d5400630b710018c0d7c006300390018c0d6c006306170018c20f4006308dd0018c0c1c0063030b0018c0c3400630945046c4005e00020017843a8005e0486001780068005e179a001782988005e189e001781e48005e09b6001781ba8005e024e001785ac8005e16a20017813f8005e04fa001781338005e0a56001784898005e107a0017846e8005e0022001782ea8005e0bca0017830f8005e073e001783e28005e04a6001780188005e002e0043807a8010e183a004381268010e0d9a0043831d8010e05b6004380998010e1296004381648010e0846004380e880fea006302530018c313c006300010018c2d44006306290018c14dc0063052b0018c2f34006305310018c0f24006305d50018c0e7c006305e50018c21d4006302430018c049c0063027f0018c09f4006304db0018c06cc0063015b0018c0dac006306670018c048c00630c1d0018c0934006306cd0018c0b6c006301330018c2fb4006301d101fd4005e0a56001785e68005e0a62001781e48005e0002001785a88005e189e0017843a8005e0022001782ea8005e073e0017830f8005e0ce2001781b28005e12260017841e8005e024e0017800b800c6145200318075800c600460031801b800c615ee003185bd800c60e6a03d28011c14ac00470bcd0011c14c4004703c90011c000400470b510011c0e7c00470b670011c2b7400470b470011c17240c5d001786278005e0002001785a88005e10ea001780088005e0c520017829b8005e1226001781218005e179a001782988005e011a0017813f8005e049a001783668005e16ee0017831d8005e0266001784a58005e0cba001781648005e04be03fa8008c2d5400230b710008c0d7c002300370008c0d6c0c25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1382988004e189e001381e48004e09b6001381ba8004e024e001385a88004e011a001385ac8004e04fe0013813e8004e04ce0013800b8004e0682001382598004e037e0013833f8004e0f1e0013800d8004e0602001380a28004e0f360013834a8004e04a6001383c68004e0026003182ea800c60c5200318266800c60a6e0031804b800c6019200318011800c602460031807a800c6020e003184c6800c608c600318205800c606d600318131800c604ea0031839c800c60a76003181d8800c61322003182e8800c602e604388011c14ac00470bcd0011c14c4004703c90011c000400470b510011c17540047039f0011c133400470c4f0011c049c0047027f0011c09f4004700fb0011c3074004709230011c0b6c0047024d0011c09c407c5001380008004e16b2001382598004e04fa0013813f8004e037e001381218004e0f36001381298004e028a0013834a8004e0602001383c78004e0cfe001381a58004e06820013843a8004e179a001382988004e189e001380938004e16a2001381e48004e09b6001385aa8004e16e2001381af8004e097e0013801c8004e0026002381ad8008e01b60023830b8008e0ada0023816b8008e12c6002382fe8008e1292002385a68008e106a002381318008e03f6002380ec8008e03b60023843e8008e06d2002380f38008e01f6002382628008e0542002383c98008e01d6002380838008e022a0023814d8008e019600238296822b200370001000dc09f40037) (ReplayFast.packedGroup 0 0x4e00020013843a8004e0486001380068004e179a))))
def a20 : List (Nat × Nat) := [(8,0xcbc0c004e02400c2021), (9,0xd620f806002b815a021), (17,0x1ac4cbe17006403001780ae0568240118079), (33,0x63405702400e2031), (49,0x5d004c02400c2021), (51,0x1bc0d406482b414009f04e826411c084)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x100801cc0d7c0073035b001cc184c007307eb001cc2f3400730531001cc000400730b51001cc12fc007300db001cc006c00730235001cc004c0073000d001cc313c007303c9001cc136c00730375001cc049c0073008d001cc09fc0073027d001cc14ac00730b53001cc0104007300af001cc03d4007300c1001cc041400730079001cc00c400730b9f001cc185c00730369001cc0a7400730099001cc0a2400730303001cc28ac00730661001cc1114007305d3001cc111c007305c9001cc08e4007303b9001cc012400730831001cc2654007300390028c14dc00a3072d0028c014400ab02df002ac04ec00ab01c5002ac200c00ab0443002ac125c00ab037f002ac223c00ab0193002ac1dc400ab0271002ac0dec00ab04c1002ac09ac00ab0923002ac020400ab051f002ac11bc00ab008b002ac01dc068900498000801260696004983858021200730303001cc0f24007304db001cc0dd400730013001cc0104007300f5001cc01e40073000d001cc000400730b59001cc006c0073078f001cc05240073027f001cc313c00730267001cc2f3400730307001cc0f3c007307f5001cc0c8c00730711001cc10bc0073073b001cc1ccc007303150204400de16b2003783c7800de02920037813f800de12aa003781f7800de07e600378191800de02d607108018c2d6400630b510018c09fc006301770018c255400630a150018c21b40e59001b80008006e16b2001b80068006e0292001b80098006e179a001b82988006e189e001b81e48006e09b6001b81ba8006e024e001b85a88006e011a001b813f8006e04fa001b82958006e16a6001b85bc8006e1066001b82f28006e07ae001b80df8006e0386001b80dd8006e16aa001b84028006e10d2001b80178006e06be001b80578006e01ea001b80828006e06b6001b84f38006e00f2001b83098006e0e5a001b816d8006e002e001b830b8006e053a001b804c8006e0512001b84f28006e0ba6001b811c8006e06ae001b84888006e0982001b81ea8006e0b7a001b80e58254a002f0177043f4004e001a001385e68004e0a62001386278004e07920013826d8004e06ea001380938004e0002001385ac8004e16a2001385ab8004e06c2001381218004e10ea001380098005e029a0017800b8006e0036003183c7800c6005a003181b5800c601b200318053800c60062003781a0800de0692003781ee800de0f22003783cd800de00ce00378129800de035e003780d8800de00c6003781ad800de06be0037855b800de0712003785a7800de023e00378091800de024a0037814c800de01f200378146800de0fc200378038800de0ab600378122800de0472003783df800de0802003781f7800de0cea00378124800de047a00378360800de0fb2003783b080e0a006300010018c2d4400630c4f0018c0f24006304db0018c0034006308750018c004c006303750018c005c0063001b0018c00b40063036b0018c029c00630bcd0018c14c4006300d90018c099c0063042f0018c090c006301270018c023400630b590018c2d4c00630031001bc17a4006f05d5001bc18a4006f061f001bc1334006f079b001bc0df4006f0027001bc0514006f0097001bc094c006f0369001bc2aac006f0695001bc0484006f04c3001bc027408c500318627800c604ce003185e6800c6001a00318000800c610ea00318009800c607920031826d800c606ea0031800b800c6003600318016800c6085e003185ac800c60f1e00318180800c6029a00318121800c604fe0031813e800c616aa003185b8800c606be0031801c800c606b60031830b800c605ae00318018800de057e0037816f800de0966003780a1800de12720037848c800de038a00378441800de07ce0037850b800de0c9a00378207800de0626003783c8800de044e003784008079a00630c4f0018c0004006308750018c2dc4006300390018c2d540063035f0018c0d6c006306170018c2d4400630bcd0018c14c4006303c90018c136c006300170018c00b40063036b0018c03640063023f0018c090c006301270018c2d64006309d90018c1e6c00630abb0018c1304006302530018c0da4006309770018c009c00630941007f400b60002002d85ac800b6189e002d849b800b6036a002d8031800b61812002d81ad800b60bd2002d85aa80d7a0037023f000dc090c00370bcd000dc14c400370c4f000dc0f24003704db000dc0dd400370127000dc000400370b51000dc09fc00370267000dc1794003703d7000dc1b2c00370b55000dc2dc40037035f000dc00e40037035b000dc2e0400370617000dc0dac0037042f000dc2ae4003709a101b44005e00020017843a8005e0486001785e68005e0a62001786278005e024e001785ac8005e16a20017813f8005e04fa001781e48005e09b6001782958005e1226001780088005e0bce001782f48005e0baa001783148005e0bca001783c88005e073e0017829b8005e0f1e0017849f8005e0f8a001781298005e036a001780d88005e06d6001783338005e0242001780918005e024a0017860e8005e049a0017800b8006e099a001b800d800b605b6002d8616800b605f205d8800dc2f3400370531000dc00040037027f000dc09f400370c4f000dc004400370b51000dc14ac003703c9000dc17540037039f000dc049c00370629000dc14dc003705e5000dc136c0037036b000dc199c00370123000dc30740037001b0016c00dc005b0055057f4006e189e001b80088006e0002001b813f8006e04fa001b85a88006e0c52001b829b8006e0792001b826d8006e06d6001b82ea8006e0a56001b85e68006e0a62001b81cf8006e0bca001b80938006e0cce001b80908006e024a001b800b8006e0b96001b808e8006e0ce2001b85a98006e15fa001b85bd8006e15f2001b81e98006e15de001b80168006e01f2001b86268006e0196001b837a82152002f0bcd000bc14c4002f0c4f000bc049c002f0001000bc2d44002f008d000bc025c002f00c9000bc1974002f040b000bc03e4168d) (ReplayFast.packedGroup 3 0x398009800e6001a003981e4800e609b6003981ba800e600820039830f800e601ea00398385802120063001b0018c000400630b590018c0034006301490018c004c00630bcd0018c14c400630c4f0018c0f24006304db0018c0dd4006301270018c2d440063027f0018c09f40063052b0018c2d4c0063035f0018c0d6c006307eb0018c184c006300390018c0d04006303490018c0f74006301ed0018c00bc006300af0018c03d4006301050018c00d400630031002ac2e7c00ab0617002ac0da400ab029d002ac026400ab0289002ac28ac00ab0661002ac111400ab05d3002ac08e400ab0357002ac071c00ab0051002ac30ac00ab04c1002ac0f5400ab095302de40146179a00518298801460e5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2580518009606f2002581b4800960d5a0025818180096004a0065861e801960ee20b3e802ac049c00ab0b51002ac023400ab027d002ac1fac00ab0613002ac185c00ab00a3002ac0a7400ab0099002ac0a2400ab0ad3002ac111400ab05d3002ac224c00ab0819002ac0a3c00ab0005002ac01f400ab0555002ac037c08b900398000800e60bce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2585e6800960a620025862780096024e002580008009616a2002580468009616b2002581e48009609b6002585ab8009606c2002581ae80096166e0025846a800960cbe) (ReplayFast.packedGroup 0 0x9605b6))))))
def a21 : List (Nat × Nat) := [(9,0x6b107c030015a021), (11,0x1aa0c5054827c132091), (13,0x35883e01aa0c005702b4138091), (18,0xd620ee07203781a00c906002c015a0a904e026011c08a04201e40bc04d0100060018004), (22,0x6b107f83501800af04f8274120021), (24,0x35898d01f00c005702b4138091), (27,0x38a0d405e02c015c0ad050027c12c091), (28,0x358997c1f00c806002b4138091), (36,0x35885c019a0c0056827c122079), (40,0x6b131a05c01c80cc06002b8150079), (42,0x1ac4ba01c50a6047023009c04c01e40e206102f0134062020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9813f800260e060009809e800261156000980148002601ea00348002c004c000b03c90002c136c000b03750002c313c000b0bcd0002c14c4000b00010002c2d44000b008d0002c2d5c000b03610002c0d74000b05290002c1834000b052b0002c149c000b001b0002c0094000b03410002c0d24000b03dd0002c00bc000b00ad0002c03d4000b00b70002c02fc000b00c10002c01d4000b004d0002c0394000b06cd0002c2ddc000b00430002c023c000b05d50002c18a4000b06710002c0b6c000b00a30002c0e7c000b037f0002c14dc000b065f0002c0da4000b03030002c024c000b0b4f0002c00c4000b02710002c081c000b037b0002c01ec000b045d0002c08c4000b00090002c001400cb03ab0032c2bdc00cb0b7b0032c0ee400cb02490032c1f7c00cb04ab0032c022c00cb01090032c01cc0c8d003181f1800c607be0031816680eea004b001b0012c004c004b0bcd0012c14c4004b0c4f0012c0f24004b04db0012c0dd4004b01270012c0004004b0b510012c0234004b027d0012c2d5c004b03610012c0d74004b05290012c1834004b052b0012c149c004b00410012c02bc004b00ad0012c03d4004b00bd0012c0304004b01050012c044c004b00250018c0934006300e50018c2ddc006300430018c1754006306290018c19c4006304cd0018c0e7c006305370018c025c006300c90018c102c006300310032c000c00cb035b0032c0e1c00cb07df0032c014c00cb0b7b0032c1c3400cb0aed0032c0a7400cb05a50032c11fc00cb08190032c20bc00cb02a50032c01fc0c8d000383f58000e0c320003830b8000e09d2000384b48000e000605428018c2f34006305310018c14ac006303c90018c000400630b510018c17540063039f0018c136c006303750018c313c006304cd0018c248c006302710018c0324006300970018c187c006305e70018c03ec006302db0018c0234006302f90018c18140063022d0018c04a40063046d0018c19ec006306810018c01b4006300230018c2d3c006309750018c0c0c06d10025802080096016e0025807a80096015a002585e6800960a62002586278009607920025826d8009606ea00258093800960002002585a88009616a60025850a8037200370013000dc003400370bcd000dc14c400370c4f000dc0f24003704db000dc0dd400370127000dc000400370b59000dc2d440037027f000dc09f40037052b000dc2d5c00370149000dc006c004b078f0012c00c4004b0b550012c179c004b05e90012c1754004b06290012c19c4004b06930012c0e7c004b05370012c00e4004b02550012c0d04004b05cb0012c00bc004b00b10012c02bc004b01210012c03d4004b00bf0012c0414004b01130012c3074004b00350012c1a2c004b01770012c0154004b035b0012c1cac004b03870012c04c4004b04030012c08c4004b01370012c243c004b03890012c1a64004b036b0012c1e4c004b00250032c026400cb0c1f0032c0f5400cb03030032c30f40b79) (ReplayFast.packedGroup 4 0x2380008008e04fa0023813f8008e0376002381ee8008e0692002381a08008e0012002381808008e179a002382988008e189e002380938008e16a2002380468008e16b2002381e48008e09b6002382958008e16aa002385b88008e01ca0023825f8008e00a2002386348008e13a6002380058008e05b6002381388008e06d2002384798008e163e0023804c8008e1136002380568008e016e002385fd8008e00ea0023811880f8a00370005000dc0c0400370013000dc003400370bcd000dc14c400370c4f000dc0f24003704db000dc0dd400370127000dc000400370b51000dc02340037027d000dc099c00370b53000dc006c004700f50011c23ec0047089b0011c177c004705370011c0264004703770011c0cf4004709670011c2c74004704c90011c098c0047014502fe4006e0792001b826d8006e06ea001b80068006e0026001b80028006e0012001b81808006e0002001b800d8008e0c3e002380a28008a003703c9000dc136c00370375000dc003400370013000dc001400370009000dc03ec003702db000dc0c0400370bcd000dc14c400370c4f000dc049c00370001000dc2d440037008d000dc09f40037052b000dc2d4c00370b55000dc2dc4003700e5000dc12fc00370a15000dc31a400370635000dc274c0037000b000dc2bac00370271000dc0da400370145000dc07ec003703e3000dc17f400370b1d000dc02640037089b000dc02b4003700b70078400260602000980008002616b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d83cd8013602d2004d8202801360472004d8398801360bf2004d814380d5a006b0349001ac0b6c006b03ab001ac0f8c006b032b001ac1e2c006b0249001ac09f4006b027f001ac06ec006b03dd001ac2d64006b0b97001ac1944006b0793001ac0914006b081b061e400a616ae002981b0800a606ba0029856c800a600a605648012c159c01a1) (ReplayFast.packedGroup 0 0x35857b800d616f6003583ef800d601160035801a8013604a6))))
def a22 : List (Nat × Nat) := [(1,0xd625d00a4044013009003401600a004f024808003a004), (2,0xd620f806002b815a09c), (4,0x358830015a09f04e82440f2020), (13,0xd620f8064030015c0ad), (17,0x1ac4cbc170064830015c0ad04f82740f2020), (18,0x3c01980c906282c015c0ad054827c13a099), (20,0x30015c09804801c4062018), (24,0xec06602f01600ad0520270120084), (26,0x197cb501c50a704b82300f807403801bc0d406783241800bc05802b815a0a904f827412008e046021010007903881b80c205e028013c09402000c8048020004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1598 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1598 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1598 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1598 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1598 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1598 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1598 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1598 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1598 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1598 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1598 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1598 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1598 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1598 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1598 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1598 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1598 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1598 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1598 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1598 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1598 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1598 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1598 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1598 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1598 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1598 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1598 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1598 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1598 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1598 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1598 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1598 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1598 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1598 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1598 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1598 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1598 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1598 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1598 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1598 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1598 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1598 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1598 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1598 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1598 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1598 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1598 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1598 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1598 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1598 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1598 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1598 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1598 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1598 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1598 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1598 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1598 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1598 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1598 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1598 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1598 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1598 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1598 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1598 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1598 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1598 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1598 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1598 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1598 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1598 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1598 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1598 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1598 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1598 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1598 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1598 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1598 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1598 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1598 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1598 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1598 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1598 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1598 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1598 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1598 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1598 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1598 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1598 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1598 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1598 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1598 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1598 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1598 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1598 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1598 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1598 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1598 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1598 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1598 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1598 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1598 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1598 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1598 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1598 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1598 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1598 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1598 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1598 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1598 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1598 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1598 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1598 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1598 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1598 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1598 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1598 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1598 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1598 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1598 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1598 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1598 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1598 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1598 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1598 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1598 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1598 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1598 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1598 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1598 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1598 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1598 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1598 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1598 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1598 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1598 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1598 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1598 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1598 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1598 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1598 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1598 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1598 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1598 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 29, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1598 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9181) : outRef i%2≠0 → outRef i/2<1598 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9181 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9181 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9181 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9181 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9181 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9181 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9181 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9181 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9181 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9181 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9181 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9181 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9181 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9181 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9181 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9181 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9181 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9181 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9181 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9181 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9181 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9181 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9181 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9181 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 62, newAt (1536+i.val)<9181 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1598) : newAt i<9181 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
