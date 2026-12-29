import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x33fc472041c4730418104040c0b70f780b60f4c0b40f48cfe1054070105806f103c06d1038cd10f9c3df0f6829d08442100b98216086829a0b8ccd90b2c0fd0b140fb0b0c2c203e8263018c259096006002940a204e813804e413404cc0e4038c0ae02c40ad02a40a801280460114044 else 0x34acd203440cf4337c3710dc037415f0d36171432f0c9c3320ca05640cd04e10ca45660cb84db169033113742ee12a42e912a02e8168c4a70b402d314885810a9c4530a802a411485610a8c45133c826c099c51e09a444e08bc236136049d33c4cdc1050413050c3e405083e30f843e0) else (if page < 3 then 0xcf03401ab03420ce86ae0d0c33f1be86ab0d047121ab42f20bd82f10bd07100ac02ab19582ae1be0655091423f08f8242090464f1938244090c6a108f0651194067f3590d5834b8cf73388680186814b0444110198c10d198065f355865419480b901dc07618b007501cc6251890d4b else 0x3600d7c35707201f405a816a8715169c5ab1dc0d5b162c70a1f4856e15c06fd15bc5711bfc75a35e8d7335b8d5a34c0d1533906b713fc4fb13f84fd13f06bf1ac46b313984f013ac6b01d5c4ed1ac876d12b44b41a244b21a1c76b115445b1968459196475435c8d653564d2f33e0ce3)) else (if page < 6 then (if page < 5 then 0x2488b262484b2323a4ad023a0ace239cacc2b248e62b20ac72b988a82b943f90fd89bc2638a392460a3228c49f422888a1279c9e6227898b235c9432520947241090223708d9236088522085eb17c85f317b85f417e473b17e873c1f90d8635f4d7635c4d5d3548d3333f0ce71720725 else 0x2744c2b312cc283134929249cc3b30e8c2d30508b422cc8b222c48b022bcc163054c062ec0a7f29e0a8129e4b562a08a7a2d5cbc62d64bd72968a5f2d00a592cfcbc22974b3e2904b292860a1d2c50a172c48a162e74a1b2c44ba22df09fa2de49f92de09c627249c52b589512b50ad1) else (if page < 7 then 0x16f05ac163057214484b611f04210e2c3440bdc2d909c8248077414d044c0bf2fe0bfd328cbfe3290cc32f2cbcd3230c8b2f38c8d32f4bb52ee4bba2e98ba831e4ba52e9cba931e8cb23328b442d08b483158b172c68a67314ca613220c512884a2430cca1f2888c7330c49d227549d7 else (if page < 8 then 0x122847f10f043b10e843710d443310c042f10b442910a04270c503120c4030e0c3430b0c183050c103010bf82fc07f41fc07ec1f907e01f607d41f407cc1ef07b81eb07a41e8078c3ea2dc45162b183d01ffc7fc1fd47e81f987d41e087781d9c75b1cf47271c8470c1b2466b18d05cd else 0x367cd9a1fa47da1f607871e147841cc472f1cac6ee1bb46ec1ba46e81a546941a4c6901a3c68c19d067319c867019b466c1910643190863f18f863c18ec639166c59a16645951650590163c55b1568555154854b15244ca13244c813104c313084bf12f84bc12ec492124448f123448b)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2210880218888b11e047b1db847919a076c1da841d18cc41f18c875810786311d4c3f40fcc3f21d0871319982d6199470f09c062f1be462e1bdc6eb1b9c3ab04fc2e704f42c70b182a902cc0b20a7829c097425c096810a03fc0f503c80e8038407201940540134049011c0430138da0 else 0x182c00f0a286f32f4456528c0ab8150c5752588872200097223e4ba02e48b3032f0b2f32e0c24308ccb132b0ae02b7cade32bca48291ca023084a0131d8a00307cc752ae8a602538a57295494c28d8a352524a332878a1428488e227a88df27a0a0f2490910243c90824148a52268894) else (if page < 12 then 0x5c41c82efca27133c3350c9459e24346a722f4aa829d04b71e9832610c44440a2c05a2eb474d0578d9c0c5877a20944d1211482312248570744da12f508282a18c5c2a14a842a307c831c0c5d325c83f210484b20dcb861f1c167070455321080281b2083813e0aa92adcb072d185f6 else (if page < 13 then 0x19f0d9819f4d9915785a0365c59f36584b814c04b914bc441364c4973648d8e363ccc41cd80001b8469d1a7864b157c531126420c08346e3363003303487cc3320b72144c69c3014c0b26c83460d1c1080d305e820c082e211c8172ad0b842068978089893d0870aac115c9b828101b1 else 0x281cb38078869b2dcc8fb1850b982838a0b21f08ff2610b4f293cbbc2d50b1e0e402740e903960e5439b1b6c6cf0a1027f0068011118c403101c400095824f047811a046411b022408a03640381e0c7bc1ef473f1da473e1d487fb1d002f80be83a90ea02e10a5c6f61b8870e367464c))) else (if page < 16 then (if page < 15 then 0x28a8c58292c8b929b49b429285e1178ca2e24f03d500c0004232c92624e451722d887e25ac97925d09730270c25309c9b6233093b22e0aa504bcbf12b909762f909dc25909e123149e022f0a902a50a912eacbd23188a9324ccbe632385dc31eca6c29a8b1c17885e6179c5e42fbcc9d else 0x15ec35910d80cb14ac35d0d8035713d85ae0d581960690197048819a00b81b806dc1b606e85bf06602b50c0c17605b807b020407a183009805c824917005c117083690da8368049c123045807d049824c15dc96631dc8c82230a8b28acbc822349e330489832338b1d258cc962f8cbe5) else (if page < 17 then 0xd50163226c819059411508041941cb81f7206c696208880506444d606402000c281a0054821220541af20308100c6095f20249dd09801731a3872a204c814211881f2e0421312c456a21b083320d0b7f29d4a770fd483d203883a276c19b1f785e5177888e177c0c6024c07c11785ad else (if page < 18 then 0x1aa86a31f5c5be13886a81a346a90e045500918ccf29d82470df423a07901ed05a47a52ac416606a86a61f3837f1a9437306044ef05ec15a16f437c067c17d06b03380cf48481f18849270419c1a9035c13a41a60e0038220847ee1bd07d61ff415c056c7f21f8814f18d814e13a8423 else 0x3694185061818305e84e0056035f08a036b0df844c068447e127837b1ea4be217d44f105a017e0d487502ab8182)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xf4017d150053f072c24a066819f0e3c2840644a242dc815c06d4263078819914f41cc12d047738fc4a715383c505e871024ec17b0980e3f38fce3f38fc3620490e3f181494938fc71d38fc18438fc28106740ac216c11b38fc16738fc7c51230001063849e1fd8826154825102ac48d else 0x1e8ce3f11ece3f38fc7a2068c16306c83460a00e3f19149e807b480338fc1e10780e3f314c21638fc3da06ccb421c58e3f11c824307249fd38fc5c40650e3f27f818f0d8ce3f26cc2db1eb87b809103990e3093924e8c1638fc5500e4c60f1c5c16b06340a030b02752790e3f077038a) else (if page < 3 then 0x38fce3f38fce3f0588e3f38fc22838fc1651ce8e3f06f0e3f38fce3f38fc7d738fce3f38fce3f0a0ce3f1cd43d538fc73238fc73738fcc8e055c73338fcc7838fc1bf20109e31290e3f0b74e3f38fc1a127c41c309581b111e879738fc72b09084a5278873607089f9173ce3f0a349e5 else 0x1e84e3f12a0e3f38fce3f38fce3f0734e3f0470e3f38fce3f38fce3f38fce3f2874e3f0d8472606c0646172c95007203911840a50298473811e0a1e086415438fce3f066cb40122c4db067047f07481b438fc84e190c6412898d3f05f0a2738fc6a50738b1938fce3f38fc19e38fce3f)) else (if page < 6 then (if page < 5 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fc32738fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fc24f38fce3f38fce3f else 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f26f4e3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f) else (if page < 7 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f else (if page < 8 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f else 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f else 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f) else (if page < 12 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f else (if page < 13 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f else 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f))) else (if page < 16 then (if page < 15 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f else 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f) else (if page < 17 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f else (if page < 18 then 0x38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fc3c738fce3f else 0x38fce3f0640e3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f38fce3f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4ac24bf80ec05e02bd602f015802f580ec05e02bec05e02b005f602d015802ef01680ac017a4052025004e901c80a404bc80a404a009d2029013809690138094013c80a404e025938497f01b80bc04f9c05e027003e701b80bc04fb80bc04e007ce02f014809ef014809c00fb80bc052027928426940ca02d012d28194052025a501680a404b8408202100ce1010806402304042019008e1020808403b0404201d008e1010807c0238404201f00ce1010807c03b1f088db01d807c037d807c03600bb603b00e806fb00e806c0176c03e01d00df601f00e806fe01d00d802eb80dc03e017dc03e017003d700f806402fb807c032017f806402e007a20110068026100880340134409a011006e202d0088036680b402200d9a01d0088036d00e804401b3402200d005da011006802e881240220099202900c8026480a4022009920190088026900c804401324052009003c9008802400f48044012007c8044012007,0xb070af10ac40a960a680a3b0a0e09e109b309850958092a08fd08d008ba088d085f0831080407d607a9077c07660737070806d906ab067d064f062105f305c5059705690553052504f804ca049d046f0442041603e803bb038d03600334030602d902ab027e0250022201f501c7019a016c013e011000e200b500870059002c0000) else (0xa084be8212da084a68211fa0844604082039010c101f80e40430407e03d010c101f80f40733f099c081fc08203ffe03f01b807ff01b80bc03ffc07e03b00ffe03b017807ff80fc076037fe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80bfe810407a01dfa04101e80b6080f405a01dfa03d01d80b7d01d80b403bf408203d01dc101e80ec05bec07602b00dfb01d80cc037ec07a03b019c081e4082039f204101c8067c8104072029820390148067c80e406e019f203901b80a7c81040720378203901b8066080e406e0299b847fb80e406e017e406e02700bf701c80dc067c80dc066017e204101880a6080c405a011e203101780478810406202fe203101780b65e11f978447780bc056027fc05e02b013fa02d0128037680c405a025c405a025006fa0310168097d01680ac04b880b4056025,0xaa00a8a0a740a5e0a480a320a0309d509a7097909630934090608d908ab087e0850082207f407c60798076a073c070e06e006b206840656062805fa05cd059f05710543051504e704b8048a045c042e040003d203a4037603480332030402d702a9027c024e022001f201c401960180016a013c010f00e200b40087005a002d0000)) else (if page < 3 then (0xfe05f027807ff817c0ae01ffe05f02b813ff817c0b601fbe05b027807ff817c0b604ffe06102f807f0817c0ae01ffe06102f815f0817c0ae04fc205f02d807ff81840be05bc205f02d813fe817409a01dfa06102e80770817409a01dc205d02d8077e81840ba05bf206102c806708164092019f205902b8127081640ae019f206102c815f081640ae049e2061028804788144092011c205102480478814409a011c205102680478814409a049c205102681278814409e011c20510278047881840a204fa204f02480478814409e049c205102781278814409e04da785269e141a784be9e11fa78447081740a204dda05d02681176813409600dd604f025802ed813c09600bd605b027812e7813409600bd604f026812ed813c09a04ba48507881a40a2049c205902881264811c08a009ce04f023801eb813c08e007ce057027811f3812408e0079e049023801f3813c092047ae04f024811e8213b,0xad80aaa0a7c0a4e0a2009f209c409960968093a090c08de08b008820854082607f807ca079c076e0740071206e406b60688065a062c05fe05d005a205740546051804ea04bc048e04600432040403ee03d803c203ac03960368033a030c02de02b002820254022601f801e201b401860158012a00fc00ce00a00072004400160000) else (0x17d0b8df42c37d0a0c081f40ea05d8103e81ec0ebfc0f605b01dff03d81ac077fc0f606b02dfd03d816c077fc0fa07b01dff03e81ec0d7790a0c081e40ea0398103c81d40b30207f03c81dff81dc0ae037fe07703380dff81dc0ce057f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88536e2141b884bee2129b88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881bc0d2051fe06f033813ff81bc0d604fe206f02780bff81c40de02fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06bfa06d02680b7e81c40da02dfa0710368137881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029f20690338127881a40ce029e20690338127c81c40d2067b0853ec2149b08506c212fb0847ec2111,0xb310b1b0b050aef0ac00a910a630a350a0709d909ab097d09670938090908da08ac087e0850082207f407c607980782076c07560740072a071406fe069a063605d2056e050a04a60478044a041c03ee03c0039203640336030802da02ac027e0250022201f401c60198016a013c010e00e000b20084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x7582bc15608beb05d82bc157760af055822fac1760ad055f482a414a089e905c82a414b720a90528227a41620a9052d882a414a089b905882a414bd20a90538296a414e0a5044dc82a414e0a5b1054829c14bce0af054829ebc1520a7043db82bc1520a7e5056829404b5a0a905280968413e09d048cf826c12e08fdb05d827c1377609f04d822f6c13e09d04ddd827c13a09bd705b827c12fae09f04b821edc13e097043eb827c132097b704f826412f3e09904b821f44162091047e8824411e089d1048823c11ba20cd04882373415a091046e6824411a08b9d0488234117920a9048822724132091044d48264122089a904c822410f52091044821e040e2061020c081e40e20418103e81c40830207f0308106040fe071020c081fc0f20418103f81e40c30207f03e8106040fe07d030c081fc0fa079bf85f6fe161bf853efe14dbf8506fe13bbf84befe11fbf8446040fe06f01fc081fc0de05f,0xadf0ab00a810a520a2309f409c5099609670938090908da08ab087c084d081e07ef07c0079107620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870358032902fa02cb029c026d023e020f01e001b1018201530124010e00f800e200cc00b600a0008a0074005e002f0000) else (0x1a20cf0648247841a20cf064f0834419e0cdd10678334193c20dd0688337ac19a0cb045e7833419608beb0678334197b60cf066832f841b20d1064e8833c1920c7e706b831c10fce0cf063821f5c19e0c7043f3832418e087d7064831c10f9e0c9063821f9c19e0c9063eb833c1920c7d1066832418b820bf05e82e7fc17e0b704fdf82dc15e09fff05f82ec13f7e0bb057827efc1760b7057ff830417e09fc105f82bc13f820bf05b82bffc1820bf05de082fc1760af8083f41820bdfd05e82b413bfa0c105e8277f41820bd056e082f415a09dfd05e82ec15bfa0c105e82ef0417a0bb04ee082f41760adfb05d82cc1377e0bb05982afe41720a904cfc8304172099f906082e4153820b90548267e41720b7054dc82dc152099f906082e416f820b905b8267041720b7054ff83dc17e0b7f705f82dc1677e0b7059825fdc1720b7059dc82dc166097bf05c82dc167820b10548247041620ad048d882bc152091ed05882b414b620ad0528236f41620ad052d882b41560a5,0xbc10b920b630b340b050ad60aa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x2f407b7603bb901cdb80dec40635a02dab015d3809e840433e01f9d00ecd806e5c02f220118f007c680362c017120098083fc1c20c18083fc1f20c18083fc1f20e18083fc1fa0c18083fc1fa0e1ff07d83dc1dffe0fb06d82effc1f60eb05dff83ec1d60dbfd07d83ac1b7fe0fd07d82effc1fa0fb06dff83f41f60ebf907a8364173f20f707482e7e41ee0f505cff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0d705bfc83dc1ce0b7ff07c83dc16ffe0f907b835ffc1f20f7073c041fa0f907afe83b419a0aded075833415bfa0ed07582b7f41da0eb066fc83a41920a9f9074839c153fa0e106e8277f41c20dd066ee836c19a09dfd07083741b7c20dd06d8337e41b20c904cfc83841b2099f90708364193b20d70648267841b20d704cfc83841b20d7e106c835c193c20d10648247841a20cd048f0834419e091,0x9f209dd09c809b3099e09890974095f094a09350920090b08f608e108cc08b708a2088d08780848081807e807b807880759072a06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x5601540596c0ac01b00b3f815007e0147e02a00f8028f805401e0051e00a803800a3801500600145401540519c0a802700a33015004c0146402a0090028ba05400e80516c0a801b00a2b815002e0147e02780f801ef804f01e003de009e038007b8013c06000f4f015403d9c09e027007b2013c04800f5d027807401eb604f00d803d5c09e017007ab013c02c00f54027805001efe04801f8021f809003e0043e01200780087802400e0010e004801800212005500867024009c010cc0480130021900900240042e812003a0085b024006c010ae04800b8021580900160042a01200280084f024003c010f505982940ea033012ecc165b3019694149a5012404103fe07ffd03efd81efe40f3ee077ef037f681b7a40d3ce067e1030ef817f740bbb2059d1028e5812f1c08f7e03f,0x96f094d091e08ef08c0089108620833081107e207b307840755072606f706c80699066a063b061905ea05bb058c055d052e04ff04d004a104720443041403e503c3039403650336030702d802a9027a024b021c01d301bd01a70191017b01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x702377eb034eff03f00fc07cfe07c01f80f1f80f803e01e3f81e007e0387e03c00f8070f807801e00e1f80e003e0183e01c00780307803800e0060fe03f0157f00f8055f803c0157c00e0055e00300157f819c07e0277e03380f804ef806701e009de00ce038013b8019c06002767015409dfc0cc03f0133f019807c0267c03300f004cf006601c00999805502667033009c04cfe06401f8091f80c803e0123e01900780247803200e0048e006401800919005502467032009c048cc0640130091fc0ba03f00ebf017407c01d7c02e80f003af005d01c0075c00ba03000eae80aa03ace05d0138075fc0b603f00dbf016c07c01b7802d80e0036e005b018006d6c05501b6702d809c036fe05701f805df80ae03e00bbe015c0780177002b80c002eae02a80bb3815c04e0176602b809802ec8057012005d740ae01d00bad815c0360177f02b00fc02cfc05601f0059f00ac03c00b3c01580700167002b00c002c,0xb030aeb0ad30aa40a750a460a1709e809b9098a095b092c090a08e808c608a408820853082407f507c6079707750746071706e806b9069706680639060a05db05ac057d055b052c04fd04ce049f04700441041203f003c1039203630334030502e302b402850256022701f801d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x12e089043c7822410f4a0858b043eb02580afd81ac057ec0de06bda06b015ed035812fd81b40d7bc0da06bce047013f7033811f7819c04fbc0ce047ee06f033e9033809f4819c08fbc0d2067ea065012ed03280974819404bb40d2065f605f02ddf02d812ee816c037740b604bbe05d02ddf02b805ef815c08fdc0b2057b2057023df02c815fa8156e81565011fa01d006dd0108076100e8036e8074037e807403764072019b2019004f2019004d9010806790108066c806402fc806402f0806402f2c05600bac03600bac01e00bd803c01758034017e00d005c7013801e700b801ee00f003c7004801e7004801ee009003f802400f6007e2c703,0x7d107af078d0778076307420721070006df06be069d067c065b063a061905f805d705b60595057405530532051104f004cf04ae048d046c044b042a040903e803c703a60392037e036b034b032a030a02e902c902a80287026702460226020501e501c501a40184016401450125010700e600c600a7008600660047002900180000) else (0x1a50608107901a80cc064011002800d6a0afe01c00c57f02ac001fa0f40760370179b301d80df2c13c09c04df503981c80a2d280d6f008003c81a00aa038be050027c1340960476b02d813009704351022810c084be05802bc1540a60476d02e813809b0456cc1760b7d282d7bc1d60abfb07783afb41d60abef07683afdc1ce0c7ef073831fdc1de0e7ef074839fd41ca0a5ed0728297a41ca0a5eb073fd836c137be0db04dfb835c12fee0d7063ef835c12fee0df06bec835c12fb20d7063ed835e94147ba0bd04ede827411bba0a104ede828413b4209d046ee82741377a09d04dce826c11b4209d04dec82e4133b20a104cdc828413342099044dc826412f32097044d0826412f3a099cb055822eac11e08b9b047822eac11a08b9b046822f1c12e087c7047821e5c11e087,0x969094608f108bf08a7085d083a080b07dc07c6077c073306f706c8067f06430620060a05e805c605a405820560053e051c04fa04d804b60494047f045d043b041903f703d503b30391036f035a03450323030102df02bd029b027902570235021301f101cf01ad018b016901470125011000ee00cc00aa00880066004400220000)) else (if page < 12 then (0x8f017807c01f00d005801d55009e011007fe03ec1d40dd05d5f02f01760b2055026b4a0ae05602a005d88c36604101f807ed3018404201fafe0ba01d7703041760b00578238117c0090038814409ff20e105c02801320960446941c80c105882bc145a5067830415e0a204fdc01e00ae04001fc0e206e028013406002efe0700300102071aa80d0054028013a09104601c409e02c014007fb01a00ad0540244118071028813c051888150028b4c01c00c5200d0058028012401e0078003e41ec0e806c02e3a11c5c1ca06a0335a62aa04400e2050014808002200eddc6b19e040807bf81f40f007603ac19c0ca05702a80dd9e0a2048823c1095fc15c02e8003841a00c105f02d013e084a204f824411e084b002b010007d03081780b00500167083741b20cd05a0212aa013c03e00fe807038003f41f40f407602f33c14409f0478213fc1be09fe106f833f841be09fdf067827e000e106f03341920a0fc07a8390168074da06b7f837c19ffe0e106fda0270130084c105a028413e084e106082d0142084c105a0284122084fc07c03d41c80b4f807a8390168074d2844016c05001b00c004001100755400f804401fa505b01a80cc036e105a028413e084aa800a003700338198071028f082d01420910425c01e008003f81c40d605002680c3bc1c80cf057828bfc1de0e4067828b4a0ad054e941ca0adfc07c02040e2041,0x10000fa90f770f3b0ef20eb50e760e440e1f0dc90d8d0d370ced0ca30c180bdc0b420ac50aa00a7b0a2409da099b0928091008ee08710835081007ac077006ff06b60684066c062205e605c405a20580055e051404d804c304a1047f0450041403d8039c0360032402b302810244020801e301a7016b00fa00be0082005f003c0000) else (if page < 13 then (0x197c19804cd3865fd3867306601334d19cf2f188416c036c460ba01d65e311e5e31082e80759c8c437e41680ae01a00bafd82d00698881680ae01a00bb1117e4168034bf45d105400a2fd174efd174415802cbf05d1b5056bb4c57fd203c3811bb41c0060dde0e00306b106b01580a9ac0d360ce02769d067013b2f832009188c16c036c400b401a5f805600b2b51554120010afc0900086c434d8152bf1556aa0218108006aa808a042002b641a503a6c834a0f4ba05b02d01676c0b405980cabf833809dc80c8062f2033018be00c005882b81216982800c004000f80760300148083c018008003c81c40dc05001f00c0052020ba05600bc05600bb4c140060020007c03701800b404180040d005a02c01520a204f8244109680a104f82441090007a83901c20de06802d0140084e105f02ec1680a204f8238109fe0fb07b83901960a28083fc1ea0e407082d3b81c80be05b82c015e0a20470213b816e0b005782a811d6980c2021008f6037019a0ca0620232d3008403e0118003fc1dc0e406f02f816e0a2b803c010007103701b00a0029d805b82a414009904b02474a09c04c55409701b80d604701f00c005e00e,0xd850d600d480d160cfe0ccc0ca70c8f0c5d0c450c060be10ba20b700b3e0b260af40adc0ac40aac0a960a640a3f0a0d09db09b60991096c0947092208f008cb08a6088e085c082a080707e407b507860761073f071d06e1066e05e405a80535052004bd0481041003ad0364031a02aa0261022f01e601b4015000ec009600730000) else (0x3e01720b605a02a0131f80f007683a81c80ace0047818003c010ce05d02d816604eff06082fc1680b3ea05d02b815608aa203100c8048022ff03dc1cc0d605b7c03801b20d604c7003641ac0c804c73035819c0c704375036819c0cb0456702b813c090047ff03c01de0ce0577e03741b40cc04e7e03ec1d40da05d6082fc1680b3057e582e81580abe406a03301900b405602a008b901a80cc06402a00d004401c00c5d40e406a03301900453303901a80cc0640114ac0e406a03301900454703901a80cc0640115a40e405a02b01524a07202d01580a97502a00d0038018a2815006801c00c4cc04400a00342404400a0035c41d407a03701b00d604a01553c1cc07603701a00ce0460135fc1cc07603701a00ce0460134441cc07603701a00ce0460135fc1ac07602f01600ae04600b47c1ac07602f01600ae04600b5fc13805c01e008003a01a00650413805c01e008003a01a00647c13805c01e008003a01a00658413805c01e008003a01a00650413005801c008003201600458413005801c00800320160044bc11404a015006801c00c005c7c10c046013005801c008003f4107801c80e1da8e82072e86072e8470307503900d4064e8071707501aba11c0c1cc0e40330193a01c5c1cc066ed60fe03f71637683900c9748b4e0a204f008803d74014409e011007ae916a4144022ba05a7051008ad30270039698130018ddc6c506b015b5883680b4054ddc6c506d016b761b174e19cc190048,0x10e6109d105410180fdc0fa00f640f270eeb0eaf0e730e370dfb0dbf0d830d470d0b0ccf0ca00c3e0bcf0b850b3b0af10aa70a6a0a2d09f009b30983095308ef088b082707c3075f06fb0697063305cf056b050704a3043f03db03a90384036c032002ee02a20270024b021901cd018e015c012a010500e000ae007c004a00320000)))) else (if page < 16 then (if page < 15 then (0x7d02f81780bb055026bf81e00ef075039819df80bd05d02d015809cd0058028012208c0447f030017e0ba057027bc01a20ce0660320121800bd05d02d015809cbe05e02e01600a002040017c0b80580280081f40de06e036c19409aec06803341940c40464900c803401600a004b46033015809004700342009002800c002400dd00d80648318188088ee06f034019e0c6045f602f01600ad05502326407201d00d8068033b0050024411c08c04463029812c08e044021f7817c0a004f826811ddc0be05802bc15408eee05f02bc1540a60477702c015e0aa053023b201300900448218011e00e006883381980c8f807803a41cc0e40647803801a20ce0640243a01b00d00648310111b80d0066832818808cd0058024411c08c0447202d01580a8052828b3015809c04682280190107f03f01e00e00607b03b81d00e7063029bb817c0b0057829811d0007f83d81dc0de05f6f02f814009f04d025b7817c09f04d025811dec0be05c02dc14c096e805c02c01520a60447b02f816e0b2053025b601700a004c82581110007083701b00d00504001c20de06e03601410007083781b00d00507c83d81e80e806c02e2000fd07d03b01b80bc8003841bc0dc06c0342000e106f03701a00a0dc05e028013a09a0464001fe0fa07b037817d0007e83e81e80ec06e40017c0b805802740810007c83d81e80e806c7f030017e0b6057027b0017e0ba05b02b813df40be05e02ec1640aa8002f01700b00500102000be05e02e01400408002f81780b80580102000be05e02c01400408083f01f00f00700302020fe07e03e01e00e0,0x1257120e11c5117c113310ea10a11058100f0fc50f7c0f330ee90e9f0e550e0c0dc30d7a0d300ce70c9e0c550c0c0bc30b7a0b310ae80a9f0a560a0d09c4097b093208e9089f0856080d07c3077a073106e8069f0656060d05c30579052f04e6049c0452040803bf0375032b02e10297024e020501bc0172012800de0094004a0000) else (0xbc02000f207603a01a007140060020007c0380180082d007803801a40cc0640144a80d403a01600ac04400aba01f00f0075039019006940060020007c03c0180082800c004000f807803801050018008001e00e0060020a0030010003e01e00e00617c04001f40f406c02e00f2800c001f00f00700300104b807c03001780a804c00e9701b807c03001780a801d2e03700c005e02a013003a5806c01e00c005a02a0064b80dc03e01800bc04c00e93019806c028013808800d4e03701780a004f023003a9c06e02f013c0940460075380dc050027812808c00ea701b80bc050027812801d7e03f81e80ec06e02f00fa5c06e01f00bc0540260074e80f403e01e00ec05401a9f01f808003f01d00d803d1e02f00f804001f00d003a3c03e010007c0340160074400a00200088038018008880140060020008803801110018008002200e00600229006802c01400920460225200d0058028012408c0088f017807c02000f805801d1e02f00f804001f00d005afc08003f81d80dc05e01f5f810007f03d01b80bc03ebf02000fe07a03b017807d6004001840bc05c0280082c008003081780b805801058010006102f01600a0020a601b00b805002681280194c02e014009a04a022003220050018008002200e0064400a00300100044018008a601b00b805002681100193603b00f8070037013005af008003c81d00d005801c6c82f814009f04b023bfc1f20f407403841afde0e705c02c0152088c1054827c12208c043ff83841b80d00608283fc1fa0c105d82a8135fe0fd07b03781820bbd0058028012208c043fb03781b00d7063025bb81bc0d0067832818ddc0de068033c19408ee806c03401920c60447d03b81d80eb06502ab7814009f04d025811d0007f83e81ec0ee06f7f83e81ec0ee06f02fa000ff07d03b81bc0be,0x14d4147d142613cf1378132112ca1273121c11c5116e111710c0106910120fbb0f640f0d0eb60e5f0e080db10d5a0d030cac0c550bfe0ba70b500af90aa20a4b09f4099d094608ef0898084107ea0793073c06e5068e063705e00589053204db04920449040003b7036e032502dc0293024a020101b8016f012600dd0093004a0000)) else (if page < 17 then (0x16982800c004001f407c0370180082d3155022005001800b40400110077b03b81bc0d8068033c19a08f043f2034019e0c905d02bc1580ab051023810955023e090037014007c030017808002200ec0048014007c03c01c00c00400110070033a019a0c906082d01600a90510244108010a703380e406e02f015009e04d024808801d0007f83f41f60f907082e01400780306942000ff07b83b812007c03c0180021dc0e406f034019e0b0057828811c084d283b819e0be05a028814009f042013b841a00c905802b4144099048823c109d80e106683241680b005102441180848003f81b80c205b028013c07c02000755403701ac0ae050027811c07c030017c001fc0dc06102b814009e03e010003b901a00b405782941400910470210021dc0d006782f814409f047021009c01eaa812e03700f807603001780a401d55022005001800b4040019008803aaa044012006102780c005a019008e941c20b705a02bc14409f0470212aa04b80dc04b01f00dc06002f0077203401680b0052828012208e0426f02f816e0a2050027c13a08e0426782dc1520a204f827412208400f68033c1600a9051028013a09104770833c1600a9051027412208e0426941760b705582a414c09f04d825aaa05380dc05e02b813c03e01b00bd5408f01780b603e010007c03200e8003b81c20d0067828011c0600274001e00de06783241400700306941bc0be051028013e08e04277034019e0a2050027c11c0848003841bc0d006482d0140084ee06f034019e0cd0510238109b30d283f41f40ec06e02f016955023c05e01f007c03a01a008f4238182d014a084035019805b7804001e40ec06802c010406f7c0b6050027c134098047021b4a0e105f028813e09104277038419e0a204f82441090007e83b01b80bf05d82ce000ff077039016e0a204fc001fe0ee07202ec14409ff505b02d01660a503a80978417c0b404f826812c084e105b82d013e09a0470213901680b10578294122084d806483041520a004c825a9c067028013c0940270074001f20e706c02dc1520788003fc1f20bc05b82800810005f02f01520a505001033c1920a604b024411c0878003fc16e0b00548280081ec0ac05401d007003600a9401a007003001480980111002800c002200e00600227407a01f00f00760320155f010007d03a01b00b803c,0x1aa91a3619c3195318c9183c17b21728169d161f15a1152414a6142913ac132f12af123211b5113810c510520fdf0f6e0efb0e8b0e1b0dab0d3b0ccb0c5a0be70b740b030a9f0a3b09d80974091108ad084707e1077d071a06c3066d061605bf0568051204bc0466041003ba0363030c02b5025e020801b1015c010500ae00570000) else (if page < 18 then (0x32f84001fa0f907082800e2051027f410d283841bc09103e01e00e2051027f4108083840f8078d6217e04f02000fe076037013c07dfc09e02080fc05fa508003841bc091038814409fa508003781a00ce04881f00c004edde1a507f83d41c80de04881c40a204fafe1a504f0104043b308003fc1c80de05f02ec14409f03e01e00c0036d284001bc0ce04f81c40a2011d906941fa0f98003fc1fa0f907203841bc0be05d828813fc00ce0388144023a50700240082021d283fc1c80de067027c0e205101d00d8023a506f033817c0ae048023c0fc04101d00d8042010d283fc1c20de06702f81760b7057024011e07e01d00d802169828011006002000a003e018008002200edf0678300102071ff07d83dc1c80c70515540b881b80a003e01800bc04001100769425c0b603701a407c03001780b401da50800378140090038814409fd041ea07c03c01d6d30240082021d283fc1ea0e406f0280120071028813f4a0ba0480104074021d6217e08f02000fe06e02a00f804001f00771707f01c80e206f017e942800f506002000fe07503700f807403601800b005002000f803ad3044008203d01c80c005a025010004401dac42fc08003f81d80dc05402780fb4a09e0480104043c0caa812f07803900e206e028013c09a04901c00c005e0290075a6097830010005e01f00c004001f0077032aa069425c08403881b807c03001780b401dac40be054027807f771b140be04f00fc001f20e106f03401680a00426940e70007e83841bc0d005a02801090007e83841bc0cd0500246820f004001c80e206e02800f806002f01600a001d0007083781680a004201c40a204fb4c14006002000f203e01d80c0041a6c1c80ce03881bc0c802ff004001c40dc05001f00f406002f016803b4a0e004f010404374034a09e0208087fc1e00c005f82b813c09004782134a0fc05602a00f96980abd0434a0ff07b83b81c207c03c7f83c01800bf057027812008f04202022007102480c0052020008803b4a11006402a00e2030014008002200ee820fc03e74107c01e34a0ff06002fc15c0a804802000e2020008003ba1197c1fe0f607703901b00d006782ec15a0a204782100d40660260122020ff07803841800ae054024010007101f008002000ee8470307201c40de064017e940e406a0330190058028,0x1a761a031983194418d11895183117c017401701165c15f815c8153d150114c41439139412d51248120c11c3114310c5106110220ff00f720f280e9b0e4f0d760ce90c760c390b6b0aeb0a510a1209d3096f095908f5089e07f90788071506bc063205f505b60546050904f1048b040e03aa032c030702e2024a016200b000570000) else (0x6ef0b804bc1e00e006703001680a204f02000e206e02f00f807203401800a404a022010003b77155034a0ce060027810006e01f00c005e029010003b8195501fe0f0072037819c0c004f024410007103700f805e029010003aaa06941fe0ce06002b415009e04882000e206e01f00bc058028010003aaa01b80bc05002780f8056027010007c01dfe0f0067830015c09e04782000e206e01f00beaa05040dc03e01800bc052025010004401d978b4c1a50a003fc1dc0e407083781800be054020007c0300107f83e41c80cf05f02a014407102880a0023fe0f006002a011e08003881b807c02f010da82aa8240082021e06170078039010007d03881b80a0030014f42381955025c0e4037019007c03001780a401da506002b015008f04001b806002f01678030015008f04001c40dc02f016dd00d2823c082021f006002b815208f038e941fe0fd07c83b81c80de05f7f83ec1ee0e405d8288102071020e941c80ce05601c40de02fb4c0f006002000e206c034014007c030010004401dac42f817808f03fc1dc0de05f02000fa07903a01b00d005401f00f004001f0075a60d2850018008003e81e40a803e01980c0041d00e2e06a0337f83f41c80e106f033c17c0a2d6214104001fc0dc05401f008003e00e,0xe9f0d760cc20bda0af20a6509ce0941087307e9075f0720069305f9057b050b04cc0483041f03af035802b101af011500e300800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1178 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3493 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000008000000000000001000100004001001000044000000100024000400000004211022500004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3494 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3494 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3494 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3494 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3494 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3494 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3494 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3494 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3494 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3494 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3494 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3494 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3494 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3494 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3494 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3494 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3494 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3494 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 26, refAt (1152+i.val)<3494 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1178) : refAt i<3494 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := seedPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := seedPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := seedPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<3494, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1178) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3494, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1178
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780ff8001e039a000780e58001e0abe000782b78001e074e000782998001e0c420007806d8001e074a0007825c8001e0d260007832f8001e0cce000783398001e0cfa0007823e8001e0ba20007823f8001e0b7a0007806a8001e07a6000780678001e07aa000782b08001e0c720007831b8001e0cd6000783318001e0d2a0007832d8001e0c7e000780288001e07020007812e8001e012e000784578001e0d460007827d8001e06c6000782c68001e0c2a000783048001e0c36000781208001e047a000781818001e060a0007833f8001e07ae0007808e8001e0fca000781b98001e0092000783f88001e100e000781bf8001e000e00ef83af803be0b2200ef82ab803be00f606a08024c0e04009300ef0024c02d4009300b30024c0f84009308cf0024c176c009303310024c067c009301650024c1c640093039d03f6401160cb2004582af801160ade00458335801160cc6004581d3801160a660045827d80116074a0045825c8011606c6004582e5801160b72004582c3801160b52004581e980116079a00458349801160d2a004581d78011607aa00458304801160cbe0045832d801160ac200458333801160c7e0045831b801160c7200458339801160c2a0045833e8011607ba0045823e80116029e004582e8801160ba60045823f80116038e01108007c1884001f048f0007c033c001f00d50007c0e04001f06590007c0e9c001f03a50007c244c001f00970007c245c001f09190007c0974001f03a10007c14cc001f04b90007c157c001f056f0007c19ac001f06630007c1a44001f04fb0007c22bc001f03630007c0dbc001f09150007c03c4001f00f30007c197c001f06650007c199c001f00510007c19cc001f064b0007c19d4001f067d0007c1584001f047d0007c18dc001f06390007c1744001f04bd0007c11fc001f05bd0007c2214001f064f0007c003c008b05c50022c16dc008b08e30022c247c008b08df0022c232c008b06150022c01140093004900e7c186c039f06c900e7c0444039f01cf027ac072c09eb01ff027ac072409eb06c3027ac1f9409eb0021027ac201c09eb0195027ac064409eb0197027ac222c09eb08cf027ac1b6409eb064d027ac0c3c09eb0199027ac13d40de707270379c0e2c0fd9002181b780086004206f3800681bce000606f3832681bce0b2206f382d781bce05da06f3824e81bce0c5a06f3833f81bce0e4e06f3837981cb6071607ac8361c157c0d8705610361c18dc0d8706150361c16dc0d8703a70361c0e940d8700510361c22bc0d8706a30361c13ec0d8703710361c01640d87005b0361c18f40d87069d0361c14040d8703390361c20740d8707190361c0abc0e59011182de80446123a011180de80446032a08ce8007c19f4001f047d0007c1744001f047f0007c1964001f03a70007c0e94001f00510007c03cc001f036f0007c036c001f00970007c157c001f056f0007c19ac001f06630007c22bc001f06a30007c14cc001f04fb0007c12e4001f089f0007c22f4001f08ef0007c1a54001f05a70007c1854001f08f10007c18fc001f061b0007c0c0c001f03050007c19fc001f03d70007c065c001f08bb0007c06f4001f01cf0007c0724001f01d10007c0474001f07e50007c201c001f00070007c003c022305910088c176c022304950088c1274022304b50088c1f640223011103d6404760702011d80468047600b2011d802d804760b22011d834e80476023a06c382a381b0e067206c3835081b0e0e3206c380cd81b0e073a06c28442c0e9c110b05330442c13ec110b05cb0442c16e41179048f832c8123e074e048f81d28123e1226048f83108123e012e048f848b8123e1232048f812e8123e0a66048f825c8123e0abe048f82b78123e0cd6048f83318123e0d22048f832e8123e09f6048f81b18123e1242048f8247822160b72088582e2822160b6e0885845482216110a0889807f82226039a088983f08222600d6088980de82226111208a7831f8229e0c8a08a780a0818c2111306210444c025c111303630444c03fc111307e10444c015c111303a10444c0e94111309270444c2164111306430444c2224114f03bf0453c17c4114f03b70453c23740bd9088582db822160c420885804b822160cb2088581d3822160a660885827d82216074a0885825c822160ade088582af822160ffa088580338221600de088583f0822160396088580de82216125208858347822160cbe08858333822160ce60885833e822160c9e088580a0822160bda088582c982216110a08a68494c1884125307fd0494c02a4125305b70494c196c125306290494c23840c8508a98310822a6012e08a9832c822a60abe08a982b7822a60cd608a981d3822a60a6608a981d2822a6097208a98457822a60cca08a981d8822a607de08a98347822a6028208a98454824a611b609298048824a6038e092983f3824a60fc2092980de824a6037e09298269824a609be0929827882202091f09130247c2484091f06590247c1884091f00970247c245c091f09190247c157c091f056f0247c19ac091f06630247c0e9c091f05330247c0e94091f04b90247c22bc091f03630247c24a4091f06e70247c24b4091f063f0247c15e4091f065b0247c18c4091f068f0247c1a54091f065f0247c1994091f06670247c0144091f06730247c19f4091f047d0247c22d4091f092f0247c03e4091f00ff0247c0734091f07bf0247c1f34091f07e70247c1f84091f048f0499c126c1267005b0499c01ac1267057d0499c13c40385092f8310824be074e092f8299824be074a092f825c824be0abe092f82b7824be0cd6092f8331824be0d22092f83fa824be0ffa092f8033824be0166092f83f0824be0af6092f8049824be095e07cc8496c1964125b03a70496c0e94125b025d0496c1884125b00970496c22bc125b06a30496c14cc125b04b90496c15bc125b055f0496c24b4125f00510497c24c4125f047f0497c246c125f092f0499c03fc126701cb0499c0e34126705a70499c24cc0ff9) (ReplayFast.packedGroup 3 0x78003803c60b4e00f181ee803c6027a00f18088803c603a600f180e8803ba000f06590003c157c000f056f0003c0e9c000f05330003c1884000f00db0003c0e94000f04b90003c1a4c000f065f0003c199c000f06730003c19f4000f047d0003c1744000f047f0003c0354000f03d30003c033c000f03d50003c1584000f06390003c18dc000f03db0003c0974000f00970003c13ec000f03630003c23c4000f01110003c074c000f01d10003c03bc000f06550003c1634000f06150003c001c01e3061b0078c065c01e303050326403be009200ef83eb803be0fba00ef83da803be0f6200ef8265803be098200ef8343803be0a6a06528024c05b4009301670024c194c0093053503434001e0392))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7848b8001e12320007812e8001e091e000781c08001e01aa0007806d8001e019e000780078001e008a000782998001e0972000782b78001e0abe000781b18001e07a6000781ed8001e079a000783498001e07aa000783738001e07b20007832f8001e0ac2000783338001e0c6e0007831c8001e0ce60007833e8001e08fa000782e88001e08fe) (ReplayFast.packedGroup 0 0x784898001e0c420007804b8001e0cb2000781d38001e074a))))
def a0 : List (Nat × Nat) := [(3,0x1fe0f006002b813c08f04001c40dc02f), (7,0x1fe0f006002b811e08003881b805e021), (16,0x32f955029814408003901c20de06881900a002b0148084022009), (34,0x3fc1e00e406782f815008f04001c40dc03a01b00c004001e), (36,0x6b1030817c0a804f), (119,0x1ac42c014e04001b80c2054028013c04000e), (136,0x38185c01ea0f007202000ea0710370140060029), (583,0x1fe0f006002b811e08003881b807c02f), (1090,0x1a5067823c082021), (1108,0x1e00ce06002a012008003881b807c02f01600a004000e), (1175,0xafe1a50a0030010006e02f00f806002f014808003e00e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b000ac225c002b00db000ac18fc002b0643000ac1904002b0683000ac1a5c002b0905000ac005400cb05d30032c03dc00cb07f50032c1ff400cb06290032c02a400cb00b50032c02cc00cb06710032c165400cb088b0032c1b6400cb05610032c23a400cb00cd044640056035e001580d480056074e001581d28005600a2001582af800560ade00158324800560cde0015833c800560a660015825c80056115e001583518005611060015823f800560ba20015823e800560cfa00158339800560cce0015832f800560d1e0015844b800560c8200158341800560d2e00158482800560cb60015831f800560c420015806d800560b52001583a08005606ea001581cb80056012e001580dc80056029e0015832b8005612060015849280056111a0015807c8005601fe0015807d8005602020015800a80196018600658022801960b2a006583048019606ae0065844580196016a006580328023e0fd2008f84038023e00ee008f80018164200cb03a70032c0e9400cb00510032c12e400cb08af0032c023c00cb00590032c164400cb00390032c1f3400cb07cb0032c1f4400cb04c70032c07bc0db50045802b801160152004583f480116100e0045803b8011600060590800ac0e9c002b0533000ac0e94002b04b9000ac157c002b056f000ac19cc002b0667000ac197c002b068f000ac225c002b0649000ac19c4002b00150022c1654008b06090022c1584008b0615031b4005601f60015807f8005601f20015806d80056074a0015825c80056115e001581d38005600a200158369800560ade0015802b800560152001583f480056100e001583fc800560046001580048005609360015836c800560f9a001583e58005606d600158066800560d6a0015826380056099206da8007c16a4001f06590007c1884001f08bd0007c157c001f03a70007c14cc001f07410007c0dd4001f00970007c22bc001f06a30007c15bc001f066b0007c13ec001f03a50007c12e4001f03630007c1774001f06650007c0fc4001f03cd0007c0ec4001f08810007c19cc001f068f0007c036c001f04d90007c1354001f04d70007c19f4001f06390007c242c001f047d0007c0ea4001f03870007c248c001f014f0007c0524001f014d0007c0fdc001f03f30007c240c001f03f90007c241c001f01e90007c03e4001f01fb0007c2424001f00c30007c0334001f03e90007c176c001f00b70007c1e8c001f07ff0007c0e24001f039904434001e0c420007804b8001e12260007832c8001e074e000782998001e09f6000781d28001e0972000782b78001e0abe000781b18001e122e0007848c8001e04ba000782478001e07020007806a8001e01b6000780678001e001e000780228001e000e001582e2800560b6e0015800a8019600ca012580798049600e2012580e980496038e012580e580496039a012580e88049602da0125832180496078201258092806160cb60185837d806160d1e01858077806160cbe0185823e806160cce0185833e819ca02db03a700b6c14cc02db03a500b6c12e402db055f00b6c15bc02db066b00b6c198c02db069100b6c1f1c02db07ab00b6c01a402db006d00b6c002402db000300b6c1f9402db07f100b6c125402db04b700b6c164402db057b031f401c60cb2007181d3801c6074a00718028801c60a660071825c801c60ade007182af801c6037a00718303801c600e2016d8035805b60322016d80cb805b602ce016d83e3805b60c86016d81db805b60772016d832d805b60ac2016d8347805b60c6e016d831c805b60cbe016d8088805b60cce016d823f805b60ce6016d82e8805b608fa067c80b3c0e9402cf04b900b3c22bc02cf009100b3c04ac02cf07e500b3c13c402cf06d300b3c1b4402cf07f900b3c120c02cf049d00b3c1f6402cf07d700b3c13140ecd012581d080496076e0125846e80ee201e706590079c157c01e7056f0079c192401e7066f0079c19e401e703a70079c14cc01e703a50079c12e401e7064f0079c0efc01e706310079c194401e7041f0079c10ac01e7067d0079c18fc01e705d10079c158401e706730079c11fc01e706370079c18e401e706670079c044401e7065f0079c071c01e7068f02e9401960b6e006581d38019609f600658299801960b8a006581d08019611c2006581df80196076e006581dc8019611ba05ec800ac16dc002b0659000ac157c002b056f000ac19ac002b03a7000ac14cc002b04fb000ac0e94002b04b9000ac1774002b0665000ac0fc4002b03b1000ac0fbc002b03e7000ac0fa4002b0673000ac1a3c002b0141000ac1584002b067d000ac196c002b0637000ac11f4002b063f000ac0194002b01d3000ac071c002b01d1000ac223c002b07ab000ac1f1c002b00ef000ac0fcc002b0593000ac1854002b05af000ac0fb4002b00150079c006401e705910079c00040bb50065832c80196074a006582b78019607ce006581f4801960ac20065831c8019609b2006583b48019600fe006582ee801960ce60065833e8019608fa0065831b801960282006581f880196097200658457801960abe006580de80196037e00658079801960c2a006581f980196023a00658032804960fca01258278804960ff20125844080496092a0125824e8049609ba012583d580496025607d88032c0e9400cb056f0032c1da400cb00650092c12e4024b08af0092c137c024b08810092c1f7c024b04ef0092c1224024b04910092c1f64024b012b03e340476030a011d8097803ba01e705b70079c0e9c01e705330079c208c01e700f3008ec0e44023b018d008ec15c4023b03f7008ec156c023b0331038c403ce0bba00f38339803ce0cfa00f3823e803ce0ba200f3823f803ce074a00f382b0803ce0c7200f3826c803ce115e00f38351803ce110200f3834e803ce033200f3819c803ce07f200f381a381c6201e301410078c024401e3012f0078c223c01e307ab0078c1f1c01e305af0078c0bb401e3035d0078c18b401e303ed0078c1d8c01e301250078c0e0c0fb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d5000ac1204002b047f000ac1744002b047d000ac19f4002b0673000ac1774002b0667000ac013c0c8d000f80038003e0366000f84898003e0cb2000f82af8003e0ade000f83248003e0cde000f833c8003e074e000f82998003e09f6000f81d28003e001e001582e58005611460015802880fba001f00070007c06bc001f01a90007c0e5c001f06210007c025c001f09130007c1964001f055f0007c15bc001f06490007c19bc001f06790007c22bc001f06a30007c0e9c001f05330007c13ec001f03a50007c12e4001f03630007c1b9c001f08bd0007c226c001f000f000ac0144002b0883000ac11fc002b05d1000ac11f4002b067d000ac19cc002b0667000ac197c002b068f000ac1a4c002b) (ReplayFast.packedGroup 2 0x784898001e0cb2000782af8001e0ade000783248001e0cde0007833c8001e074e000782998001e09f6000781d28001e000e000f80d48003e035e000f80d98003e002a000f8007801960b72006584518019600a203ee800ac22bc002b06a3000ac15bc002b055f000ac0e9c002b03a5000ac160c002b))))
def a1 : List (Nat × Nat) := [(3,0x7f83c01800ae04782000e202f), (10,0x1a507282a00d4066), (34,0x55409704a00d004101f00ec06e03001780a402200e), (56,0x170078039012008003881b80a004f01d00d806002f01600a404000e), (120,0x69425e10007403901c20de06882a014007103701b409e030014008002200e), (121,0x3c01c80ce04802000e206e028013807403601800a404000e), (142,0xd6212f04001b80c2054028013c04000e), (179,0x69422206e03681980c8050027812007403001780b004c00e), (182,0x34a1400970440180080037014006002f014808002200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e901f1401ae0c42006b804b801ae024a006b832c801ae074e006b81d2801ae00a2006b825c801ae115e006b82b7801ae03fe006b83f3801ae0fc2006b802c801ae00b6006b8035805de00ce017783fe805de01f2017780e6805de038601778278805de0afa0177836a805de00ee0177824d805de0eba017783e6805de0f96017781d4805de098e0177831c805de097a0177836d805de02ee032980bc8117a03ff055f00ffc15bc03ff064900ffc19bc03ff067900ffc0e9c03ff053300ffc0e9403ff04b900ffc22bc03ff009300ffc03fc03ff020900ffc1fd403ff00bb00ffc11f403ff065100ffc19f403ff067300ffc199c03ff065f00ffc1a3c03ff089700ffc22e403ff064100ffc05fc03ff08b300ffc1a6403ff047f00ffc1a940b7900bb8457802ee0ba200bb823f802ee0b7a00bb8352802ee0d3200bb8463802ee097a00bb822a802ee084200bb831c802ee02fe00bb81d4802ee0ac200bb83dc802ee0176042c80fdc196403f703a700fdc0e9403f7005100fdc23dc03f7025d00fdc025c03f708af00fdc1a8c03f7056f00fdc157c03f7036300fdc245403f7089f00fdc23bc03f7065f00fdc18fc03f7066700fdc19cc03f7067d00fdc11f403f7064f00fdc174403f7047f00fdc16f403f7091b00fdc1a9403f7012f00fdc072c03f7020900fdc1a6403f708f900fdc07bc03f7017f00fdc05d403f7017b00fdc0f6c03f7068700fdc14d40ca501ef8339807be0cfa01ef823e807be0ba201ef823f807be0cb201ef81d3807be074a01ef8028807be04ba01ef8457807be0d4601ef83dc807be03de01fb80de807ee0c0e01fb80c8807ee09da01fb834e807ee0a8e06a080f7c0e7403df067300f7c19f403df047d00f7c174403df047f00f7c16f403df065900f7c0e9c03df03a500f7c014403df025d00f7c22bc03df06a300f7c04e403df013500f7c193403df067f00f7c07bc03f706a100fdc07ac03f704ed00fdc07cc03f7088d00fdc070c03f7067500fdc0ca403f7031b00fdc0adc03f7019500fdc23ec0e4101ef811c807be074e01ef81d2807be04ba01ef8457807be0d4601ef8299807be09f601ef82af807be064e01ef8432807be0a8e01ef8140807be0d3a01ef83c4807be09ce01ef81c281f6a039f067d00e7c11f4039f05d100e7c11fc039f05bd00e7c0764039f01df00e7c222c039f069d00e7c151c039f06a100e7c07ac039f088d00e7c23ec11fd01c9832c80726122601c9800380726122e01c98061807260c4201c9847b80726074e01c981d280726012e01c9848c8072604ba01c982af807260ade01c98335807260cc601c982998072609f601c9825c80726115e01c981b1807260b9601c9844280726030a01c98347807260d2a01c9832f807260cce01c98339807260cfa01c9823e807260ba201c9823f807260b7a01c98352807260d3201c980dc80726039e01c983fe80726039201ef8033807be00de01ef83f0807be039601bc80e7c2404039f092700e7c15e40c7d01c9832c807260abe01c982b780726074e01c9829980726074a01c9825c8072606c601c9831080726012e01c980038072611ee01c9848980726122e01c980618072609f601c982e580726110a01c980c2807260d1e01c9832f807260cce01c98339807260cfa01c9823e807260ba201c9848c8072604ba01c98335807260cc601c9834a80726115e01c9823f807260b7a01c98352807260d3201c980dc80726029e01c9832a807260b6a01c980a4807260cfe01c981c380726024a01c98325807260c5601c983fa807260ffa01c981bf8072600ce01c980368072600de01c983f080726012601c9804880726039601c98104807260f8a01c980e180726118e01c981b080726072a01c9825e807260ebe01c9831c807260a1a01c982b0807260ace01c9837a807260a0601c982ae8072605e2078e80dcc17440373047f00dcc0e9c037303a500dcc01440373053300dcc12e40373055f00dcc15bc0373066b00dcc198c0373069100dcc1974037308af00dcc1a8c0373064500dcc0f040373091b00dcc024c037302090463406160c420185832d806160c7e0185832180616124e018583fa806160ffa018580338061600da01858059806160fc2018582ed8061601220185825b81f12024b06210092c015c024b00a90092c1f84024b00ff03fe4030e0c4200c3847b8030e012e00c3848c8030e0abe00c382b78030e0cd600c381d38030e0a6600c3827d8030e074a00c3825c8030e06c600c381fd8030e0cca00c381e68030e0d1e00c3848a8030e0cb600c3831f8030e0186012581f7804960dce012580bf804961172012583f3804960fc20125849580496070e0125809e8049602720125809a8049607e6012581f58049607da012582c6804960472012582ef804960bc2012581438049610ce06028061c0d8c018703f10061c18840187055f0061c15bc0187066b0061c1994018709150061c1774018706730061c19f40187047d0061c2404018703a70061c14cc018703a50061c12e40187068f0061c196c0187063f0061c025c018704fb0061c172c018706430061c0194018708770061c236c018702050463401960bba00658339801960cfa0065823e801960ba20065823f801960b7a006581f8801961202006583fa80196074e0065829980196074a0065825c801960abe006582b7801960cd600658332801960d1e0065831080196070e006580a7801960292006580a68019607e6006581f68019607d6006582da8019600ca00c380478030e114a00c380618049607ee012581fc8049611f601258187804960636071e8047c0f9c011f03f10047c1774011f06730047c19f4011f047d0047c2404011f03e90047c1584011f06370047c230c0c71006582ee801960ce60065833e8019608fa006582e88019608fe006582de801960ffa006583108019610fe006580568019607f20065847d8019607ee0065818d80196061e071e8007c1c44001f07770007c0de4001f037d0007c1584001f06370007c230c0c71) (ReplayFast.packedGroup 3 0x32700e4c09e40393069d00e4c1734039304e700e4c0e140fb50177848b805de0c420177832c805de0abe017782b7805de0cd6017781b1805de07f601778332805de01ba0177848a822a2018706590061c0e9c018703a50061c244c018706210061c025c018709170061c24640187025d0061c001c0187055f0061c15bc0187066b0061c198c018708af0061c1a8c018705330061c12e4018703630061c23dc018700c300bbc014402ef01c900bbc1b9402ef06e700bbc07ec02ef012500bbc01ac02ef069500bbc0f4c02ef065b00bbc18fc02ef093100bbc11fc02ef091b00bbc03fc02ef07f500bbc1ff402ef062900bbc02d402ef00b300bbc0f5402ef03e100bbc176c02ef056100bbc033402ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8af00e4c16f4039306a500e4c1a64039308e300e4c0e9c039303a500e4c01440393025d00e4c1a8c039307b900e4c0e74039301fb00e4c1a840393054700e4c072403ab069d00eac232403ab01d500ffc07b411f501fb80f5807ee09da01fb847d807ee032a01c280e4c1964039303a700e4c0e940393025d00e4c22bc039306a300e4c151c0393) (ReplayFast.packedGroup 0 0xe4c19640393))))
def a2 : List (Nat × Nat) := [(7,0x1a50a003f81800bf057027810007f03700f806002c014008003e00e), (50,0x1a5067830015008003f81c40dc05101f00c0058028010007c02200e), (53,0xfe078033818008003881b807c02f014808003e00e), (71,0x6941800a804001fc0dc03e01d00d806002c014008003e00e), (93,0xd621a50bf04781fc0ce04001b807c03d01b008003e00e), (97,0xf006002b813c08f04001c40dc02f), (146,0x18008003700f806e03001780a404000e), (187,0x7f03c019c0c0054024011e08003881b805e028), (194,0x2d3030012008003700f806002f014809404000e), (220,0x1ac434a0e404802000fe06e01f00c005e029010007c02000e), (228,0x38185f82e014e08083f81e00ce06682b815a09004001dc0e206e02f013c08203e01800a404200e), (231,0x74232f83901c20a003f81ec0ee071032014409e037), (247,0x31185f82e014e07803b81c20ad04882000fe07703881b80bc04f01f00c005200e), (253,0x7410b804041e00e104001fc0f607103701ac060029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d100ffc22cc03ff068300ffc11f403ff065700ffc19f403ff067300ffc199c03ff065f00ffc1a3c03ff065b00ffc18fc03ff091b00ffc024c03ff012f00ffc1efc03ff07cd00ffc210c03ff068900ffc14d403ff068500ffc210403ff003302ed40756070e01d582d38075611ea08f28004c1884001300070004c173c001300db0004c0064001302210004c0894001302270004c0e8c001300970004c1964001303a70004c14cc001304fb0004c0e94001304b90004c22bc0013056f0004c157c001303630004c172c001308850004c23640013000900eac178c03ab047900eac11ec03ab069900eac0f2c03ab08e900eac1a9403ab05bd00eac11fc03ab05d100eac11f403ab067d00eac19cc03ab066700eac197c03ab068f00eac196c03ab063f00eac01b403ab05d300eac024403ab07e100eac216403ab005700eac10dc03ab05610214401b6070e006d80a4801b6029a006d8229801b6088e006d818d801b6061e071e8004c001c001308d90004c1964001306210004c2214001303a70004c14cc001304fb0004c172c001305cf0004c036c001303a50004c0064001300510004c013c001302250004c089c001302290004c0e8c001300970004c244c0013055f0004c15bc001306490004c19bc001306790004c22bc001303630004c226c001300c30004c0974001305870004c06c4001307810004c1824001307370004c0e1c0013086d0004c243c001306350004c0eac001306370004c18e4001304bd0004c233c001307f70004c002400db06410036c16f400db07e10036c1a0c00db06570036c015c00db00690213400260ade000981d28002601220009807f800260f8e000983d58002600da00098004807560fd601d5825b81b2a018700c30200406c60b0e01b183c0806c60e6e01b1830b806c611ae078e8061c0e9c018705330061c157c018707410061c101401870067044c400660c42001980038006604420019811280066044e001981148006607460019804b8006612260019832c800660abe001982b7800660cd6001981d3800660a660019827d80066074a0019825c8006606c6001981fd800660bba001983328006607e6001981fb8006607f200198339800660d1e0019848a800660b4e0019832d800660c7e00198033800660e82001981ba800660186001982dc800660b8a001982c98006607de001981d88006611fe0019800c806c6012201b18095806c602ee01b181c0806c6019e01b1847380fa202ef065900bbc22bc02ef03a500bbc235402ef07e700bbc1f8402ef00dd00bbc04d402ef088100bbc135402ef04d700e0404d600c20135840a804d6093a0590806ec1f9c01bb0601006ec13dc0fb1001981d3800660a66001981d2800660972001982af800660ade00198335800660cca0019834780066111e001983d5800660b5e001981878006607da0019839380066003200dd818e81a32018706590061c0e9c018700070061c0e8c018709130061c1884018702210061c0fec018702290061c0fcc018702270061c0fdc018702250061c0fe4018700670061c1774018706730061c19f40187047d0061c17440187047f0061c16f4018705330061c0e94018704b90061c157c0187056f0061c19ac018706650061c1a3c0187065b0061c18fc018705a70061c2454018703f10061c025c018704fb0061c22bc018703630061c173c018700db0061c01a4018706e70061c0fbc018708fd0061c1634018708b50061c22c4018708ab0061c0c14018703ed0061c0fac018708710061c04bc018707e70061c24ac0fc1006982d3801a60cb2006981d3801a60a660069827d801a60b960069844d8240a00cf054b0033c152400cf054d0033c1e7c00cf05ab0033c0c5c00cf0345038b4001e12260007832c8001e0abe000782b78001e0c92000783378001e0cf2000784578001e074e000781d28001e000e00678033801a60362006980d4801a6035e00698462801a608d2006981fd801a6002a00698320801a600a20069834b81a0a00cf00070033c188400cf00970033c244c00cf06590033c0e9c00cf05330033c13ec00cf03a50033c0d8c00cf09170033c246400cf025d0033c030c00cf05b90033c171400cf01770033c04d400cf00670034c035400d300dd0034c033c00d303cb0034c117c00d301410034c01c400d301c70034c072c00d301cd00b64019e0cb2006781d38019e074a006780288019e0c420067804b8019e0a660067825c8019e0abe006782b78019e0cd6006783318019e0d220067832e8019e115e006783518019e030a006783478019e0cbe006783338019e0ce60067833e8019e08fa006783278019e0ba20067823f8019e0b7a006780e48019e0fc20067848d8019e00ce00698034807560c8a01d583fe80756028201d5807b81f1a0393062100e4c1964039303a700e4c14cc039303a500e4c12e40393055f00e4c15bc0393066b00e4c198c0393069100e4c13ec039300ff00e4c072c039307f500e4c1ff4039300b500e4c01bc039300b300e4c06f40393038700e4c05040393013900e4c17b40393064300e4c0eec039305b300e4c164c0393057b00e4c20dc039300cd047d404d60cb2013581d3804d6074a01358028804d609f601358299804d60b8a013582dc804d604ba0135804b804d60972013582af804d60ade01358335804d60cc601358348804d6115e01358351804d606c6013581b7804d6122a01358471804d6123e0135832f804d60b6601358333804d60ce60135833e804d608fa01358327804d60ba20135823f804d60b7a01358352804d60d320135806e804d6123601358097804d6039601358104804d6026a01c980de80726123a01c980ca80726032201c980cb8072611f601c9834e807260c9a01c982a3807260b5e01c98350807260b16067e809ac1964026b08af009ac1744026b047f009ac16f4026b06a5009ac1a64026b036f009ac0504026b013500e4c2344039303c100e4c0ef4039308bf00e4c072403ab017500eac05ec03ab068700eac14d40ca5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x299848980a66044e0299802780a6601860299812e80a6603fe029980ea80a6609f6029982af80a660b1a029982d380a6600a2029982b780a660c920299833780a660cf20299845780a660d460299832880a6611e60299822d80a6608ba029982e880a6604820299811e80a66047e0299818180a66060a0299847480a6608fe0299822480a660876029981d580a66032e029980e080a66072a029980cd80a660d42029981a180a66056e0299814780a660df20299819881c62051f02b70147c0d0c051f08e90147c0eac051f05a70147c0e9c051f04fb0147c157c051f070f0147c0a64051f02950147c0a3c057f0785015fc17ac057f055d015fc1694057f02bf03af40ade056e031b813c81d7a041306210104c02a4041300270104c1fac041304af02ed403d60cb200f581d3803d609f600f582af803d606c600f5804b803d6045200f582e7803d603fe00f582c6803d601b600f581d2803d600a200f58112803d6044e00f581d1803d6115e00f58351803d60ade00f5807a80826122a02098477808260cbe0209831f808260cce02098339808260cfa0209823e808260c9e020982e88082608fe020982de8082612360209844580826111a0209845880826115602098182808260cfe0209845d8193203ff00db00ffc0e9c03ff03a500ffc014403ff055f00ffc15bc03ff064900ffc19bc03ff067900ffc22bc03ff06a300ffc14cc03ff04b900ffc227c03ff046100ffc115c03ff065500ffc190403ff) (ReplayFast.packedGroup 1 0x299832c80a66000e029981d180a660c420299811480a66044a0299800480a660dce029981b180a66012e0299800c80a660b9e029981d380a66074a))))
def a3 : List (Nat × Nat) := [(3,0x3c01800ae04782000e202f), (4,0xf0067830015c09e04781c40dc02f), (12,0x78030015c08f03881b805e028), (51,0x4001fe0fd07c83941c20a5), (52,0x1fe0fd07803901c20cf06002b813c08f), (54,0x2000fe07e83e41c20de03f01c40a2011), (97,0x1a508003fc1580a803e01e00c002c), (110,0x155029c12e03701ac0a004f01f00c005e00e), (122,0x3c01c80de067027812208f04081c40dc05002080bc052021), (154,0x5540a7019c0a004f01780ac04e00e), (187,0x2aa053825c0f003881b80a004f01f00c005e02c014008002200e), (216,0x8003fc1c80de068033c17c0a2), (228,0xe8212f078030013e09004001c40dc04f01f00c0052020), (234,0x34a10007f838419c09103e01c40c0051), (255,0x1a5072038019c09e037018008203001780a403e00e), (260,0x16982800c001f00dc060029010007c036017), (327,0x1a508003fc1fa0f907603ac1c20c005f82c015c0ad0500278118088), (332,0x5c01fe0f006002b813c08f03881b809c02f), (347,0x3f41d80eb05d82c015a08c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x191014cc1f8405330381014cc035405330719014cc19dc05330399014cc0cec053306bd014cc042c0d11020981d3808260a66020981d2808260972020982af808260ade020982de8082608fe020982e88082608fa0209833e808260ce602098333808260cbe02098347808260cb60209831f808260c92020982b8808260d3e0209806e8082607020209806a80826019e0209833b8082608660209819c80826068e0718808dc0e9c023703a5008dc01440237055f008dc15bc02370649008dc19bc02370679008dc14cc023704b9008dc0e8c02370229008dc089c02370225008dc07fc023705bd008dc11fc023705d1008dc11f40237067d008dc19cc02370667008dc197c0237068f008dc225c02370641008dc1a0c02370697008dc16dc02370097008dc16040237011b0104c151c0413069b0104c016c041307e10104c0e04041300d50104c033c041306770104c10d4041303310104c0d340e31011b81d38046e0a66011b81d28046e0972011b82af8046e0ade011b82de8046e08fe011b82e88046e08fa011b833e8046e0ce6011b83338046e0cbe011b83478046e0cb6011b831f8046e0b6e011b83248046e0ae2011b834f8046e065a011b806e8046e0702011b806a8046e019e011b839b8046e0e32011b833b8046e086a011b82a98046e069e011b82d58046e0612011b812681e42012705b70049c0e9c012704fb0049c14cc012705c50049c0db4012702250049c089c012702290049c0e8c012703a50049c12e40127056f0049c157c012703630049c024c0237011b0104c164c041308d10104c07fc041305bd0104c11fc041305d10104c11f40413067d0104c19cc041306670104c197c0413068f0104c24540413065b0104c18fc041305d30321407fe111601ff807a82232023703a7008dc14cc023703a5008dc12e40237056f008dc157c02370363008dc238c023705ed008dc1bec02370655008dc17440237047d008dc19f402370673008dc199c0237065f008dc1a3c0237065b008dc18fc0ba500f58474803d6075600f582db803d6074e00f58299803d609f600f582af803d60b2600f5807a8046e0c6a011b816a8046e1046011b807f8046e0662011b838c8046e0ab60570807fc0cb401ff0719007fc154c01ff0345007fc21bc01ff05ab007fc0a4401ff030903c8403d60b6e00f581688239a01b707d7006dc1f7401b7011f006dc218401b70687006dc14d40ca5009381d38024e09f6009382998024e0b8a009382dc8024e074a0093825c8024e0ade009382af8024e06c6009383278024e0c62009381df8024e0cfa0093831f8024e11d6009383398024e0cce0093832f8024e0d1e0093848a8174a001300190004c1884001300070004c0884001302250004c089c001300970004c19640013055f0004c15bc001306490004c19bc001306790004c0e9c001305330004c0e94001304b90004c22bc001303630004c173c001300db0004c0024012700f50049c11e40127047b0049c1a64012704690049c117c012708e90049c1a94012706410049c16f40127047f0049c17440127047d0049c19f4012706730049c199c0127065f0049c1a3c012709150049c196c0127063f0049c024c01ff07e1007fc216401ff0057007fc10dc01ff056102144024e0cb60093831f8024e116600938049803fe01fe011b80978046e0f7e011b83e68046e1086011b81048046e0d12011b82148046e0a6a011b82b08046e0d0a011b801d810da01eb0009007ac1b9c01eb0621007ac001c01eb05cf007ac036c01eb0659007ac0e9c01eb03a5007ac006401eb0051007ac013c01eb0225007ac089c01eb0229007ac0e8c01eb0097007ac244c01eb055f007ac15bc01eb0649007ac19bc01eb0679007ac14cc01eb04b9007ac0d8c01eb00c3007ac097401eb01ff007ac169c01eb01d5007ac03d40237011b014cc1f9c053307e1014cc015c05330059014cc016c053301cb014cc0a64057f047f015fc1744057f047d015fc19f4057f0673015fc199c057f065f015fc1a3c057f065b015fc225c057f063f015fc1904057f08b3049540a66115e0299835180a66074a0299825c80a660ade029982de80a660d3a0299844580a66111a029982a380a6611d20299835080a6607520299803c80a6600f60299836381d72039703a700e5c0e940397005100e5c157c0397056f00e5c19240397066f00e5c19e4039708af00e5c1a8c0397063100e5c19440397063f00e5c17440397091b023f4046e0cb2011b80038046e0746011b83108046e0452011b81128046e0012011b83738046e06c6011b804b8046e0032011b82e78046e074e011b81d28046e1226011b81138046e009e011b80618046e04ba011b80ff8046e03aa011b827d8046e0abe011b82c68046e0b4e011b80288046e0ade011b83248046e0cde011b833c8046e0a66011b825c8046e115e011b80978046e0396011b814c8046e057e011b84568046e1156011b81208046e047a011b811f8046e060a011b808d80c6e051e031b823f80c6e0ba2031b823e80c6e0cfa031b833d80c6e0d02031b833980c6e0cce031b832f80c6e0d1e031b844b80c6e0c82031b8459821c2051f03a70147c0e94051f025d0147c22bc051f06a30147c16f4051f06a10147c0a3c1115011b832c8046e0abe011b82b78046e0c92011b83378046e0236031b833d80c6e0872031b822580c6e08fa031b80cb80c6e116a031b80e080c6e09de07d6808dc19640237055f008dc15bc02370649008dc19bc0237019b008dc046c063701c1018dc1f5c06370197018dc1a040637043d018dc22d408f9028f847480a3e0756028f82d380a3e0abe028f819280a3e0686028f815b80a3e051e031b831a80c6e06620718815fc0e9c057f04fb015fc157c057f058d015fc0894057f03a3015fc15bc057f0649015fc19bc057f0679015fc0e94057f04b9015fc22bc057f0581015fc2234057f0467015fc22c4057f05bd015fc1904057f0303015fc0c14057f047f015fc1144057f0445015fc22cc10e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20982368082608de02098320808260ba202098474808260d060209823e808260cae0209833e808260ce602098333808260cbe02098347808260cb60209831f808261236020981c08082601aa020980678082611da042e808dc04ac02370091008dc16dc023703a7008dc0e9402370051008dc089402370227008dc08a4023703a3008dc025c0237055f008dc15bc02370649008dc19bc02370679008dc14cc023704fb008dc12e402370593008dc07fc023705bd008dc11fc023705d1008dc11f402370651008dc19f4023708d1008dc19cc02370667008dc197c0237068f008dc225c02370641008dc1a0c02370697008dc046c041300f50104c082405330547014cc0d0c0533069b014cc016c0533) (ReplayFast.packedGroup 2 0x9381d38024e09f6009382998024e0b8a009382dc8024e074a009380288024e009e009381128024e044e009381148024e07460093804b8024e0abe009382b78024e0c92009383378024e0cf2009384578024e0d460093825c8024e06c6009380618024e0b6e0093812e8024e0126011b80488046e023602098230808260caa))))
def a4 : List (Nat × Nat) := [(4,0x78030015c09e04781c40dc02f), (73,0x6941fe0a804f823c102071037010405e029), (109,0x6b12aa05380dc06b02f01500a004f01f00c005e00e), (122,0x34a10007f83f41f20e4070827c0f0060), (127,0x2000ff07e83e41de0e7070837817c0b705982800f0060), (229,0x69425c0e406701b809c03e01800bc05200e), (255,0xe821a508003fc1c80e104f81f00f0060), (327,0x7030d284001fe0fd07083001600ae056828013c08c04401e00d4064)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9802880026082a0009827d800260972000984578002606c600098004801be0746006f8114801be044e006f8112801be082e006f820d801be0b4e006f8034801be0826006f8373801be116a006f847a801be0b1a006f8455801be115a006f8208801be0482006f811e801be047e006f8182801be051e006f8207801be0336006f80cb801be10e2006f80e880702001300070004c0f44001306590004c157c0013056f0004c19a4001306730004c19f40013047d0004c17440013047f0004c18840013066d0004c197c001309150004c0e9c001303a50004c244c001305f70004c0974001303e50004c0274001300510004c1054001308af0004c1a8c001303630004c002400df041b0037c024c00df04130037c1b9c00df08b50037c025c00df04170037c04f400df00cf0037c06f400df06070037c065400df006f006ac064401ab0419006ac1a7401ab08e9006ac151c01ab05f5006ac1a8401ab07fd006ac13bc01ab013103eb4033e03a600cf80e8803ba012f0413004bc1054012f0659004bc0e9c012f04fb004bc0e94012f04b9004bc22bc012f055f004bc169c012f058d004bc0d4c012f08ab004bc22b4012f08f5004bc1044012f0305004bc103c012f0197004bc21c4012f01d100de4024e000e009380048024e08360093832c8024e0c42009382af8024e0ade009383368024e0cbe0093848a8024e074e009382998024e074a0093825c8024e0d1e009384898024e0bee0093812e8024e0b920093831f8024e07ca0093804e8024e09f6009381b18024e0b96009382d48024e0b0e009380348024e076a009384498024e082e009384888024e029e0093820c8024e0ba6009380ca8024e038e01bc8004c001c001303d10004c19640013055f0004c15bc001306690004c19cc0013067d0004c11f4001305d10004c11fc001306210004c19b40013065f0004c2454001303a70004c0e94001309130004c17dc0013025d0004c0f940013009d0004c1054001303630004c0024012704130049c1b9c01270093004bc105c012f013d004bc2474012f01d3004bc074401dd0093820a8024e0cb2009382af8024e0ade009383348024e0ce60093833e8024e08fa009382098024e116a009381cf8024e0ba20093823f8024e0c420093804e8024e074e0093827d8024e074a0093825c8024e115e009382d38024e0b1a009380498025e11ea0097848e8025e03a20097804b8033e083200cf84588033e060600cf81828033e082200cf84388103a012f0621004bc0274012f0659004bc157c012f039b004bc189c012f059d004bc17d40c6d0093820a8024e0abe009382b78024e0cd2009383398024e0cfa0093823e8024e116a009381d38024e0a66009381d28024e0972009383368024e0cbe009383478024e0b920093831f8024e0c420093830a8024e06ae0093831b8024e0832009381d48024e0bea009384838024e01f2009380988024e0f7e009383e68024e1086009383298024e0a6a009383438024e1082009380198176a001300070004c0f44001306590004c157c0013056f0004c19a4001306730004c19f40013047d0004c17440013047f0004c18840013066d0004c197c001309150004c0e9c001305330004c0e94001304b90004c1a3c001309130004c17dc0013025d0004c17240013063f0004c0f940013009d0004c13ec001303630004c172c001305a90004c0ed4001308930004c0064001303870004c053c001301b10004c105c001300090049c0d5c08310019848e80066038e05d28004c001c001306590004c0e9c001305330004c13ec001305cb0004c0ed4001303a50004c244c001305f70004c0974001305870004c16a40013039f0004c157c0013056f0004c19a4001306730004c19f40013047d0004c17440013047f0004c18840013066d0004c197c001309150004c12e40013068f0004c0f940013009d0004c0144001304150004c22bc001306a30004c0e6c001301950004c1674001307030004c18dc001303a90004c17d4001309070004c189c001301cd0004c0e1c001301490004c0534001301c30004c10440013040f0004c0664001306a10004c0bc40013078f0004c140c001302db0004c159c001305ab0004c142c001303150004c0d2c0ed9000784898001e0c420007832c8001e0abe000782b78001e0c92000783378001e0cf2000781d38001e0a660007827d8001e115e000781d28001e000e00098110800260012001980d480066035e0019800a80066009e001982dc800660032009382348024e07f6009384628024e0c82009380288024e0d2e06828027c06a4009f01af0027c0054009f01b30027c157c009f056f0027c1924009f066f0027c19e4009f03a70027c0e94009f08a30027c014407dd0019832c80066122600198004800660352001980d780066002a001980d980066072e0019831080066000e0019811280066044e00198114800660746001982af800660ade00198324800660cde0019833c80066074e001982998006609f6001981d280066097200198457800660032004f80288013e1146004f836b8013e0b96004f846c8013e0fee004f844d8013e0c72004f83c08013e0e6e004f83048013e0756004f8487818d2003303f3000cc0fe40033006901f7400260c42000980038002604420009811280026044e0009804b8002612260009832c800260abe000982b7800260c9200098337800260cf2000981d3800260a660009827d80026074a0009825c80026115e000981b1800260032000980278002600a2000980048024e0b72009382e28024e012600cf823c8033e08f600cf834c8033e08d200cf82048033e079600cf822f8033e11d200cf83528033e0c8200cf812e8033e028200cf82de8033e0d0600cf823f8033e0d2e00cf82e88033e08fa00cf833e8033e0ce600cf83338033e0cbe00cf83478033e122a00cf832d8033e0c7e00cf82e98033e012200cf80958033e018600cf806a8033e019e011b82148046e0ac204368061c1f84018700dd0061c016c1209) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f804e801be082a006f81b1801be0736006f80ca801be016a006f82ce801be0c6e006f81d4801be0bea006f8483801be01ee006f807d801be0ba6006f8448801be070e006f80a4801be081e006f8208801be00de009382b88024e05ba009383c78024e0ec2009381778024e0ace009382d58024e060e0093819b821ea00df03970037c0e9c00df03a50037c014400df08af0037c1a8c00df04fb0037c151c00df02f10037c1a7400df078f0037c139400df05030037c201c00df0003031e40026000e000981e8800260cb2000982af800260ade00098334800260ce60009833e8002608fa000982e88002608fe000981d380026074a00098489800260bee0009812e800260c42000981f280026013a) (ReplayFast.packedGroup 2 0x1be0836006f81d3801be0a66006f827d801be0b96006f81da801be0b52006f81cb801be0abe006f82b7801be0cd2006f8339801be0cfa006f823e801be0ba2006f823f801be0c42006f8336801be0cbe006f848a801be074a006f825c801be0d1e006f82e4801be0c7e))))
def a5 : List (Nat × Nat) := [(3,0x1e00c0057023c0e202f), (4,0x7f83c01800ae04f023c0e206e), (12,0x1c0cb4c554078039010007d03881b80a0030014808002200e), (39,0x34a0ce05401c40de02f), (55,0xd283fc1f80e4070833c1800ae04782000f207103780b805201f), (97,0x74038b955029c12e037014009e03e01800bc05200e), (103,0xd6217104001b80c2054028013c04000e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a7825c8069e0cc201a781e78069e0c8e01a781ff8069e080201a783478069e0cce01a782f98069e0ce601a780d2819f200e706730039c19f400e7047d0039c174400e7047f0039c0e9c00e704fb0039c017400e708b70039c192c00e700e30039c15840ce9005d8073801760fce005d83f08017600e6005d802e81642034b047d00d2c033c0c9d00fb832c803ee01f601a5808d806960b0a03f680cec0d54033b02c500cec0ad4101d018d81aa806360afe018d82af80636074e018d837b806360c6a018d815a8203a027b045d009ec04f408dd016b823e805ae0c9e016b82e8805ae027a065480a2c0e1c028b03a700a2c13ec028b055f00a2c167c028b035b00a2c169c028b08f500a2c1e64028b083700a2c1c94028b043b00a2c1704028b01450224404560b1e011581468045606ca011581d3804560a660115827d804560abe011581c980456022a016b8439805ae0876016b809e810fa02bb088d00aec101c02bb047700aec067402bb018d0482402460cb60091831f8024610fa009180488234a029b03a700a6c14cc029b03a500a6c12e4029b055f00a6c15bc029b066b00a6c198c029b069100a6c0344029b065f00a6c199c029b067300a6c19f4029b047d00a6c1744029b065500a6c053c01a90149823780526029e03c880a0c16a4028303a700a0c13ec0283055f00a0c0d6c028305a100a0c186c0283009d00a0c0eac0c6d011b80df8046e01f6011b80d08101201f70659007dc22bc01f701bd007dc06fc01f704d3007dc063401f701a1007dc0664110100d782d48035e0a8e00d781968035e05ba00d783c28035e0f1e00d7817781b8201ab0643006ac0ebc01ab003f006ac01040af500d181d3803460a6600d181d280346097200d18347803460d2600d1832d803460c1606428066c161c019b05a90066c1e04019b07370066c0cb4019b032f0066c15c4019b034b02d540276074e009d8299802760b0e009d82d4802760abe009d837b802760c12009d83c0802760e6e009d831a80276069a009d81a7802760ae2009d819b816aa001306590004c22bc001306a30004c0e9c001305330004c13ec001303a50004c12e40013056f0004c157c001303630004c1884001309130004c001c001303e50004c1054001305c90004c17dc001306690004c19b4001300510004c02740013063f0004c0974001306730004c197c0013067d0004c1a3c001309150004c11f4001305d10004c11fc001305bd0004c0024019b041d0066c0884019b00a90066c02d4019b03d10066c16e4019b05c50066c104c019b03b50066c0504019b05d30066c0064019b01810066c04ac019b01c70066c03bc019b05e50066c06f4019b04170066c1044019b01950066c065c019b05b30066c164c019b08fb0066c16bc081d00b582af802d60ade00b58334802d60ce600b5833e802d608fa00b5820a802d60c4200b5806f802d61202006e8054c0694015301ab0054c1a8401530547034e401be074e006f8299801be074a006f825c801be0abe006f82b7801be0cda006f832f801be0d1e006f8310801be0ffa006f8314801be012e006f8054801be016a006f8206801be0836006f8205801be0832006f82b0823a2001306590004c157c0013056f0004c001c001306690004c19cc0013067d0004c11f4001305d10004c11fc001305bd0004c18840013066d0004c197c001309150004c0e9c001305330004c0e94001304b90004c1a3c001309130004c17dc0013025d0004c17240013063f0004c0f940013009d0004c13ec001303630004c002400df05b90037c171400df04130037c0ed400df01410037c174c00df01810037c04ac00df01c70037c01bc019b03a30066c08a4019b02270066c0894019b01ff020b401be0cb2006f8457801be0d46006f81d3801be074a006f8028801be0abe006f82b7801be0cd2006f8339801be0cfa006f823e801be0ba2006f823f801be0126006f82de801be082a006f848e801be01de006f80de801be0836006f820b801be032a006f81a9807fa001306590004c157c0013056f0004c001c001306690004c19cc0013067d0004c11f4001305d10004c11fc001305bd0004c0e9c001303a50004c244c001305f70004c0974001303e50004c0144001306210004c22bc001306a30004c14cc001304fb0004c002400df03970037c024c00df04130037c172c00df05a90037c01bc019b089b0066c0e8c019b02290066c089c019b02250066c1cdc019b0895020b4024e034e009380d68024e0d42009382a381a7200df00090037c0e5c00df00070037c0f4400df06590037c157c00df056f0037c19a400df06730037c19f400df047d0037c188400df066d0037c197c00df09150037c0e9c00df05330037c0e9400df04b90037c1a3c00df09130037c17dc00df025d0037c172400df063f0037c0f9400df009d0037c105400df04fb0037c0d8c00df05cb0037c16a400df062b0037c0ed400df08930037c01bc012704170049c053c012705d30049c0604012700f70049c071c012700930066c1064019b09110066c106c019b00970066c0344019b00d70066c1034019b040b0066c02cc019b03310066c1a1c019b034f03c1402ce02ba00b380b581ed2012f0621004bc1ff4012f07f5004bc02cc012f00cd02ed4024e072e009381e88024e0cb2009382af8024e0ade009383348024e0ce60093833e8024e08fa009382e88024e08fe009381d38024e074a0093812e8024e0c420093804e8024e00a2009384578024e0d46009380ca8024e016a009380dd8024e0fe2009383fe8024e072a009382758024e06fe009380688024e0d42009382068024e069a0093813c8024e0efe009383af8024e0f1200938291815ca00df06590037c0e9c00df04fb0037c14cc00df05cb0037c224c00df05a90037c002400df03970037c001c00df03d10037c0e9400df09130037c17dc00df025d0037c0f9400df00690037c01bc012704190049c0d5c012707810049c1cdc0127032d0049c0cbc012705710049c0d2c0b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6cc80e0c051402d501bf82b7806fe0abe01bf81d3806fe074a01bf82ee806fe0cce01bf812d8191a037703a700ddc0e94037703b100ddc096c076501af81aa806be035e01bb82c280fe2036708af00d9c1a8c036703a700d9c13ec0367055f00d9c11f40367064f00d9c1744036708b500d9c11fc036707dd00d9c1374105d01af81aa806be06b2015c80d6c0e9c035b04fb00d6c157c035b059f00d6c15fc035b053300d6c1d04035b03fd00d6c0a34101501ab8073821420353036500d4c157c0353056f00d4c19240353066f00d4c0e9c0353053300d4c13ec0353067d00d4c19ec0353068100d4c19cc035305dd00d4c0a3410e501a782af8069e0ade01a783358069e074e01a782998069e074a) (ReplayFast.packedGroup 2 0x90c1964024308af0090c15bc024303a50090c1f74024307d70090c0484038701c500e1c1354038704dd00e1c1da40387088100e1c048c0387011f00e1c16440387010d036640486115e012182b780486074a0121826b804860332012183b4804861102010b83ee8042e0fae010b80878042e0216012182c8804860242))))
def a6 : List (Nat × Nat) := [(4,0xf006002b811e071), (46,0x55409701b806e03001780b403e00e), (55,0x34a14006002b810003e01800b8052020), (57,0x31195503661a509701c40dc03001780b403e00e), (72,0x5a60d282d80dc06902800f806002f016808002200e), (73,0x1d08e060e403881bc0c804f), (75,0x5a60a0030010007d01f00c0052020), (78,0x6942000ff072033c1820b3), (84,0x1d08e060e403f81c40de064), (89,0xb002000fa06102d814004001f), (90,0xd2830015c08003f81b806002e014808003e00e), (102,0x4001fe0f9072033c17c0a2), (104,0x5d00d28278120021), (106,0xb5009e0480184042010), (107,0x4001fe0fc07c83b81ce0d006783341920ba), (125,0x2e00f807802000fa0710370140060028), (133,0x155029c12503901b80ce05e02a014009e00e), (138,0x1a507003381820a904881c40d2051), (141,0x5c01f00f005602000fa0710370140060028), (144,0x15502e014e07802000fa07103701780a805002780b005000e), (158,0x1f80e006701f00e2051), (160,0x6941fe0e4070834019e0c1), (162,0xd283fc1c20ce06082440e2051), (164,0x1f80e004801f00e2051), (166,0x6941c009e04801c40a2021), (174,0x38b83f01f00ac03e01c40da069), (181,0x69d07003380e2051), (198,0xd283fc1fa0c105b02cc1520a0), (206,0x7f83f41820bb0548294140040), (210,0xd3a17106702000dc06102a014004000e), (211,0x6942e20e006702b013c080037014005800e), (212,0x34e06941d00c10488130090028), (213,0x55409701b809603701800bc03e00e), (214,0x1a508003fc1c80c1056024406c02c), (215,0xe2e1a508083fc18207c03881b40d2028), (217,0x34e869429c0ce03701a80d205402800b403e00e), (221,0x1a504800b0050010), (223,0x3110694058028), (224,0x34e86941fe0ce06082440e2051)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe382b78038e0c9200e383378038e0cf200e384578038e0d4600e382308038e07ba00e3822b8038e0caa00e383208038e116600e383418038e0fae00e3832b8038e09de00e3834e8038e0a8e06a0803dc157c00f7056f003dc19ac00f70663003dc0e9c00f70533003dc0e9400f704b9003dc1a3c00f70695003dc197c00f700e3003dc19d40ccd007982af801e60ade00798335801e60cc6007981d3801e60a66007981d2801e6097200798347801e60d2a0079832f801e601ce007983258199a00b703dd002dc039c00b700e3002dc108c00b705610217401660752005981d280166097200598457801660ade005983f0801660fce0059803b8016600ae0059802c8016e00b6007981be801e60ac2007983ae801e60b2a0079803d81b1a00a306590028c0e9c00a303a50028c014400f3055f003cc15bc00f30649003cc19bc00f30679003cc181c00f301bd003cc065400f30191003cc119400f3088b003cc11dc00f30641003cc066400f30683003cc24140d2d007781d3801de074a00778028801de097200778457801de0fc2007783f3801de00b20077802d801de033e0077831f801de0be20077803c801de00ee057c80cfc0e9c033f03a500cfc0144033f08af00cfc1a8c033f055f00cfc15bc033f064900cfc246c033f085900cfc11fc033f067100cfc1744033f047d033e4010e0abe004382b78010e0cd6004383318010e074e004382998010e074a0043825c8010e0086019f834a8183a032f055f00cbc15bc032f066b00cbc198c032f03a700cbc14cc032f03a500cbc12e4032f068f00cbc1a54032f065f00cbc010c032f00e700cbc038c032f066700cbc1664032f0561033a405c6074e01718299805c6074a0171825c805c60abe017182b7805c60cd601718331805c60d2201718321805c60782017181d7805c60792017181e3805c601aa0171832d805c6016601718347805c60cbe01718333805c60ce60171833e805c608fa01718343805c60a6a01718329805c602e2019780a981ec2031f03a700c7c14cc031f03a500c7c12e4031f056f00c7c157c031f03c300c7c1954031f05d100c7c11f4031f067d00c7c19cc031f066700c7c197c031f068f00c7c0344031f065b00c7c18fc0ba5013982d4804e6074e01398299804e60abe01398066804e61206059c8097c1964025f055f0097c15bc025f06490097c19bc025f01110097c06f4025f047f0097c065c025f05d10097c11f40d01002381d38008e09f6002382af8008e0b3e002381c38008e0516002382c78008e0472002383c98008e0cb60023831f8008e0c7a002382b78008e0c92002383378008e0cf20023844b8008e0c82002383bc8008e08ae0023832a8008e0272002384598008e087e002381188008e0b4a002383458008e0572002380128008e0e36002382ff8008e06320023801d81a12000703870001c0d8c000700230001c000c025f05910097c18f4025f035f0097c01dc025f00390097c140c025f06ab0097c0e140f1d00998486802660b0a004e8031c19cc00c7067d0031c11f400c70063004cc192c013307df004cc0ce401330491004cc1c64013307d9004cc0d14013304cf0343401fe0cfa007f823e801fe00fe009982ed802660d160099825980266096a009983d3802660cfe009982d78026605ee00998326802660e4e009981c4802660616009983e18026602060652803fc129c00ff04a503d1401f60c1e00ce802ac157c00ab056f002ac19ac00ab03a7002ac0e9400ab0665002ac096c0cc1004b81d28012e0ade004b82698012e0ed2004b803f8012e00aa004b80638012e037e004b83398012e0cfa004b823e8012e0ba2004b804c8012e0972004b84578012e0332004b80cf8012e1102004b833f8012e09be004b826e8012e031e004b83268012e0b5e004b832a8012e0092004b83ee8012e0256004b80978012e0fca004b83f08012e00fa004b83fc8012e0906004b824a8012e0f56004b84028012e009607648063c0e9c018f03a50063c0fc4018f025b01ff4025609760095825e82002011b01050046c043c011b06c503b240186011a00618030802560fc60095800981642010701a10041c0254010706590041c0e9c010705330041c0e94010704b90041c15bc0107055f0041c12ec010704bd0041c225c010708010041c1a3c010700830063c031c03b708a100edc197c03b707e500edc10b403b7066700edc018c03b7056103254074e074a01d3825c8074e115e01d383da8074e0f6201d383ee8074e0fae01d382608074e099606da80e3c1344038f04c903f64053e0b6e014f82af8053e074e014f827d8053e0b46014f80a78071e077e01c784758071e06b608e480a7c17b4029f035b04684047e037e011f83398047e0cfa011f823e8047e0ba2011f823f8047e0b7a011f81ac8047e1116011f81ad8047e0caa011f81aa8047e111a011f82af8047e0ade011f83358047e074e011f82998047e074a011f825c8047e0086011f80598047e023e014f82c28053e0cca014f81f88053e0d1e014f83438053e038e014f829a8053e02e20652808fc0ffc023f0687008fc14d4023f0653008fc05c4023f015302e1404360abe010d82b7804360c92010d8337804360cf2010d81d3804360a66010d81d2804360972010d823f804360ba2010d823e804360cfa010d8339804360cce010d832f804360d1e010d832d80436112e010d8321804360c82010d80a7804360cae06828085c0e940217056f0085c1da4021708af0085c1f74021707d70085c042c021b08810086c048c021b011f0086c1644021b010d036640746058a01d1815881c12039b06f700e6c18d4039b02b103824071e06b601c781ac8071e0caa01c781fb8071e0be601c783da8071e0f6201c780b18071e02b605da802fc04bc00bf0391002fc017c038f01db00e3c1f4c038f06c100e3c1894038f010f02c840716074e01c5827d807160abe01c58182820da038703a700e1c13ec0387055f00e1c167c038705a700e1c0c0c0387072500e1c17040f31) (ReplayFast.packedGroup 3 0x2b100cdc0a1c0337070900cdc1bfc0337051100cdc145c0337051f00cdc1cd40337072700cdc0954033702af00cdc0bdc033705bb0371406660756019981d4806660abe019981d380666074a019981d68166a032b02cb00cac16dc032b055f00cac0e9c032b04fb00cac168c032b057f00cac14cc032b03a500cac0ea4032b03ab00cac039c032b028100cac0a0c032b081100cac1c24032b063500cac0aa4032b082100cac1694032b024f00cac1cd4032b079700cac1dfc032b050100cac15a4032b053900cac0d44032b071300cac0eb40b590191823280646111601918221806460c82019182d7806460d0601918227806460d2e019180cd8241201cf06f70073c073401cf029f03b74038e0abe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19900cdc066c0343063500d0c208c0343029300d0c0a740343029100d0c1c64034305a500d0c1cd40343055b00d0c14940343052700d0c15140343070500d0c1b840343028702bb4067e0ede019f814181c22033703ab00cdc0b2c033703a700cdc13ec0337055f00cdc0d6c033705c700cdc16dc033705a300cdc15fc0337056100cdc07440337) (ReplayFast.packedGroup 1 0x33703a700cdc15fc0337055f00cdc14cc0337074100cdc13ec033705a300cdc0b2c0337035b00cdc067c033705b700cdc0eac0337))))
def a7 : List (Nat × Nat) := [(1,0xaa812f077037819e08f042014407602f014807c022009), (17,0x2d3069423c0e0067030415a09a04881c40c005101f00ec03e00e), (33,0x1a504f0184042011), (37,0xd284001bc0a003e81c40dc06d034814009e02f01600a002200e), (40,0x5c01f80f807803901000710370140060029), (42,0x2e88694058028), (44,0x3661a509703900dc03e01800bc05200e), (45,0x3660e004f018007e02f), (47,0x5540a782e815807903701a00ce04f01f00dc05e00e), (48,0x155025806c03380fc07803001780b404e011), (49,0x6230a704982000ff07e839c1bc0be03701980be054028013c07e02f014009c04400e), (59,0x34a12e07202e80dc03e01800bc05200e), (60,0xb4e1a505b027807e02f), (61,0xb4e1a505d027807e02f), (62,0x1ac4b4c17104001b80c2054028013c02200e), (63,0x32f96982f014c0a404001c20de068828010007903a01b00d0054028013c088021), (65,0x1b30be04b81e008003e81c40dc05502800bc05a00e), (70,0x33813c08e0280110060014009), (74,0x2f808003e81b00aa03c), (76,0x34a0e406701c40de02f), (99,0xd28154058028), (113,0x1a50a703901c00ce04f01b80da06603201800a000e), (115,0x2000ff07c83041680b305802b4140040), (133,0x2aa069429c06e03201780a805002780b005000e), (134,0xe041a507002400e2051), (143,0x6942c010107f830410005001600a003e011), (151,0xb803d41e00e406402000ea0710370140060029), (156,0xd284001fe0f5072038419e0be), (167,0xd283fc19c0c104f82400e2051), (184,0x34a16007e03e013c09004001840a0010), (199,0x34a1100700278120071030014005200e), (200,0x69b08003e01c80e106f02800f007103681980c8048), (202,0x6cc34a10007f83e41d00e406082b413e08f), (203,0x2d386cc34a11004f01840a003f01800bc02200e), (204,0x1b30d283e01ea0e4), (205,0x1b30d283fc1f00e4070830415009f), (207,0x40017c0b80568294140040), (225,0x6942000ff0708334182091), (226,0x6942000e106f0324140091), (227,0x5f010007d036017c0b603c), (232,0x8003fc1820bb05802b4140040), (233,0x6942c014e04001b80d406603201840bc054028013c04000e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770110c0214044300810110c184c044300bd0110c0b34086101d782df8075e10c601d7842f8075e0d0a01d7829a81a22017b03df005ec05cc017b0621005ec037c017b0659005ec157c017b056f005ec22bc017b06a7005ec16f4017b047f005ec1744017b047d005ec19f4017b0673005ec199c017b065f005ec2274017b0649005ec19bc017b0679005ec118c017b0641005ec02f403af03a900ebc088403af01f500ebc07b403af068500ebc11cc03af053500ebc23a403af068900ebc11c403af01d70113c02dc044f07bb0113c08340fe5022183dc8088604160802805ec05cc017b0621005ec037c017b0221005ec1fcc017b0187005ec03e4017b020d005ec1ec4017b07b9005ec128c017b00bd03de4088602e60221825080886095a022183d880886030602218109808860f7a0221805e81ee202a7047500a9c196402a703a500a9c0e9c02a7025b00a9c100c02a7003300a9c109402a7025f00a9c0f7c02a7017300a9c188402a700df00a9c157c02a7056f00a9c22bc02a706a700a9c16f402a7047f00a9c174402a7047d00a9c19f402a7067300a9c199c02a7065f00a9c227402a7053300a9c12e402a7068f00a9c192402a7066f00a9c19e402a7046300a9c190402a7051100a9c0a8402a7068d00a9c032402a7022500a9c1fd402a7037700a9c026c02a7008700a9c0f1402a7022f00a9c1cbc02a7009f00a9c0b3402a7043100a9c1dcc02a7003100a9c028402a7047300a9c07ac02a7038b00a9c057c02a7016100a9c1a1402a7044d00a9c14d402a701fd00a9c1a2402a7047100a9c075c02a701530110c1eec0443021303d8407f6074e01fd8299807f60abe01fd818f807f60ae201fd8474807f6069201fd8191820ca03d706b103da4028603da00a180b1802860d6e07b8804fc097c013f0659004fc0e9c013f0533004fc13ec013f0613004fc1594013f0589004fc1e74013f055d03be400ce0c42003381ef800ce01be0033832c800ce0abe003382b7800ce115e00338353800ce0b7a0033823f800ce0ba20033823e800ce0cfa00338339800ce0cce0033832f800ce113a003381d3800ce0a66003381d2800ce097200338347800ce08c600338110800ce0066009f82888027e06d6009f83458027e0156009f80138027e013e00a1831180286010a07f2804fc05cc013f0187004fc03e4013f020d004fc1ec4013f07bd004fc1efc013f07b9004fc0554013f04970404400ce07be003380b9800ce0c420033806f800ce0cb2003382af800ce0ade00338457800ce0d4e003382de800ce08fe003382e8800ce08fa0033833e800ce0ce600338333800ce0cbe0033844e800ce074e00338299800ce074a0033825c800ce0d1e00338029800ce0c9200338337800ce0cf200338231800ce0c8200338346800ce019200338112800ce0c46003383f9800ce010e00338044800ce015a00338238800ce0066009f82398027e11d2009f81d48027e013e00a18050807ae0f7601eb8109807ae040e01eb83da807ae096207bc8019c05cc006703a50019c12e4006708af0019c058c006707b50019c07f4006702130019c1ac4006707ed0019c1eec0067003300f5c07ac044f01e10113c077c0db5022580c380896041a022583da808960f62022583dd8089602be02258261808960d0a0225829a81a22044303df0110c05cc044306210110c037c044306590110c157c0443056f0110c22bc044306a70110c16f40443047f0110c17440443047d0110c19f4044306730110c199c0443065f0110c2274044303a70110c14cc044303a50110c12e40443068f0110c014c044304630110c0304044305750110c0884044b068b0112c176c044b05110112c00c4044b02250113c188c044f07f30113c021c044f00ad0113c11c4044f08e90113c11cc044f01ed0113c058c044f06b703dc408960062022580b980896074a0225825c80896115e022580c38089601f202258106808960f6a022583de808960f76022583dc8089602be022580168089603be022580f981b6a044301730110c1884044300df0110c0e94044304b90110c22bc044300ab0110c009c044307f30110c061c044300f90110c0834044307b10110c1ef4044307bb0110c1ee4044301550110c00ec044301df0110c07cc0db502098310808260cb60209831f808260136020982cb8082610fa0209807b8188a01db08af0076c15bc01db075d0076c03b40f9d01db82998076e09f601db812b8076e0a1601db812a8076e0ace01db82d58076e09fa01db818681caa015f062f0057c1d240ed5005782b68015e015e04208006c0f0c001b04230006c10fc001b00570006c0034100d01cd83b1807360f1601cd816c818b2033702cb00cdc16dc0337065900cdc157c033703a700cdc13ec033705a300cdc14cc0337074100cdc15fc033703a500cdc0e3c0337035b00cdc067c0337019b00e6c0a7c039b02a900e6c0e6c039b00f500e6c1694039b02b900e6c1c14039b028100e6c0654039b063700e6c18e4039b034100e6c0cf4039b081f00e6c1c9c039b073700e6c1c64039b052700e6c156c039b05f902fd40656074e019582bf806560abe0195827d806560b460195816580656033e0195814f806560b6e01958299806560756019580ca807360c6a01cd819f80736104201cd838c807360a9e01cd82ad815c20337065900cdc0e9c0337057f00cdc157c0337053300cdc1d04033704fb00cdc168c033702cb00cdc0d6c0337019f00cdc171c033705b700cdc1714033705b900cdc066c039b063700e6c18e4039b059d00e6c0aec039b070500e6c0a1c039b028100e6c0a14039b01a100e6c06f4039b05a500e6c1bfc039b031d00e6c1c6c039b082300e6c1c9c039b072100e6c142c039b025100e6c0bb4039b055b00e6c1ba4039b062f00e6c18340ee901bd8288806f60a2e01bd828f806f60e6a01bd8393806f60a1601bd818b8158a034302cb00d0c16dc0343055f00d0c0e9c034303a500d0c0d1c0343079500d0c1c340343029300d0c0eb40c65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xdf0012c1964004b055f0012c15bc004b08af0012c1a9c004b05bd0012c11fc004b05d10012c11f4004b067d0012c19cc004b06670012c197c004b089d0012c0e9c004b05330012c0e94004b04b90012c1a3c004b065b0012c18fc004b025b0012c100c004b06490012c19bc004b06790012c118c004b06410012c13ec004b00330012c1094004b025f0012c054c004b068b0012c075c004b04590012c1624004b02210012c009400eb0431003ac0b3400eb0613003ac1d4c00eb0289003ac09c400eb027b003ac09f400eb03c5003ac159c00eb0571003ac165c00eb02e7003ac1cec00eb0857003ac0e6400eb020503dd4009607be002580b9800960c420025806f800960cb2002582af800960ade00258457800960d4e002582de8009608fe002582e88009608fa0025833e800960ce600258333800960cbe0025844e80096074e0025829980096074a0025825c800960d1e0025832d800960c7e0025806080096017a002583fa8009600ea0025807c80096041a002582c8800960f7200258012802fe017e07bc8110c1964044303a70110c14cc0443055f0110c15bc044306490110c19bc044306790110c118c044306410110c22bc044306a70110c16f40443047f0110c0e94044304b90110c17440443047d0110c19f4044306730110c199c0443065f0110c1a3c0443065b0110c18fc044303df0110c18840443089d0110c037c044301d70110c1164044305890110c00cc044304250110c13ec0443) (ReplayFast.packedGroup 0 0x4b03df0012c11d4004b01730012c1884004b))))
def a8 : List (Nat × Nat) := [(6,0x4a01c00c805b02400d006001c00c005e029), (18,0xfe07803901800af054827811c08003801b80c2050), (43,0x5e016c08003c81a00aa029), (79,0x3f81e00e405f02e016e0b005782a411c088), (80,0x13808003f81f40dc06102f00f807803b010007403400c), (87,0x1e00ec072038019c0cd065032012008c), (118,0xd281f808003f01d00d806601e), (202,0x3661a508003fc1f20e406082b413e08f), (205,0x7f83c01c80e106082a013e08f), (208,0x6941fe0fd07a83041780bb05c82a813e075), (222,0x4001fa0e106f02f81740b9050027c13208f), (230,0x1d00e406c032418c088), (235,0x3771b14aa808003f81b80c205002780f804001f), (237,0xc905d82e014a0a004f826c13208f), (245,0x27010006102f01700a003c010007403400c), (254,0x34a0fd07c83a41c80dc06d83341780a9), (260,0xb4c0c0040014007c037016808003e011), (274,0x3771b1428208003f81b80c205e02800f804001d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84f005fc211c017f0303005fc0c14017f0459005fc1134017f0441005fc16fc017f0871005fc04b400510075823a801d60cb2007582af801d60ade00758324801d60cde0075833c801d608c600758320801d6115e00758353801d60b7a0075823f801d607be00758051801d60c420075806f801d60ba20075823e801d60cfa00758339801d60cce0075832f801d6113a007581d3801d60a66007581d2801d6097200758347801d60cb60075831f801d60d060075812d801d6080600758029801d60d2e00758288801d60d1a00758064801d600ea00bf83fa802fe01f200bf8106802fe014a00bf83dd802fe017a00bf8218802fe073200bf8212802fe04be00bf8150802fe059a00bf8398802fe06ce00bf828a802fe0f7e00bf8050802fe0b2e00bf814480f12014701790051c05f4014706850051c14d40d1100758310801d60cb2007581d2801d6074e0075812d801d6080600758299801d60972007582af801d60ade00758457801d60d4e007582de801d608fe007582e8801d608fa0075833e801d60ce600758333801d60cbe00758347801d60a2200758346801d6019200758012801d608d60075823a801d607be0075806f801d6113a0075832d801d60c7e00758324801d60cde0075833c801d608c600758320801d60d0600758029801d60d2e0075827d801d606ee0075804d801d6078a00758117801d60b1a00758427801d6060200758181801d6060a0075822c801d6089a00758220801d60b7e007580bf801d610e200758098801d60422007583f9801d600660075805e801d606f600758218801d6014204248012c11d4004b06210012c0f7c004b00df0012c1964004b055f0012c15bc004b08af0012c1a9c004b05bd0012c11fc004b05d10012c11f4004b067d0012c19cc004b06670012c197c004b089d0012c0e9c004b05330012c0e94004b04b90012c1a3c004b06490012c19bc004b06790012c118c004b06410012c1a0c004b025b0012c100c004b00530012c1a5c004b04fb0012c05cc004b0025003ac0e1c00eb00750051c16940147068b0051c028c017f00a5005fc10c4017f0113005fc0f14017f00bf0094c1094025300bd0094c08340c45011383108044e0cb60113831f8044e0b2e011380148044e007a0113807c8044e0fea0113846081ff2005308410014c1efc005306850014c00a4022705350344402fe059a00bf812f802fe074e00bf8299802fe09f600bf82af802fe06ca00bf840c802fe10ba00bf82b2802fe0a5200bf813d802fe0e8600bf81158159a014b06210052c0304014b00330052c08340fe900a381c38028e0cb200a381d28028e074e00a3812d8028e080600a382998028e09f600a382af8028e06ee00a3804d8028e078a00a3842e8028e0a5a00a382948028e0e8600a381198028e045600a382208028e0c5e00a382b38028e028600a3809b8028e089a00a3822c8028e05e60744803ac0f7c00eb0475003ac05cc00eb0621003ac037c00eb0659003ac157c00eb056f003ac22bc00eb06a7003ac16f400eb047f003ac174400eb047d003ac19f400eb0673003ac199c00eb065f003ac227400eb03a7003ac14cc00eb03a5003ac12e400eb068f003ac196c00eb063f003ac192400eb066f003ac19e400eb0463003ac190400eb0683003ac096c00eb0403003ac014c00eb0697003ac144400eb068d003ac032400eb00750051c1fd4014700f90051c0834014707bb0051c00cc014700bd0051c0e64014704310051c10940147025f0051c0a84014702cd0051c1cc4014703670051c1454014707bf0051c0284014705970051c0a24078900758310801d60cb2007581d2801d6074e0075812d801d6080600758299801d60972007582af801d60ade00758457801d60d4e007582de801d608fe007582e8801d608fa0075833e801d60ce600758333801d60cbe00758347801d60a2200758346801d6019200758012801d6070e007581ef801d608ea007580b9801d601be0075844e801d60cb60075831f801d60c9200758337801d60cf200758231801d60c8200758341801d600a60075834b801d609f6007581bb801d6013600758043801d60102007581e2801d6045e0075842e801d60a3a0075828d801d60a260075803a8028e014200a382128028e017a00a381098028e040e00a381068028e0fe600a3805f8028e005600a380168028e014a00a380518044e0c7a011383448044e04c2011383ac8044e0e5e011381c18044e05d2011381c98044e0d7e069a805fc0e1c017f0743005fc1964017f03a7005fc14cc017f03a5005fc12e4017f055f005fc15bc017f08af005fc1a9c017f05bd005fc11fc017f05d1005fc11f4017f067d005fc19cc017f0667005fc197c017f068f005fc196c017f063f005fc13ec017f07bf005fc1ef4017f05bf005fc00bc017f04b1005fc1164017f063b005fc1ecc017f0589005fc1424017f0237005fc044c017f0751005fc18b4017f0441005fc09ac0e8d00bd82de802f608fe00bd83dd802f60f7200bd80f0802f603be00bd8344802f6120a00bd829a802f603e206848050c0b34013d00758310801d60cb2007581d2801d6074e0075812d801d6080600758299801d60972007582af801d60ade00758457801d60d4e007582de801d608fe007582e8801d608fa0075833e801d60ce600758333801d60cbe00758347801d60d1a00758064801d607be007580b9801d601be0075844e801d60cb60075831f801d60c9200758337801d60cf200758231801d60c8200758341801d600a60075834b801d609f600758218801d60ee600758018801d6014200758239801d6006600758103801d604160075835b801d60f9a007583de801d60fa2007581c5801d60252007580af801d60b7e00758246801d603e600758226801d60d0a0075822c801d60c7a0075834f801d60a8e00758130801d60cb200758397801d603fa0075840681d2a006705bd0019c11fc006707bb0019c1ee4006701f30019c07d4006709050019c1a14006701dd0019c14d40d11) (ReplayFast.packedGroup 3 0x258324800960cde0025833c8009608c6002583208009608ea0025827d8009607be0025844e8009601be00258012801d608d600758051801d600ea012982d2804a60d160129805f804a60226012981e2804a61032012982c6804a6109e01298423804a6060601298182804a608b201298226804a60882012982df804a610e201298096800a2017f0659005fc0e9c017f0533005fc0e94017f04b9005fc157c017f056f005fc22bc017f06a7005fc16f4017f047f005fc1744017f047d005fc19f4017f0673005fc199c017f065f005fc1a3c017f065b005fc18fc017f025b005fc100c017f0649005fc19bc017f0679005fc118c017f0641005fc13ec017f0377005fc026c017f03c5005fc1634017f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x225003ac1ed400eb07f3003ac084c00eb037b003ac00cc00eb00bd003ac10c400eb00a10212400960c420025832c80096074e0025829980096074a0025825c800960abe002582b780096115e00258353800960b7a0025823f800960ba20025823e800960cfa00258339800960cce0025832f800960d1e0025832d800960c7e0025812d800960806) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc9003ac157c00eb056f003ac192400eb066f003ac19e400eb0463003ac190400eb0683003ac014c00eb0697003ac22bc00eb06a7003ac16f400eb047f003ac11d400eb) (ReplayFast.packedGroup 0 0x3ac188400eb0047003ac196400eb03a5003ac0e9c00eb025b003ac100c00eb))))))
def a9 : List (Nat × Nat) := [(18,0x3f81e00e406002bc15209e04702000e006e), (20,0xddc6c52aa04780bc03e010007c03200e), (25,0xe8071736285f810007f037017807c03b), (58,0x1fc0f007203001600af054823811008003801b80c205e02e014007c01d), (80,0x3f81e00e405d82e016e0b005782a411c088), (81,0x6ee36281fc0be01f), (82,0x74038b9b1418008003f81b80bc03e01d80c005a020), (94,0xe8071736285f810007f037017807c037), (95,0x3c01c80e1054827411c070037017808203e018808003e019), (137,0xddc6c52d3030010005e01f00c005a025010007c032011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad8094802b6041e00ad8106802b6041600ad80568046608d60119842980466108e011984148046606060119818280466084a0119822c80466059e0119822680466088201198055804660862011983f980466093e011982538046602060119829a804660d0a011980fa804660232013183e8804c6099a07ae8081c1a24020701e10081c040c0d750129832c804a60abe012982b7804a60c9201298337804a60cf201298231804a60c8201298457804a60d4e012981d3804a6006601298218804a6049e01298080804a6017a04248080c14cc020304fb0080c0b4c0203025f0080c15940203027b0080c15ac0203024902b3402b60c4200ad8026802b6042600ad8106802b60f6200ad825681fca00eb0025003ac188400eb0659003ac0e9c00eb0533003ac0e9400eb04b9003ac157c00eb056f003ac22bc00eb06a7003ac16f400eb047f003ac174400eb047d003ac19f400eb0673003ac199c00eb065f003ac1a3c00eb0649003ac19bc00eb0679003ac118c00eb0641003ac1a0c00eb025b003ac100c00eb0053003ac1a5c00eb0475003ac13ec00eb0511003ac1a3400eb00750056c04a4015b046b0056c16cc015b05930056c214c015b083b0056c1094015b02cf0056c10c4015b00ad0080c04c4020308cd0080c1964020303a70080c14cc020303a50080c12e40203055f0080c15bc020308af0080c1a9c020305bd0080c11fc020305d10080c11f40203067d0080c19cc020306670080c197c0203068f0080c14440203068d0080c096c020304030080c04c4020303c50080c005c020304fb0080c16cc020305930080c20ec020302cf0080c10c4020306210080c0324020306490080c19bc020306790080c118c020306410080c1fd402030101009bc0e1c026f0037009bc1a14026f0535009bc1a24026f017b009bc1164026f0589041c400de006e0137826481ad202030101009bc03f4026f00f7009bc045c026f0659009bc0e9c026f0533009bc0e94026f04b9009bc157c026f056f009bc22bc026f06a7009bc16f4026f047f009bc1744026f047d009bc19f4026f0673009bc199c026f065f009bc1a3c026f0511009bc1a34026f025b009bc100c026f0131009bc0f14026f0017009bc13ec026f0853009bc1094026f05b3009bc164c026f083b009bc0b3c026f0431009bc15d4026f065b009bc18fc026f0649009bc19bc026f0679009bc118c026f0641009bc1a0c026f0053009bc1a5c026f087d009bc1ea4026f05fd009bc0d74026f0485009bc1164026f063d009bc1644026f0589009bc20e4026f02fb009bc0bf4026f0243009bc0984026f0499009bc00d4026f044d009bc1104026f0759009bc1f44026f07e3009bc1ad4026f0383009bc0b94026f02e7009bc07b4026f0127009bc1a24026f069b009bc11cc026f04bf009bc23a4026f07c3009bc064c08e10131832c804c6074e0131827d804c60abe013182c9804c60b6601318288804c6115e01318353804c60b7a0131823f804c6074a0131812d804c60ade01318324804c60cde0131833c804c608c601318320804c6103201318117804c6109e013183ad804c6060201318181804c606c20131839f804c608b201318283804c602f6013183c3804c6048e06888056c15d4015b06210056c0324015b06590056c0e9c015b05330056c0e94015b04b90056c157c015b056f0056c22bc015b06a70056c16f4015b047f0056c1744015b047d0056c19f4015b06730056c199c015b065f0056c1a3c015b06490056c19bc015b06790056c118c015b06410056c1a0c015b00530056c1a5c015b04fb0056c02f4015b00a50056c0834015b02150056c2334015b04b50056c1fbc015b08190056c213c015b00ad0098c0c0c026304710098c1134026308e90098c11cc026301a30098c07b40fd901298310804a60cb2012981d2804a6074e0129812d804a6080601298299804a60972012982af804a60ade01298457804a60d4e012982de804a608fe012982e8804a608fa0129833e804a60ce601298333804a60cbe01298347804a60a2201298346804a6019201298324804a60cde0129833c804a608c601298320804a6008e012983fa804a6041a01298094804c602de013180b4804c60d120131829a81a12025306590094c157c0253056f0094c19240253066f0094c19e4025304630094c1904025308af0094c1a9c025300bd0094c1eec025304250094c0e64025302d30094c097c025302a10094c09140e6100758310801d60cb2007581d2801d6074e0075812d801d6080600758299801d60972007582af801d60ade00758457801d60d4e007582de801d608fe007582e8801d608fa0075833e801d60ce600758333801d60cbe00758347801d60a2200758346801d6019200758012801d60cb60075831f801d60c9200758337801d60cf200758231801d60c8200758341801d600a60075834b801d608ea0075827d801d606ee0075804d801d6010e00758044801d6078a0075830f801d60c3a00758117801d60eb60075811d801d60e7e00758226801d606be00758283801d60b220075803a804a608d6012982d9804a610520129840d804a6060201298182804a60f0e01298167804a6084a0129822c804a60882012981b3804a6048e01298218804a60aea01298083804a60d12012980bd804a603c20129805e804a6042a0129835d804a602ae01298238804a611d201298239804a603da012980b281fb200eb0659003ac157c00eb03a7003ac13ec00eb0025003ac0e9400eb025b003ac100c00eb0621003ac026c00eb03c5003ac187400eb0377003ac08bc00eb075b003ac14cc00eb061f003ac08ec00eb0511003ac021c00eb073f003ac141c00eb044d003ac0e1c00eb04b9003ac15bc00eb08af003ac1a9c00eb05bd003ac11fc00eb05d1003ac11f400eb067d003ac19cc00eb0667003ac197c00eb068f003ac1a3400eb0649003ac19bc00eb0679003ac118c00eb0641003ac11d400eb0161003ac01d40253038d0094c05bc025307870094c091c0d11) (ReplayFast.packedGroup 3 0x6230212402060c420081832c802060abe008182b7802060c9200818337802060cf200818231802060c820081834180206074e008181d28020604b6008182018020600a60081834b80206115e00818353802060b7a0081823f802060a660081827d8020606ee0081804d80206010e0081804280206010200898044802b6078a00ad830e802b6109e00ad8056804c6023201318235804c6108e0131822c804c602f6013180ba804c60d120131829a81a120233016f008cc05a402330689008cc14d40d0900ad81c3802b60cb200ad82af802b6074e00ad827d802b60c3a00ad8310802b6115e00ad8353802b60b7a00ad823f802b60ade00ad8324802b60cde00ad833c802b608c600ad8320802b60a66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6490043c19bc010f06790043c118c010f06410043c0e94010f03a70043c096c010f04030043c1a0c010f00530043c1a5c010f00a50043c10c4010f024f0043c14cc010f04b90043c16f4010f047f0043c1744010f047d0043c19f4010f06730043c199c010f065f0043c1a3c010f04fb0043c1874010f08190043c04a4010f01010043c0834010f) (ReplayFast.packedGroup 0 0x43c1964010f08af0043c1a9c010f055f0043c15bc010f))))
def a10 : List (Nat × Nat) := [(27,0x14104e017c0b603c01d808003a00c), (58,0x7f03c01c80c005782a413208e04001c00dc03e), (64,0x3c01c80c005782a413e09d04702000fe07003700f8062019), (67,0xf0072030015e0a904f827412208e04001fc0e006e02f00f8060020), (128,0x1760b705802bc1520a5050027c13408e), (129,0x1bb8d8a17f06b01fc0bc058027812406e016), (140,0x6ee36281fc0c205f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b90098c15bc026308af0098c1a9c026305bd0098c11fc026305d10098c11f40263067d0098c19cc026306670098c197c0263068f0098c196c0263063f0098c1ec402630131009fc0604027f0001009fc002c027f0855009fc18f4027f0441009fc1164027f0249009fc0b7c0eb1013781b6804de0cb2013781d3804de0a660137827d804de070e0137809f804de08b2013782c48216a026303c50098c1964026303a70098c14cc026303a50098c12e40263055f0098c15bc026308af0098c1a9c026305bd0098c11fc026305d10098c11f40263067d0098c19cc026306670098c197c0263068f0098c196c0263063f0098c13ec026307b10098c0604026308550098c21f4026307a90098c1164026304930098c16240263063b0098c09ec0ea5012981e2804a60cb2012981d3804a60a66012981d2804a60972012982af804a60ade01298457804a60d4e012982de804a608fe012982e8804a608fa0129833e804a60ce601298333804a60cbe01298347804a60cb60129831f804a60c9201298337804a60cf201298231804a60c820129827d804a61076012982b5804a60b620129829e804a608b201298344804a610aa0129809f804a602aa012980c081ec2020303a70080c13ec0203055f0080c187402030819008040206049e0081832c80206074a008181d38020604b6008182018020606ee0081804d8020602020081812c80f12008f04750023c1964008f055f0023c15bc008f06490023c19bc008f06790023c118c008f06410023c22bc008f06a70023c16f4008f047f0023c0094008f03a70023c14cc008f04fb0023c01d4008f03810023c1884008f00d30023c10c4008f06190023c11ac008f01190023c0364008f04250023c097c008f03a50023c12e4008f05d10023c11f4008f067d0023c19cc008f06670023c197c008f068f0023c096c008f04030023c1444008f02a10023c0914008f068d0023c1cc4008f00470040c0204025300870094c0f14025300170094c048c025305190094c04a40263053b0098c14fc026307330098c1d640263025302b3404a60cb2012982af804a6074e01298299804a609f60129830c804a608d6012981d2804a60972012982b7804a6115e01298353804a60b7a0129823f804a60ba20129823e804a60cfa01298339804a60cce0129832f804a60d1e0129832d804a60c7e01298324804a60cde0129833c804a608c601298320804a60b5601298344804a604aa01298399804a60b620129822c804a60bfa0129809f804a60f56012980c0804a60256012983d8804a6098207dc8091c0e9c024705330091c13ec0247083b0091c15ac0247053b0091c150c0b55008781228021e074e0087827d8021e0abe0087830e8021e0f4206048040c0a84010306590040c0e94010303a70040c096c010304030040c0ddc0103009b0040c027c0103022f01e2401d6004a00758310801d60cb2007581d3801d60a66007581d2801d60972007582af801d60ade00758457801d60d4e007582de801d608fe007582e8801d608fa0075833e801d60ce600758333801d60cbe00758347801d604b600758201801d60c9200758337801d60cf200758231801d60c820075823a801d609f60075803a802060b4a00818345802060102008780438048e071a0123808c8048e08d6012382c98048e10a60123841d8048e084a012381678048e0156012382188048e0182012383f78048e01ee012380658048e08b2012382c48048e104e0123841c8048e078a012384668048e070e0123817d8048e05fa012382268048e08820123800d8048e001607a88065c05ec019701750065c1a240197053503424021e0102008783108021e0cb2008782af8021e0ade008783248021e0cde0087833c8021e08c6008783208021e0d06008781d38021e074a0087812d8021e0806008780298021e0d2e008784578021e0d4e008782998021e09f6008780438032e08d600cb82d98032e0b2600cb84298032e107600cb82128032e059e00cb80558032e017a00cb82188032e041a00cb806081fba010f00810043c1884010f06590043c0e9c010f05330043c0e94010f04b90043c157c010f056f0043c22bc010f06a70043c16f4010f047f0043c1744010f047d0043c19f4010f06730043c199c010f065f0043c1a3c010f06490043c19bc010f06790043c118c010f06410043c1a0c010f025b0043c100c010f00530043c1a5c010f004d0043c0294010f04310043c0b3c010f024f0043c021c019703c50065c02240197052b0065c032c024704250091c02f40247020d03114032e0cb200cb84578032e0d4e00cb82af8032e0ade00cb83248032e0cde00cb833c8032e08c600cb83208032e074a00cb81d38032e04b600cb82018032e0d0600cb80298032e0d2e00cb83108032e009a00cb80528032e086200cb81678032e04be00cb82b08032e015a00cb81368032e024600cb81068032e0fea00cb83fe8032e01960129805b804a608e601298474811c2024702cf0091c14cc024704fb0091c1eec024707b90091c0e640247039d0091c1cc40247077f0091c09240247027b02b3402b6078a00ad832c802b6074e00ad8299802b6074a00ad825c802b60abe00ad82b7802b6115e00ad8353802b60b7a00ad823f802b60ba200ad823e802b60cfa00ad8339802b60cce00ad832f802b60d1e00ad832d802b60c7e00ad8324802b60cde00ad833c802b608c600ad8320802b60d0600ad8029802b60d2e00ad827d802b60c2600ad82b2802b60b1200ad82ae802b604f600ad822c802b60d3e00ad831d802b60bfa00ad842a802b6027e00ad8091802b6025607d68044c1964011303a70044c14cc011303a50044c12e40113055f0044c15bc011308af0044c1a9c011305bd0044c11fc011305d10044c11f40113067d0044c19cc011306670044c197c0113068f0044c196c0113063f0044c19240113066f0044c19e4011304630044c1904011307570044c15ac011305b10044c14f4011304590044c1a24011305fd0044c04fc10bd) (ReplayFast.packedGroup 3 0x2581d2800960972002582af800960ade00258457800960d4e002582de8009608fe002582e88009608fa0025833e800960ce600258333800960cbe002583478009604b600258201800960c9200258337800960cf200258231800960c820025823a8009609f60025831080096004a0047803a8011e0702004780698011e01b2004782188011e084a0047830c8011e04be004782358011e023200478023802060b4a0081834580206049e0081802680206010200ad8080802b6015a01318136804c604de01318098804fe02b6013f80aa804fe08e2013f8344804fe049a013f819a81cc2026306590098c157c026303a70098c14cc026304fb0098c18640263046b0098c0f14026301370098c0e940263))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75833e801d60ce600758333801d60cbe00758347801d60cb60075831f801d60c9200758337801d60cf200758231801d60c8200758341801d604b600758201801d600a60075834b801d60b12007583ce801d608b20075834d801d60b7e0075808781f72008f06590023c0e9c008f05330023c17a4008f02c7004f400960cb2002581d3800960a66) (ReplayFast.packedGroup 1 0x1d60cb2007581d3801d60a66007581d2801d60972007582af801d60ade00758457801d60d4e007582de801d608fe007582e8801d608fa))))
def a11 : List (Nat × Nat) := [(18,0x1fc0f0072030015e0a904702000e006e), (35,0x1fc0f007203041700b705782a411c088), (58,0x5381e00ef07202e01600af05482200e006e02f014003e007), (67,0xd282f816e0a904f826412208e), (68,0x1e00be050027c13408e04001fc0e006e03080f8040011), (101,0x6ee36281fc0be04f), (128,0x34a0e405d82dc15e0a904f826812208e), (145,0x6941ee0be050027c12c08e), (148,0x3c017c0a004f826812008e04001c00c205e01800b4040019), (155,0x1e00e405f02bc13e08e03801840a2011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d0094c149402530129009fc15ac027f001d009fc14f4027f07c9009fc1a24027f0181009fc05540f6100e1832c80386074e00e1829980386074a00e1825c803860abe00e182b780386115e00e18353803860b7a00e1823f803860ba200e1823e803860cfa00e18339803860cce00e1832f803860d1e00e183458038609f600e182d2803860b4600e1841d803860b6600e18235803860c1e00e182bf803860c9200e18337803860cf200e18231803860c8200e182128038601c2013f8218804fe049e013f8159804fe0ad6013f8415804fe0ee2013f81b3804fe0a7a013f827f804fe0a0a013f81bd804fe04ea013f8153804fe0d12013f8377804fe02aa013f80e6804fe0f62013f8220804fe001606ac8044c1964011303a70044c14cc011303a50044c12e40113055f0044c15bc011308af0044c1a9c011305bd0044c11fc011305d10044c11f40113067d0044c19cc011306670044c197c0113068f0044c196c0113063f0044c17f4011304fb0044c20ec011305b30044c11ac0113060f0044c19240113066f0044c19e4011304630044c190401130089009fc150c027f08630342403960cb200e581d3803960a6600e5827d803960abe00e582d180396059200e5841d803960b6600e582f3803960bd200e582bf80396074a00e5812d80396109e00e58072804fe0b4a013f8098804fe0ede013f83b8804fe0582013f8298804fe0a5e013f8087804fe0f36013f83ad804fe04be013f8309804fe0ace013f8119804fe0aca013f8287804fe0c5e013f83a6804fe0aba013f837e81832026306590098c0e9c026304fb0098c157c026305a50098c168c0263084f0098c14cc0263083b0098c16cc026302750098c0a9c026302730098c1d6c0263023b0098c08d4026305230098c1d34026305670098c15ac0263024b0098c1414026306ef00e64043e0a4a010f82978043e0f36082a8072c196401cb03a70072c157c01cb04fb0072c168c01cb05330072c17a401cb084f0072c0b2401cb083b0072c16cc01cb05e70072c15fc01cb03a50072c096c01cb05110072c0a9401cb022f0072c1dbc01cb07710072c1d6c01cb02c10072c0d8401cb023b0072c1dec01cb07010072c1d3401cb073f0072c17bc01cb03210072c0c4c01cb08170072c13e401cb079d0072c073401cb02470375400fe0cb2003f81d3800fe0a66003f8012800fe0bd2003f823a800fe09f6003f81ef800fe007e00e581c08039601d200e580728043e084a010f82188043e0536010f812f8043e0c26010f80238043e0aca010f82ae8043e04f6010f82b88043e0ace010f82a88043e09fe0730801fc11d4007f0659001fc157c007f056f001fc1924007f066f001fc19e4007f0463001fc1904007f08af001fc1a9c007f05bd001fc11fc007f03df001fc028c007f03a7001fc14cc007f0025001fc17a4007f03a5001fc12e4007f05d1001fc11f4007f067d001fc19cc007f0667001fc197c007f068f001fc196c007f063f001fc1a0c007f025b001fc100c007f0053001fc1a5c007f04fb001fc00fc021f05a50087c1a2c021f010f0098c0f14026300d10098c165c026300290098c081c026300bd0098c00cc026307bb0098c1094026304310098c0e640263029b0098c097c026302c70098c011c026307310098c1594026304ff0098c09ec0acd010f832c8043e0abe010f82b78043e0c92010f83378043e0cf2010f82318043e0c82010f84578043e0d4e010f82de8043e08fe010f80518043e074e010f82998043e0bd2010f82bf8043e0d06010f81d28043e04b6010f82018043e00a6010f834b8043e09f6010f82cf8043e109e010f80568043e017a010f80198043e084a010f82188043e0536010f81638043e056607708056c0e1c015b06590056c157c015b056f0056c1924015b066f0056c19e4015b04630056c1904015b08af0056c1a9c015b05bd0056c11fc015b00a30056c0e9c015b05330056c0e94015b04b90056c1744015b047d0056c19f4015b06730056c199c015b065f0056c1a3c015b065b0056c18fc015b02130056c0844015b00810056c11ac015b05f30056c1ec4015b01d70056c0564015b04590056c0bfc08810081832c80206074e0081829980206074a0081825c802060abe008182b780206115e00818353802060b7a0081823f802060ba20081823e802060cfa00818339802060cce0081832f802060d1e0081832d802060c7e008182318020606020081818180206060a0081822c80206089a00818220802060b7e0870801fc0f7c007f0659001fc0e9c007f0533001fc0094007f05e9001fc0e94007f04b9001fc157c007f056f001fc22bc007f06a7001fc16f4007f047f001fc1744007f047d001fc19f4007f0673001fc199c007f065f001fc1a3c007f065b001fc18fc007f0649001fc19bc007f0679001fc118c007f0641001fc1a0c007f025b001fc100c007f0053001fc1a5c007f0475001fc13ec007f0511001fc0a94007f068d001fc00fc010303c50040c0344010300750040c10940103025f0040c0b1c010306130040c011c010305650040c14540103055d0040c1cc40103055102b8401d60b2e007582de801d608fe00758051801d6017a00758103801d61062007583df801d6005e0075801581642007f0659001fc0e9c007f0533001fc0e94007f04b9001fc157c007f056f001fc22bc007f06a7001fc16f4007f047f001fc1744007f047d001fc19f4007f0673001fc199c007f065f001fc1a3c007f0511001fc1a34007f0025001fc0a94007f0475001fc1924007f066f001fc19e4007f0463001fc1904007f00a3001fc17a4007f065b001fc18fc007f0683001fc096c007f0403001fc014c007f0697001fc13ec007f059f001fc08bc007f084f001fc1d6c007f0387001fc0d84007f023b001fc1cfc007f035f001fc1644007f0047001fc1094007f00bd001fc00ac007f0207001fc0844007f0075001fc17bc007f0431001fc00c4007f07bd001fc17fc007f003f0040c16fc0103046b0040c0c0408b1) (ReplayFast.packedGroup 3 0x1298160804a608e6012980b1804a60f6a012980f5804a60302012980c5804a606d2012983e4804a60fba012982b5804a6091601298121818f201c302c90070c196401c303a70070c14cc01c304fb0070c157c01c305a30070c20ec01c305b30070c11ac01c300e50070c0f1401c301370070c0e9401c304b90070c15bc01c308af0070c1a9c01c305bd0070c11fc01c305d10070c11f401c3067d0070c19cc01c306670070c197c01c3068f0070c196c01c3063f0070c179c01c304590070c17f401c3060f0070c11d401c306490070c19bc01c306790070c118c01c306410070c032c01c305e90070c15fc01c3025b0070c100c01c305a50070c1a2c01c300e10094c0a6c025300470094c1dc40253))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x258337800960cf200258231800960c820025823a8009609f600258012800fe0afe003f82f4800fe007e00e182d1803860bce00e181648038608b200e1841d80386019600e182d98038608d600e1807280386078a00e18307803860bfa00e1809b80386011200e18070804a60a2201298152804a60d1a012983b7804a60ee20129800b804a606fe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x258457800960d4e002582de8009608fe002582e88009608fa0025833e800960ce600258333800960cbe00258347800960cb60025831f8009604b600258201800960c92) (ReplayFast.packedGroup 0 0x960cb2002581d3800960a66002581d2800960972002582af800960ade))))))
def a12 : List (Nat × Nat) := [(18,0xfe078039015e0a904702000e006e), (58,0x74038b9b14aa808003f81b807c037010007c03a011), (64,0x14e07803841a209103801b80bc01f), (68,0xf005f028013e08e04001fc0e006e028013c07c011), (86,0x5fc1e00d104882000fe07003700f803e019), (114,0xfe07803901820af054827c12208e), (135,0x30417c0bd05b02a414009f04e826012208e), (152,0x78039019c0c105f02e41600a904f826012208e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f001cc1a3c0073068b001cc13ec007305a5001cc196c0073063f001cc19240073066f001cc19e400730463001cc19040073084f001cc211c00730081001cc11640073012d001cc16fc0051002d823a800b60cb2002d82af800b60ade002d8324800b60cde002d833c800b608c6002d8320800b6115e002d8353800b60b7a002d823f800b607ea002d8012800b6007e002d82e7800b60146002d81d3800b60a66002d81d2800b60972002d82e8800b608fa002d833e800b60ce6002d8333800b60cbe002d8347800b60cb6002d831f800b60d06002d812d800b60806002d8029800b60d2e002d801c800b6078a002d8068800b60b2e002d8094800b60a22002d8346800b6002e002d8099800b60702002d836f800b60586002d8163800b60756002d8218800b6084a002d831c800b60062002d8062800b61062002d8359800b6014e002d8103800b603f2002d8239800b611d2002d8238800b603c6002d80f3800b603ca002d83ea800b603e6002d80fa800b6120a002d8342800b60a6a002d8344800b6005a013f83d2804fe09d206b88099c0a94026706590099c0e9c026705330099c17a40267057f0099c0e8c026704750099c13ec0267055f0099c1dbc026707070099c1684026705190099c11ac026700470099c0874026702190099c1094026704710099c11cc026708e90099c0ad4026705750218404a60cb2012981d3804a60a66012982f4804a60abe012982b7804a60c9201298337804a60cf201298231804a60c8201298457804a60d4e012982de804a608fe0129801f804a60b9e01298051804a6074a0129825c804a60ba20129823e804a60cfa01298339804a60cce0129832f804a60d1e0129832d804a60c7e0129827d804a60b4a01298345804a601c2012981c0804a60dbe01298163804a60052012981d5804a6084a01298103804a60c6e0129831c804a6025201338083804ce0b4201338235804ce043a0133810c804ce08e201338474811ca025306590094c157c025303a70094c14cc025305e90094c0384025306df0094c0eac025306370094c0b0c025304310094c0e040253056f0094c19240253066f0094c19e4025304630094c1904025308af0094c1a9c025305bd0094c11fc0253003f0094c173c025300a30094c0e8c025306830094c0e940253025b0094c100c025300530094c1a5c025302a70094c099c025302d70094c11c40253059d0094c0874025301e30094c11ac025307d50094c0c740253039d0094c07cc025307210094c1a7c025305590094c155c0ea1010780708041e07020107832c8041e0afe010781d18041e0abe010782b78041e0c92010783378041e0cf2010782318041e0c82010783418041e074e010781d28041e04b6010782018041e00a60107834b8041e115e010783538041e0b7a0107823f8041e0e160107815e8041e08e6010782ce8041e0432010780fb8041e08d6010783ea8041e0732010780f08041e03be010783448041e0d36010781848041e063e05d68070c196401c3057f0070c0e8c01c303a70070c13ec01c3055f0070c1c5401c302a70070c11c401c3021d0070c085c01c3046b0070c11cc01c305a10070c0af40e090039832c800e6074e00398299800e60bd2003982bf800e608ea003982af800e60ade00398324800e60cde0039833c800e608c600398320800e6115e00398353800e60b7a0039823f800e607ea00398012800e6007e003982e7800e60146003981d1800e6074a0039825c800e60ba20039823e800e60cfa00398339800e60cce0039832f800e60d1e0039832d800e60c7e0039812d800e609f6003982cf800e6109e0039801c803860a2200e1815280386045e00e18346803860ede00e18385803860eb600e1802380386070200e1836f80386058600e181b080386047600e1821280386075600e18218803860ef600e1839f80386006200e184748038606be00e18238803860b2200e1810e80386005600e1823580386010200e1818080386025a00e1822c803860b7e05fe801cc1964007303a7001cc13ec0073055f001cc167c0073057f001cc15bc00730649001cc19bc00730679001cc118c00730641001cc22bc007306a7001cc16f40073047f001cc028c007303a3001cc14cc007303a5001cc12e4007305d1001cc11f40073067d001cc19cc00730667001cc197c0073068f001cc196c0073063f001cc0fd4007305a5001cc1a2c007300e1001cc0e04007306df001cc0b0c007302c7001cc0eac00730431001cc109400730639001cc009c00730107001cc1c2c007302a7001cc09cc00730471001cc1d6c0073021d001cc08d40073046b001cc18ec00730847001cc0204007300390094c11640253012d0094c16fc0bfd010780138041e0cb2010781d38041e07ea010781d18041e0afe0107827d8041e0abe010782cf8041e01c2010781c08041e070e010782b78041e0c92010783378041e0cf2010782318041e0c82010784578041e0d4e010782de8041e08fe010780518041e0a66010781d28041e0972010782e88041e08fa0107833e8041e0ce6010783338041e0cbe010783478041e0cb60107831f8041e04b6010782018041e00a60107815e8041e0a5e010782398041e0eb60107810c8041e03ee0107810b8041e06ba010781198041e0456010782358041e08820107831e8041e108e010780408041e08b2010780998041e025a010781088041e0b7e01078083804a60f7e012982ff804a60faa01298253804a60076012980f0804a603be012983e0804a60d9e07fa8070c1c1401c3076f0070c14bc01c3027303ad400fe0cb2003f81d3800fe0a66003f827d800fe0abe003f801f803860c4200e1810f80386044600e1810d8038608e200e182358038608e600e182d9803860b2600e184298038611d200e1841d80386075600e18167818d2007f03a3001fc1964007f03a7001fc14cc007f04fb001fc157c007f057f001fc17a4007f05a3001fc0b24007f076f001fc20ec007f02a7001fc16cc007f0471001fc087408d5) (ReplayFast.packedGroup 3 0x6730062c199c018b065f0062c1a3c018b068b0062c096c018b04030062c13ec018b00a70062c0f14018b0819001c4029e0cb200a781d38029e0a6600a781d28029e097200a782af8029e0ade00a784578029e0d4e00a782de8029e08fe00a782e88029e08fa00a7833e8029e0ce600a783338029e0cbe00a783478029e0cb600a7831f8029e0c9200a783378029e0cf200a782318029e0c8200a782cb8029e005200a7801e8029e10fa00a781c38029e0e3a00a783948029e0b6a00a781878029e08b200a7809d8110200730659001cc0e9c00730533001cc0e94007304b9001cc157c0073056f001cc22bc007306a7001cc16f40073047f001cc17440073047d001cc19f400730673001cc199c0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1298347804a60cb60129831f804a609f6012981ae804a6000201298005804a60c7a01298220804a604c201298187804a60642012980e6804a60e72012982b2804a605c6012982ae815c2018b06590062c0e9c018b05330062c0e94018b04b90062c157c018b056f0062c22bc018b06a70062c16f4018b047f0062c1744018b047d0062c19f4018b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12981d3804a60a66012981d2804a60972012982af804a60ade01298457804a60d4e012982de804a608fe012982e8804a608fa0129833e804a60ce601298333804a60cbe) (ReplayFast.packedGroup 0 0x4a60cb2))))))
def a13 : List (Nat × Nat) := [(22,0xfe07803901820af04701c00dc028), (28,0x3c01c80e105802a414009804882380e006e02f00f804001f), (31,0xf007202bc15209f04702040fe070), (83,0x4001f20f0070837014007002f00f806002d010007c032011), (98,0x2000f907803901c20dc05782a414009804701c00dc05e01f00c004001f), (112,0xf006082f81600a904e82040fe070), (131,0x17e07a83c01c80c105c02c01520a004e82040fe07503801b80bc037), (148,0xf907803901c20be05802bc15208e0380064022009), (153,0x3f81e00e406082f815e0a904c8238102070)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79d0084c15740ae100c5821280316062200c581558031608ea00c5832c803160abe00c582b7803160c9200c58337803160cf200c58231803160c8200c58457803160d4e00c582de8031608fe00c5805180316074e00c5829980316074a00c5825c803160ba200c5823e803160cfa00c58339803160cce00c5832f803160d1e00c5832d803160c7e00c583418031604b600c582018031600a600c5834b8031609f600c582c6803160a3200c581e280316006200c5822080316000a00c5839c803160aca00c583ce803160aba05708002c165c000b03710002c098c000b02610002c1a6c000b063d0002c00ac000b00050062c0424018b06a903df400c60642003180e6800c6011605d68008c02fc002306590008c0e9c002305330008c0e94002304b90008c157c0023056f0008c22bc002306a70008c16f40023047f0008c17440023047d0008c19f4002306730008c199c0023065f0008c1a3c002305110008c1a34002304710008c0c44002302ab0008c23a4002303ab0008c1884002304750008c19240023066f0008c19e4002304630008c1904002300a30008c196c0023063f0008c096c002304030008c13ec0023025f0008c15840023001f0008c10c4002305d70008c00c4002302770008c0c840023009f0008c1104002302950008c1cac0023058d0008c0f140023009b0008c165c002300170008c20c40023003d0008c21f40023001103e2402fe0cb200bf81d3802fe0a6600bf81d2802fe097200bf82af802fe0ade00bf8457802fe0d4e00bf82de802fe08fe00bf82e8802fe08fa00bf833e802fe0ce600bf8333802fe0cbe00bf8347802fe0a2200bf8346802fe08e200bf8188802fe055600bf823a802fe0c9200bf8337802fe0cf200bf8231802fe0c8200bf8051802fe0cb600bf831f802fe04b600bf8201802fe06ee00bf8137802fe04ca00bf8144802fe04e200bf81e2802fe0bae00bf82cb802fe002e00bf800f802fe017e00c581b3803160a2600c582a0803160f7e00c582d580316007a00c5818b8031610fa00c581c381ca2003f08e9000fc0eac003f0297000f402fe0cb200bf81d3802fe0a6600bf81d2802fe097200bf82af802fe0ade00bf8457802fe0d4e00bf82de802fe08fe00bf82e8802fe08fa00bf833e802fe0ce600bf8333802fe0cbe00bf8347802fe0cb600bf831f802fe0b2e00bf823a802fe0c9200bf8337802fe0cf200bf8231802fe0c8200bf8051802fe09f600bf8212802fe011600bf83ac802fe039a00bf831e802fe088200bf8015802fe000a00bf83df802fe007a07c48045c14fc0117055503784007e11d2001f81d28007e074e001f812d8007e0a66001f82af8007e0ac2001f84098007e066a001f83b98007e0ae2001f82d58007e0692001f818b8007e1066001f82ac8007e0aae07528009c1964002704750009c0094002706210009c087c002704710009c086c002704730009c23a4002703ab0009c088c0027046b0009c00fc0027055f0009c15bc002708af0009c1a9c002705bd0009c11fc002705d10009c11f40027067d0009c19cc002706670009c197c0027089d0009c03ac002706490009c19bc002706790009c118c002706410009c173c002700a30009c0e8c002703a70009c14cc002703a50009c12e40027068f0009c196c0027063f0009c096c002704030009c13ec002705a50009c1a2c002700bf0009c0c74002700c50009c1634002705290009c0f14002705970009c00a40027003d0009c03e4002701630009c04a400270013000fc1094003f0635000fc02ac003f0825000fc0ab4003f07eb000fc022c003f07c5000fc0d74003f0001000fc002c003f063d000fc1104003f0261000fc0c3c003f0321000fc0734003f0751000fc0b8c003f055702b84004e0cb2001381d38004e0a66001381d28004e0972001382af8004e0ade001384578004e0d4e001382de8004e08fe001382e88004e08fa0013833e8004e0ce6001383338004e0cbe001383478004e078a0013832d8004e0c7e0013812d8004e08060013843e8004e070e001383458004e0756001383108004e09f60013812f8004e0ac2001381518004e052e001382188004e0182001383f58004e0952001383e28004e003e00138009805a6089a0169831d805a609f2016980b4805be0e5e016f82eb805be061e074e80b4c0c7c02d3032100b4c15c402d3062f00b4c0bd40e890163832c8058e074e016382998058e074a0163825c8058e0abe016382b78058e115e016383538058e0b7a0163823f8058e0ba20163823e8058e0cfa016383398058e0cce0163832f8058e0d1e0163832d8058e0c7e0163812d8058e08060163843e8058e070e016382388058e0c420163827d8058e04da016381378058e04e20163809f8058e0ac2016382188058e0182016383f58058e0952016383e28058e003e016380098058e089a0163831d8058e09f2016380a98058e0b12016382da8058e05e6078c80a9c11c402a7045900a9c04ec02a7044100a9c0c3c02a701cd00a9c204c02a705d700a9c14fc0dd5013f8310804fe0cb2013f81d3804fe0a66013f81d2804fe0972013f82af804fe0ade013f8457804fe0d4e013f82de804fe08fe013f82e8804fe08fa013f833e804fe0ce6013f8333804fe0cbe013f8347804fe0cb6013f831f804fe09f6013f8212804fe0156013f83f5804fe0116013f83e2804fe0002013f8005804fe0c7a013f8220804fe061e013f80e6804fe0bae013f8170804fe05c606f08094c0f14025306590094c0e9c025305330094c0e94025304b90094c157c0253056f0094c22bc025306a70094c16f40253047f0094c17440253047d0094c19f4025306730094c199c0253065f0094c1a3c0253068b0094c11c4025306210094c196c0253063f0094c096c025304030094c13ec02530129009fc1f14027f008b009fc004c027f07eb009fc18ec027f037b009fc02ac027f04f9009fc1094027f025f009fc184c027f009f009fc1594027f074f009fc1574027f030f009fc204c0ae1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6670062c197c018b068f0062c196c018b063f0062c13ec018b00c50084c04a40213072b0084c042402d3036700b4c0f1402d3084f00b4c020402d3030100b4c04b402d3045900b4c16fc0f7d01298299804a609f601298134804a6045a012982b2804a604f605668084c1094021304750084c19640213055f0084c15bc021306490084c19bc021306790084c118c021306410084c22bc021306a70084c16f40213047f0084c028c021303a70084c14cc021303a50084c12e4021305d10084c11f40213067d0084c19cc021306670084c197c0213068f0084c196c0213063f0084c1a0c0213025b0084c100c021300530084c1a5c021304fb0084c00c4021304410084c0014021307390084c15940213) (ReplayFast.packedGroup 2 0x18b03110062c0aac018b04750062c1964018b055f0062c15bc018b06490062c19bc018b06790062c118c018b06410062c22bc018b06a70062c16f4018b047f0062c0094018b003f0062c173c018b00a30062c0e8c018b03a70062c14cc018b03a50062c12e4018b05d10062c11f4018b067d0062c19cc018b))))
def a14 : List (Nat × Nat) := [(2,0xe807172aa02bc1520a7042017809203e01b808003e011), (8,0x10007f03f41e00e4070830016e0af054826411c07803800f804001f), (9,0x1fc0f0072030015e0a904c02380e006e), (15,0xd284001fa0f907b83901c20d806002dc15e0a9053027011c078), (24,0x2000fe07c83901b00c905c02d8152088), (69,0x7f03dc18e0b6), (95,0x10007f03f41e00e407083001620af054826411c07803800f804001f), (98,0xfe07c83c01c80e105f02ec16c0b005782a413208e03801b807c020), (159,0x14008804001fc0f907803a01c80e106002e016c08803800f806002d010006402200e), (169,0x4001e00e8072038419c0b805b82a411008603c01c00a2011), (177,0x1b30a004402000fe07803901c20c005882bc15208e03c01c007c030010006402200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x105823f804160ba20105823e804160cfa01058339804160cce0105832f804160d1e010581bb8041604da010581328041605120105813880416078a0105846680416020a010981c08042601be010980698042601b2010983a98042607be0109821880426084a0109813d804260b6201098127804260ace0109812481cca020b04750082c1964020b055f0082c15bc020b06490082c19bc020b06790082c118c020b06410082c22bc020b06a70082c16f4020b047f0082c0e5c020b06830082c0e9c020b03a50082c014c020b06970082c00b4020b04590082c14cc020b04b90082c1744020b047d0082c19f4020b06730082c199c020b065f0082c1a3c020b068b0082c03ac020b046b0082c0464020b06210082c0314020b03df0082c16c4020b01050084c1094021306230084c07a4021301870084c03dc0213020d0084c0424025304310094c04a4025704710095c07640257015b0095c20b4025707b70095c136c025704f30482404a60aea0129823a804a60cb2012982af804a60ade01298324804a60cde0129833c804a608c601298320804a6115e01298353804a60b7a0129823f804a608d60129808c804a6072e01298474804a608e60129839e804a603da012983db804a6073201298270804a603c2012982eb804a60d3601298344804a60a6e073a8084c1964021303a70084c14cc021303a50084c12e40213055f0084c15bc021308af0084c1a9c021305bd0084c11fc021305d10084c11f40213067d0084c19cc021306670084c197c0213068f0084c196c0213063f0084c13ec021302cf0084c1d4c021301370084c09ec021307b10084c21f40213063b0084c12ac0213049303d4404160c420105832c80416074e0105829980416074a0105825c804160abe010582b780416115e01058353804160b7a0105823f804160ba20105823e804160cfa01058339804160cce0105832f804160d1e010583458041609f6010582d2804160c9201058337804160cf201058231804160c820105816980416109a010583a980416026e01058290804160e660105812480416049a010582b3804160d120105813d8041602aa01058218804160f620105806080416030e07f48075c188401d706590075c0e9c01d705330075c13ec01d7055f0075c03ac020b00df0082c0364020b03df0082c214c084900eb832c803ae074e00eb8299803ae074a00eb825c803ae0abe00eb82b7803ae115e00eb8353803ae0b7a00eb823f803ae0ba200eb823e803ae0cfa00eb8339803ae0cce00eb832f803ae0d1e00eb8324803ae0cde00eb833c803ae08c600eb8320803ae09f600eb8062803ae07be00eb82c9803ae10a600eb841c803ae084a00eb81c3803ae05fa00eb817d803ae0c4600eb8220803ae089a00eb807b803ae001600eb800d81ea2018b00a30089400960c420025832c80096074e0025829980096074a0025825c800960abe002582b780096115e00258353800960b7a0025823f800960ba20025823e800960cfa00258339800960cce0025832f800960d1e002583458009609f6002582d28009608ea00258324800960cde0025833c8009608c600258320800960d060025812d80096080600258029800960d2e002580168009608b2002581cb800960cb60025831f800960746002581018009604020025801f80096043e00258111800960436002582e780096113a002582388009608d6002582398009611d200258012803160b6a00c584238031610d600c581e280316070e00c5804d803160b2e00c5843e80316007a00288016c06d4005b01b70482400960cb2002581d3800960a66002581d2800960972002582af800960ade00258457800960d4e002582de8009608fe002582e88009608fa0025833e800960ce600258333800960cbe00258347800960cb60025831f800960c9200258337800960cf200258231800960c82002581bb800960512002581e2800960b2e0025801480096007a0025807c8058a002706590009c0e9c002705330009c0e94002704b90009c157c0027056f0009c22bc002706a70009c16f40027047f0009c17440027047d0009c19f4002706730009c199c0027065f0009c1a3c0027065b0009c18fc002706490009c19bc002706790009c118c002706410009c11d4002703f50009c13ec002700250009c0e8c0027003f0009c173c002700a30009c00b4002706210009c087c002702230009c086c002700eb0009c2274002704710009c11ac002704730009c004c018b02ab0062c0c44018b00bf0062c0044018b00c50082c0f14020b058d0082c213c020b00810082c0c04020b022f0082c1cac020b012d0082c1164020b03670082c16fc0f7d00c5832c8031608ea00c5801280316043e00c5823880316043600c582398031611d200c581d5803160abe00c5831a8031601d600c5801f803160ade00c58457803160d4e00c582de8031608fe00c582e88031608fa00c5833e803160ce600c58333803160cbe00c5844e80316044600c5823580316018a0105815680416084a010581d3804160a66010581d280416097201058347804160a220105834680416062201058155804160c9201058337804160cf201058231804160c82010582e78041601460105832d804160c7e0105812d8041608060105827d804160136010582cb80416002e010580828042606ba01098116804260f8a0109831e80426007a0109801581efa020b00250082c11d4020b003f0082c173c020b06590082c0e9c020b05330082c0e94020b04b90082c157c020b056f0082c22bc020b06a70082c16f4020b047f0082c1744020b047d0082c19f4020b06730082c199c020b065f0082c1a3c020b065b0082c18fc020b05970082c1094020b06490082c19bc020b06790082c118c020b06410082c028c020b03a30082c1a0c020b025b0082c100c020b00530082c1a5c020b04fb0082c00c4020b04410082c0014020b072f0082c1d44020b031f0082c1624020b069b0082c1164020b013b0082c04140213087d0084c04ac0fb9) (ReplayFast.packedGroup 3 0x1590094c1ea4025304410094c006c025302f90226404260a660109827d8042605a606128075c188401d706590075c0e9c01d705330075c0e9401d704b90075c157c01d7056f0075c22bc01d706a70075c16f401d7047f0075c174401d7047d0075c19f401d706730075c199c01d7065f0075c1a3c01d7068b0075c13ec01d705a50075c096c01d704030075c211c01d703c50075c026c01d501058012804160c420105832c80416074e0105827d804160abe010582d280416115e010583538041608ea010582b7804160c9201058337804160cf201058231804160c820105834180416074a0105812d80416080601058029804160d2e010580168041608b2010581cb804160a660105825c804160b7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6410094c22bc025306a70094c16f40253047f0094c0464025306210094c0e9c025305330094c0e94025304b90094c17440253047d0094c19f4025306730094c199c0253065f0094c1a3c025304fb0094c026c025300c50094c0f7c025305b10094c21ac025303870094c0424025304250094c188c025301870094c03dc025307b10094c12ac0253) (ReplayFast.packedGroup 0 0x94c19640253055f0094c15bc025306490094c19bc025306790094c118c0253))))
def a15 : List (Nat × Nat) := [(9,0x7f03c01c80af04701c00dc028), (18,0x3f81e00e406002bc15209804702040e006f), (22,0x74038b81fc0de04f), (98,0xddc6c52d3030010007f01f00c005a025010007c032011), (117,0x1e00ee070833c1800b005782a413008e04001fc0e0020), (130,0x3f81e00e406002c415e0a904c02380e006f), (132,0x77039016e0b0057829413e08e), (148,0xf0077039019e0c005802bc11c08003f81c00c203e0168080032011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4250000c009c000303a50000c12e40003055f0000c15bc000308af0000c1a9c000305bd0000c11fc000305d10000c11f40003067d0000c19cc000306670000c197c0003068f0000c196c0003063f0000c19240003066f0000c19e4000304630000c1904000306830000c096c000304030000c014c000306970000c13ec000305970000c00a4000301830000c00f400030001000ec1ce4003b0751000ec0b0c003b00eb000ec1ec4003b0857000ec12ac003b001d03e4403ae0cb200eb81d3803ae0a6600eb827d803ae070e00eb80a5803ae10f204408000c0dc4000302630000c09840003069b0000c18f4000304e30000c00040d5100c182998030609f600c183aa803060e7200c1843c8030604c600c1813e815c2016f0533005bc13ec016f02c703094002e0cb2000b81d38002e0a66000b81d28002e0972000b82af8002e0ade000b84578002e0d4e000b82de8002e08fe000b82e88002e08fa000b833e8002e0ce6000b83338002e0cbe000b83478002e0cb6000b831f8002e04b6000b82018002e0c92000b83378002e0cf2000b82318002e0c82000b827d8002e0b6a000b84238002e10d6000b81e28002e070e000b817e8002e05f6000b82cb8002e0882000b82268002e0052000b8005802de003600b7801e81f22010b06590042c157c010b056f0042c1924010b066f0042c19e4010b04630042c1904010b08af0042c1a9c010b05bd0042c11fc010b03a70042c14cc010b04590042c179c010b03df0042c028c010b03970042c1744010b047d0042c19f4010b06730042c199c010b065f0042c0e94010b025b0042c100c010b04fb0042c0e8c010b02030042c0384010b06df0042c0eac010b00ab0042c11ac010b08470042c0f14010b00d10042c1964010b03a70042c14cc010b03a50042c12e4010b055f0042c15bc010b08af0042c1a9c010b05bd0042c11fc010b05d10042c11f4010b067d0042c19cc010b06670042c197c010b068f0042c196c010b063f0042c165c010b06490042c19bc010b06790042c118c010b06410042c00a4010b003d0042402ae0cb200ab810e802ae043200ab8238802ae11d204728042c1164010b06590042c0e9c010b05330042c0e94010b04b90042c157c010b056f0042c22bc010b06a70042c16f4010b047f0042c1744010b047d0042c19f4010b06730042c199c010b065f0042c1a3c010b065b0042c18fc010b04fb0042c0e3c010b05a10042c16d4010b083f0042c20f4010b03870042c1104010b08570042c002c010b001d03e4400960cb200258457800960d4e0025823a800960abe002582b7800960c9200258337800960cf200258231800960c820025834180096074e002581d28009604b6002582018009600a60025834b80096005a0025822c80096072e002582998009609f60025831080096004a0085808280216009a00858042802ae070200ab806c802ae0c2604248026c1964009b03a70026c14cc009b03a50026c12e4009b055f0026c15bc009b08af0026c1a9c009b05bd0026c11fc009b05d10026c11f4009b067d0026c19cc009b06670026c197c009b068f0026c1a2c009b04fb0026c1694009b08cd0026c0134015708470235402160c420085832c80216074e0085829980216074a0085825c802160abe008582b780216115e00858353802160b7a0085823f802160ba20085823e802160cfa00858339802160cce0085832f802160d1e008583458021609f6008582d28021608b20085812d80216080600858324802160cde0085833c8021608c6008583208021608ea008580758021608d60085808c802160252008581e280216010a00ab81ef802ae109600ab830e802ae0c3e00ab8212802ae10d200ab8095802ae015600b78167802de030e00b78218802de018207f28042c11d4010b06590042c0e94010b03a70042c096c010b04030042c14cc010b04b90042c157c010b056f0042c22bc010b06a70042c16f4010b047f0042c1744010b047d0042c19f4010b06730042c199c010b065f0042c1a3c010b068b0042c03ac010b046b0042c04a4010b03c50042c1924010b066f0042c19e4010b04630042c1904010b01190042c1884010b00b70042c1094010b00270042c02ac010b012d0042c188c010b008503f9404b60cb2012d81d3804b60a66012d81d2804b60972012d82af804b60ade012d8457804b60d4e012d82de804b608fe012d82e8804b608fa012d833e804b60ce6012d8333804b60cbe012d8347804b60d16012d827d804b60b4a012d832d804b60c7e012d8324804b60cde012d833c804b608c6012d8320804b6030e012d807c804b60256012d8014804b60f7a012d8424804b6092e012d8294804b60b22012d83a1804b6090a012d8119804b60d5e012d80ac81102016f0475005bc1964016f03a5005bc0e9c016f025b005bc100c016f0533005bc12e4016f055f005bc15bc016f08af005bc1a9c016f05bd005bc11fc016f05d1005bc11f4016f067d005bc19cc016f0667005bc197c016f068f005bc1a2c016f00eb005bc11ac016f0129005bc0f14016f0649005bc19bc016f0679005bc118c016f0641005bc0464016f0621005bc196c016f063f005bc13ec016f025f005bc184c016f0611005bc0b34016f0431005bc0304016f012d005bc060c016f0187005bc00a4016f07f3005bc0dec016f04a1005bc02dc026f07bd009bc11c4026f0497009bc00ec026f063b009bc1a14026f027f009bc14d4026f0571009bc0c7c026f0333009bc1cec026f02dd009bc1bb4026f0813009bc1c8c026f032b039e404b60cb2012d81d2804b6074e012d812d804b60dba012d8299804b60972012d82af804b60ade012d8457804b60d4e012d82de804b608fe012d82e8804b608fa012d833e804b60ce6012d8333804b60cbe012d8347804b60d16012d827d804b60b4a012d8095804b61092012d843c804b60a5a012d8294804b60882012d8317804b602b2012d83a2804b60f62012d80a181132025703870095c0bfc025707b10095c05640881) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4750000c157c0003056f0000c19240003066f0000c19e4000304630000c1904000306830000c0e9c000303a50000c0fd40003025b0000c100c000300530000c1a5c000300130000c00b4000304590000c14cc000304b90000c16f40003047f0000c17440003047d0000c19f4000306730000c199c0003065f0000c1a3c000304fb0000c16940003068b0000c0094000305e90000c179c000303df0000c0004001700d10005c0104001708470235400060cb2000181d3800060a66000181d2800060972000182af800060ade00018457800060d4e000182de8000608fe000182e88000608fa0001833e800060ce600018333800060cbe00018347800060d1600018324800060cde0001833c8000608c600018320800060d06000181fa8000604b6000182018000600a60001834b80006005a0001822c800060bce000181ef80006072e000182f480006016e0001821280006004e000180748000609f6000182d280006010a00018051800060cb60001831f80006001600018235800060002001d81e2800760b3e001d842780076070e001d817f800760256001d8220800760306001d80c4800760426001d80ac800760052001d83de80076092e001d831d800760b22001d82f780076090a001d82ec800760862001d83568007609b6001d801d800760162001d8482800760ff6001d8279800760d9e001d80f081eda000306590000c0e9c000305330000c179c000303df0000c0e5c000305e90000c02dc0003) (ReplayFast.packedGroup 0 0xc1964000308af0000c1a9c0003))))
def a16 : List (Nat × Nat) := [(0,0x7f03c01c80af04c02380e0028), (38,0xf006782c015209804701c0082021), (85,0x3640f004081fc0e0061), (91,0x7703901820b705802bc14a08e), (96,0x7703901a00cf06482f81600af05602a414a08e), (117,0x78039019e0ba05782b015608e03801840a2011), (149,0x5801e00d106782441000700308178040019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5110008c1a34002300c90008c196c0023063f0008c19240023066f0008c19e4002304630008c1904002304750008c028c002305970008c00740023087d0008c21d4002307f50008c00f4002300b90008c0e8c0023021b0008c20c4002307bf0008c11cc0023002f0008c0044002f0591000bc00ac0849000b83108002e0cb2000b84578002e0d4e000b823a8002e0abe000b82b78002e0c92000b83378002e0cf2000b82318002e0c82000b83418002e074e000b81d28002e04b6000b82018002e00a6000b834b8002e005a000b822c8002e072e000b81328002e0016001781c08005e01be001780698005e01b2001783a98005e07be001782188005e084a001782d88005e048a0017842281cca001706590005c0e9c001705330005c0e94001704b90005c157c0017056f0005c22bc001706a70005c16f40017047f0005c17440017047d0005c19f4001706730005c199c0017065f0005c1a3c001705110005c1a340017025b0005c100c001702890005c0f14001700170005c1884001708cd0005c09940017026f0005c0ddc001700c90005c11d4001706490005c19bc001706790005c118c001706410005c1a0c001700530005c1a5c0017002d0005c1164001703970005c196c0017063f0005c13ec0017000b0013c11ac004f02230013c0464004f07f50013c061c004f00f70013c0074004f03df0013c16c4004f00250013c1ed4004f07b10013c1eac004f07a90013c057c004f01610013c1214004f06850013c1134004f063d0013c14d4004f08350013c090c004f07590013c1a24004f02eb0013c054408810025832c80096074e002582998009609f6002581c380096028e0025841a81132001706590005c0e9c001705330005c0e94001704b90005c157c0017056f0005c22bc001706a70005c16f40017047f0005c17440017047d0005c19f4001706730005c199c0017065f0005c1a3c001705110005c1a340017025b0005c100c001702890005c0f14001700170005c1884001708cd0005c09940017026f0005c09b4001703770005c0324001704750005c19240017066f0005c19e4001704630005c1904001706830005c014c001706970005c00b4001704590005c0e5c0017065b0005c18fc001704fb0005c002c004b07f50012c07a4004b00f70012c0074004b03df0012c164c004b08530012c20e4004b04250012c0e1c004b07ab0012c1ea4004b04850012c18f4004b02430012c1d64004b02e70012c1cac004b05eb0012c1a6c004b03890012c11c4004b04e10012c136c1059001d807b8007601f2001d8051800760b2e001d8418800760f7e001d83e280076005e001d824381642001706590005c0e9c001705330005c0e94001704b90005c157c0017056f0005c22bc001706a70005c16f40017047f0005c17440017047d0005c19f4001706730005c199c0017065f0005c1a3c001706210005c0a24001708cd0005c11d4001703a30005c00fc0017021f0005c086c001705cf0005c02fc08e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11804d800460022001781ef8005e007e001780848005e0b26001783fa8005e084a001784348005e022e0017807b8005e01fa001781678005e10fa001783d48005e0862001781ae8005e090a001782ba8005e0c7a001782c88005e0486001781308005e0eb2001781738005e006a0017824c8005e0706001781728005e0d360017835a8005e0fc6001783448005e09b6001780b28005e024e001782398005e0f86001784748005e02ae04708008c1964002303a50008c0e9c0023025b0008c100c002306210008c0f140023009b0008c14cc002304b90008c157c0023056f0008c22bc002306a70008c16f40023047f0008c17440023047d0008c19f4002306730008c199c0023065f0008c1a3c0023) (ReplayFast.packedGroup 0 0x1181e2800460036))))
def a17 : List (Nat × Nat) := [(5,0x3f81e00e406002c415e0a904c82380e006f), (8,0xe807173771b14b4c5540d283f81e00ee072038419e0c005a02c015e0a90528288138099048023810807f03801bc0a004e026812408203e01e00b404001d), (14,0x3771b14aa814103f80f806002000f807402200c), (18,0xf0077037819e08e03801840a2011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s18 := by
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
  exact h18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1178 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1178 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1178 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1178 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1178 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1178 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1178 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1178 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1178 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1178 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1178 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1178 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1178 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1178 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1178 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1178 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1178 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1178 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1178 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1178 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1178 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1178 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1178 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1178 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1178 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1178 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1178 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1178 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1178 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1178 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1178 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1178 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1178 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1178 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1178 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1178 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1178 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1178 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1178 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1178 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1178 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1178 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1178 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1178 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1178 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1178 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1178 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1178 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1178 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1178 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1178 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1178 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1178 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1178 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1178 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1178 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 63, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1178 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3647) : outRef i%2≠0 → outRef i/2<1178 ∧ newAt (outRef i/2)=i := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
    · by_cases he0_7 : i<448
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
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_10 : i<640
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
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
        · by_cases he14_15 : i<960
          · have h := routePg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
        · by_cases he17_19 : i<1216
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
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
      · by_cases he21_24 : i<1536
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
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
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
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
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
        · by_cases he38_40 : i<2560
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
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
    · by_cases he42_49 : i<3136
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
      · by_cases he49_53 : i<3392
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
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3647 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3647 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3647 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3647 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3647 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3647 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3647 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3647 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3647 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3647 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3647 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3647 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3647 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3647 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3647 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3647 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3647 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3647 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 26, newAt (1152+i.val)<3647 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1178) : newAt i<3647 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_9 : i<576
  · by_cases he0_4 : i<256
    · by_cases he0_2 : i<128
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · have h := newPg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
      · by_cases he2_3 : i<192
        · have h := newPg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := newPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
