import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x4482f4044c117045413e2e0cb1e0b200d5034c0c203040be0d3cb1d0b1c05e017408101102fe01082fd2cc42d30b48180076421709402150850b1c0418104040c0d007f40b902e01f802d80b506bc03b2c0c05201500cf015805502c00af03b80ea02980a2027807b01dc026008001f else (if page < 2 then 0x188089149004d013004914985252f4cba52e68b872d80b2209bc3d309cc27209c428f0a48293095c3c3095025d0f142550f043c6095825a0f0849d0f1044e087c3860868385126421d0e10b0907b82060d602011028204077433b0ce033a112c1df0ce41c20c281bd0c20b842d74b1f else 0x2fecbe72eacb9e2e2cb662d5cb282c345d00a0828009fc2970a68227088859d0894624166c1e415681e718145580678198065c556066c19a1664552154419d06705c20658554154c19916585953014bf92f94ba82d8cb25047c11c046c0da14600fc15a00ca031856a15a4b9b1554063)) else (if page < 5 then (if page < 4 then 0x129c4a61aa8c4d12084a1128c4a418acc342e80465119046311d4bf310d445a117460d19f0c1e104c42730ccc113020bea2ebcb9f2da4b2a0f583da0f643d81794689179c68b1a9c3c80f243ca0f305c90f385cb0e2038d168438b167c6970cf8344157c6650d086752de4b3b3038c07 else 0x24307ab1ea49030be87811df89200bc82f10a1c84322f084121008bd090424509102431f5c778211078b05a816c05c016e1e4c76b1f2c80303847f41f107c3027406901a879e1d8075f0064c50313cc4b30d8c142ffcbed2f6cbb22e88b902db04ba12f44bc3128c352ec4ba12e3c4a9) else (if page < 6 then 0x28488d413884e713984e513904fd140c4fa14144fb14049c523709df12a84ab2748966274c490123c89e256489f256889c271c46a11a046925189b5250c440110c44221c093021c8931266c86e24b88502120847213084b24f03b90ec837924507ff1ff490f0d2c7e01f787dd253c32a else 0x2930aa825c49702934abc1a509482534a322528a2f2a9494b2abc661195c65119546522a5c64018f063f18f48cc23408cb295885c2158a2a2164a47214ca25216c85a2944854289ca26215ca4529105b516e45b716d8a182920590161458716207e81f90a351534544151c7b61e24785))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x9ac20c072419f05180fe022873d1ce09f727ec9fc2b2c9fa27f4a9f27fcaa12b30a002a88acd2b507321cc47301cbca9a1c9871f1c80ad5276c9dc2b0470b1c249c127009c22ad09841b306c81b2c6ca1b546d91b746d61b686e01b5c6db1b886de1b7cac729686a21a80972293c96e else 0x331009c315ccc30060c561cd07251c386ee1b3865816f859215384e812544470ee837a0cb88fb0b1824b05cc40c0ba0c55314cc512b38aca1b409f613a89950ff89010b387371ca07191c486ff1af06ac1a4c66017ac5cf1690575158453512e44a511e845f0f4838e0d783450c4429f) else (if page < 10 then 0x2e80b302c40ae029c0a5028c09f011c03d00d00270094022033805100a0d183288d151a54c9e3274d1119c8c9a3434662342cd0a3258622324c6033408d013400cff33f4cfc33e8cf933d0cf333c4cf033b8ced31fc417339cce3337cc700ab0cd6318c213317c1d4331ccc63164cc5 else 0x24d0a202ac091c246cab12a9caa429bc00129b4a6b29b0a6a159052014841ac26ac75722d48891f6c7d91f287c81f147841df077a1dcc7711d907611d747680c3c532199069e19fc66f0aa820815c4209189456f07201c514c41c6181852f17b02e703c021603b407d07685fd03100bc)) else (if page < 13 then (if page < 12 then 0x1f000c902d0a70008402b0ec4c540ed410e00385170a8074c072c2a3142005c05c424d04249dd122c4df090045029c83b01b947131c506f823d08f00fec94510ac7670ea02511b90102003480c1d64ca91d047be05bcd0e26e4c5215086b628047422ab0cf733d8cca3324a432af4a22 else 0x9e413a126c0d4015c45e03146452a8c80e0f5012e1c345b129cc66d0bb47691da87bc209818423cc72c13ac26006b85b829b842829c45ba193c3f905a01661380158268446024e825300708ba047495b20607a0163471d23d458c21488941e647910c9893915283b410a818206387ba) else (if page < 14 then 0x45817e042c0aa209034015f0584012033c1c187bb212458e06043a205005e9152c67d1b0c6a517446b31a9068019d883009dc68d0a0427b09d858a25a473f24548f103fc90524008eb057c10d04609ec1c1c49a09e845311bc4521c7827404e464e114440711ec347113029e0f4449c else 0x34783b60eac3990e943970e743921ccc3b804803bd1c90597168c59417a83bc04c4549))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x3304cc13304cc133045590984cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304262088ccc133044a52610cc13304cc11c904a604c059e051800104dc49319ac10b12680f6059428a219c50e2854396 else (if page < 2 then 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc11a10cc13304cc13304cc10198cc133047c23304cc13304cc10430cc13304cc13304cc109b0cc13304cc110eccc13304cc133046c433042631378cc10b84cc109a4cc13304cc1 else 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1)) else (if page < 5 then (if page < 4 then 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1 else 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1) else (if page < 6 then 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1 else 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1 else 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1) else (if page < 10 then 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1 else 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1255ccc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1)) else (if page < 13 then (if page < 12 then 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1 else 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1) else (if page < 14 then 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1 else 0x3304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc13304cc1))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x25c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780bc05600f9684a65a1119602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01800b404800cd602f015802fb01780ac017780b405600bec05e02d015ca42232805401a007003001480980492805401a007003001480980112805401a00700300148090011a4052025004ee02f013801f380bc052027bc052027003ee02f014809e4a115ca02d0148097501680a404b84082021008e102080840338408202100ee1020808403f8404201f00ec1010807c03b1f088c7813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c03401600747013805c01e008003a01a0067e03b00f806ed807c03600bec03e01b005db01d8074037d807403600bf807403600b8403e01900bee01f00b801e2210b88024006002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a003001000440180089e01f007802ef00f803c0173405a01d006cd016804401b3405a00d005cd00880340170a045012805401a007003001724052019004c9014804401324052009003c9008802400f48044012007,0xf4e0eea0e860e220dbe0d5a0d2c0d160d000c9c0c380bd40ba60b790b4c0b1f0b090aa50a4109dd09af09820954092708fa08e408b60889085b082d07ff07d107a30775075f06fb0697063305cf05a205740547051904ec04c004930466045003ec0388032402c0025c022e020101d301a50177014900e500b70089005b002d0000) else (if page < 2 then (0x2900c803401600a0049022002348164092009a204f024811f3813c08e007ae04f023801e7812408e007ce04f024811eb813c092047a084ee8212fa084b682129a0847e82111a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e0060020c102080e40438204101e80870408203f010ff01f80bc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff01d80bc03ff80ec06e02ffe04101f80be080fc05e01f8203f01b807e080fc06e02ffe04101f80ee080fc07602f8203f01d80dfe810407a01dfa04101e80b6080f405a01dfa03d01d80b7e810407a03b8203d01d8076080f407602d9d842e740ba03d00f807803b015006bd80ec06601bf603b01980afb01980ac037ec07a03b019fa03b019806fc80e4052019f204101c80a7c80e406a029f203901b80a7c81040720378203901b8066080e406e029ee037019805fb80dc066027dc06602700bf2037019809e5e12997847e5e111,0xc060ba20b740b460b180aea0abc0a8e0a600a4a0a340a1e0a0809f209dc0978091408b0084c07e807b9078a075b072d06ff06d206a406760649061c05ee05c0059205640536050804da04ac047e0450042203f403c603980382031e02f002c202950267023a020c01de01b001820154012600f800ca009c006f0042002c00160000) else (0x2c2149b08506c212fb084b6c2129b0847ec211db08446c210bb0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020c205d0288087081740b2021fa06102e80770817409a01dfa06102e8137081740b601dfa06102e816f081740b604dc20590248067c81840b2049c205902b8067c81840b2057c205902b8127881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204de205102681270814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781369e14da785269e141a784be9e11fa784469c0ce03701780a004f025003a9c0ce03701780a004f023003a9c0ce037017809e04a023003a980cc03601700a004d02500336817409a045ba05102680368813c09a04bb604f025802e7813409600bd604f026812ed813c09a04ba484b7081640a2049a403200d0058028012408c008,0xbe60bd00bba0ba40b8e0b780b620b4c0b360b200abc0a5809f4099009620934090608d808aa087c084e082007f207c407960768073a070c06de06b006820654062605f805ca059c056e0540051204e404b60488045a042c03fe03e803d203bc03a60390037a031602b2024e01ea01bc018e01600132010400d600a8009200640000))) else (if page < 5 then (if page < 4 then (0x17c07e02000fa07a03601700797c07e02000fa0740360170079f40f6075036dec2eb7a07d01f80f60720350168075fc0f605b01dff03d81ac077fc0fa07b01dff03e81ec0b7790b0de425b7807c02000f207603a01600717807c02000f207603401600717807c02000f20740340160071e40ee05901cddc28b7607b01f80ee072033015806dfc0ee05701bff03c81dc06ffc0f207702bff03c81dc0cf750a9dd01e807803a81c80c805401a7d03c81d406b710b0dc429f710a6dc428371097dc425b7108fdc42237004001c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e20710368147c40e206d034f881c40de051f103881bc0d3e207103781b77819c09e02fde06b02780bf881bc09e02fe206f03380bf881bc0ce04fe206f03580bf881bc0d604fe206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029f20710348127c81c40d2065e206903380a7c81c40d2067b18496c6115b0853ec214d,0xc750c110bad0b7f0b690b050ad70aa90a7b0a4d0a370a2109bd095908f508c708b1084d081f07f107c30795077f071b06ed06d706c106ab0695067f06690653063d05d90575051104ad047e044f042003f103c2039403660338030a02dc02ae02800252022401f601c8019a016c013e011000e200b4008600580042002c00160000) else (0x7482e41520a5b90548294113520a70528226e41520a7052f302d81500a7051021804d6e0af053821ebc1520a7043db82bc1520a7e5056829404bca0a90528097801800a104f0270130020e10608284123c20c1050827f8414209f048e0828413e091e106f828413f7c0a004f826812c08e00f6f02f814009f04d023803dbc0be050027c12c08e00f6f02f813e09a04b023803d7609f04d822edc13e097043f08344142091d0058028012208e0460222c01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e04400428412208d044cf824411e0879f048823c117da0cd05682373015809c046822810800ccd056824411b9a091046822eb412208d045e502a813408e046022c015900a804c022410c0840046402a01300900448210011920a9048822724122089043d48244112087c6053025811c088043801afe17dbf85e6fe171bf8586fe14fbf8526fe141bf84eefe12fbf84b6fe129bf847efc08003f81e80ec06e02f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa171be8586fa12fbe84b6fa129be03f010007d03d01d00d803c,0xd5b0d2c0cfd0cce0c9f0c490c1a0beb0bbc0b8d0b5e0b080ad90aaa0a7b0a4c0a1d09c70971091b08c508960867083807e2078c073606e0068a065b062c05fd05ce05780549051a04eb0495043f03e903ba038b035c030602f002da02c402ae02980282026c02560240022a021401fe019a013600d200bc00a60090007a00640000)) else (if page < 6 then (0x39c19e0c9063c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e014004080030417c0bc05802800810006082f81700b00500102020c10508106020c105c8107041720a1020c041820bd020e082f4142041c105e82e40830106082f4173820bd05c8286020fd06082f70017a0ba05a02b013803cfc05e82e81680ac04e00f3f41820bd05de082f41760adfd07d82f4177f40be05e02ec15409a01d7d02f81760b20550268075f60bb059826fec1760b3055fd82f417609bfb05e82ec1577a0bb059826e020f906082e7e01800b905b02d0130038f805c82d81680a804c00e3e01800b905a02a0130038f906082e4153f20c105c82df041720b7054df02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b7059825fdc16e0b3053fb82e416e097f705c82dc14fee0b905b82cee416e0b304bdc82dc1660a7f106082c4123e20b10548247041620a9048f882c415a091c105882b4123e20b105782a7b817c0b005782a814c02eee05f02c015e0aa04700bbb01780b005682a814802ced05e82b414b7a0ad0528236b41560a5046de82b41560a5ea05d02b01560a204500aaec15e0ab045dd82b415608baf05682ac117760af05682afa01700b00548298110028,0xefe0ecf0e780e220dcb0d740d1d0cc60c960c660c370c070bd80ba90b790b4a0b1a0ac40a6e0a3f0a1009e1098b0935090608d708a80879084a081a07c4076e071806e906ba068b063505df0589055a052b04fc04cd049e046f0440041103e203b303840355032602d0027a022401f501c601970168011200e300b4008500560000) else (0x7883b41ca0cdfd07883b41cbfa0ed07582b7c41da0eb056f883b41d60cdfd07883b41d7f40ee07603ac1940aa0357883a41920a9f907883a4153f20f10748327c41d20e5054f883a41ca0c9f907883a41cbe20e907382a7e41e20e9073fa03b01d00e506202900c90007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083701b00d00500182020ff070837ff81c00df06d035819c05ee006f83681ac0ce04f017bf81c00df06d035813c05efe06f83681ac0ce04f017bfc1be0cf04fff83841be09fe106f833c13ffe0e106f833fc41c20d1048f88344192091f10708344193e20d10668247c41c20d1066e88334192091f10688334193e20d10678247841a20cf048f883841a20cfd10678324123e20d10678327841a20cf064e8833c19a091f1068833c19bc20d10678337b81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013b7c19e0cb063f883b41a20cdec06e034019a0ca0620133701a00cd065031011804cec06e03341940c40460133b01b80d0066831011804ceb067832c1179e0cd065822fac19e0cd065f403601a00c90630310091b00d006483181880880247403601a00c90620220091d20c906382279c19e0c7043e7832418e087,0xef70ec80e990e6a0e3b0e0c0ddd0d870d580d290cfa0ccb0c9c0c6d0c3e0c0f0bb90b620b0c0ab50a5e0a2e09d80982092c08d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559052a04d4047e042803d203a30374031e02c80272021c01ed01be018f013900e3008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x27c03f3601b9700bc880463c01f1a00d89004c041fc0fc07c03c01c00808083f01f00f007003001010107883841830107c83c41830107e83c41830107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fb07b837e000fd07d03d01d80dc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f2020ff07e83effc1f60eb05dff83f41f60bbff07e83ec1d70007c83d81e80d805c01e2000f907a03a01b00b803c7f83dc1ce0b7f907b839c16ffe0f907b82dffc1f20f7073c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1e20d105881c6020f105881c6020f106881c7c41d20b1038f883a41a20718083c41d2071f107682c40e3e20ed06881c6020f107681c7c41da0e9038f883bc1d20718083fc1e20efff07883bc19ff80f007683a81c80ac0367e03b41d40e406602b00d9fa0f107682b7f41e20ed066f883b41ca0ad,0xdea0dd50dc00dab0d960d810d6c0d570d000ca90c790c490c190be90bb90b890b590b290af90ac90a990a690a390a0909b2095b090408ad087e082707d1077a074a071b06ec06bd0666060f05e005b10582055304fc04a5044f03f803a103720342031202e302b402840255022601f601c701980168013900e3008d005e002f0000) else (0x1548a7f050228015500a56207a7c52b81810c006a54205fe06a81fbf01aa07cf806a81e3540e7e00d50387003540c1aa0ce0276a8330099aa0c80246a8300081aa0ba01d6a82d806daa0ae0176a82b0059aa0a80146a828f54047aa09e00f6a8240021e20c105981c4082033f106082940e2041012fc0383f40d90697801b20d27d41e9f10787c40e1c1060704081b30596cc065a5052694049fe07ffd03efd81efe40f3ee077ef037f681b7a40d3c2061d1028e7813f3409b9604bc9024e3811ef407b7603bb901cdb80debc05f5a02dab015d480a69c04f42021,0x6d506bd06990674065c0638062005fe05dc05ba05a505830561053f051d04fb04d904b7049504730451042f041a040503e303c10378032f031902f602d302bd02a70291027b0265024f02390223020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 10 then (0x15806c0172c01e00bac01e00bd803c0172c01a00bac01a00bd8034017e00d005c7013801e700b801e7007801e3802400f3802400f7004801e2c0170e007b003f563a1f4239689afa11cbe6a07501ab971c644cfcb0e2e267e587199981cc066e30703132f16381cc80e4032704378f02377ef036d896e5a06d016b6d1b144af2b03580adb18d67b10d63ac8d3fac0d3ba78d17a70d13a28cefa20ceb980c9b978c97930c73928c6f8e0c4b8d8c47890c1e2358d0168034c1c5fbbf45e7bcc5d3ba45bd111c440a20115bc2d4da82c988761c04e0072c915f44330c02600315a0aab598aa7550a7e20baa8541,0x75d073d071c06fc06dd06bc069c067d065f063e061e05fe05dd05bd059e058905740563054b0526050e04ea04c504a004880464043f0427040303eb03d303ae038a036503410329031102f902e102c902b1029902810269025102390221020901f101cc01a8019001780160013b011700ff00da00b60091006d0055003d00180000) else (0x1d20e7053f4839c18fee0e9073f6839414bd20e5052f5839fac1cbce0e5f506aea8317741abb20d5db06aeb8357a81b40cc0658228095cc0d6064031c10c046e606b033818e0860236b02d813c09804b805b5416baa085d504eea82672c13608bab04d822f2c11a08bab046822e6c11a08bc7053821f1c12e087a704b821f1c11e087a7047821e9c11208797044821e3c1120878b043ef033809f4819c08fb40d2065eb035f3819f940cb6203901a80cc0640115b025806fd816c097740b601bf605d02ddd02d812fb815c02f5c08e017ee057023d902b805fb81640af640ae047a901c80b405602a7501a8096e807401be808403b0807401b64032009b202100cea8156580ac0172c03600b,0x85d083b081907f707d507b3079e07890774075f074a07350720070b06f606ad0664061b05d205bd05a80593057e055c053a051804f604d404b20490046e044c042a040803e603c403af038e036d034c03370322030d02c302a202810260023f021e01fd01dc01bb019a01790158011b00fa00d900b9009900780057004200210000))) else (if page < 13 then (if page < 12 then (0x36819c0cb055822b540cc06402b013c09600b9603941aa0ca054829411803001500440175fc1abd00e606a8338110086008802400f1007883841aa0d1018008002200e003f7035417c0b305802a411c02efa0700365dc0d505f02dc1600ad04700ba9c0ce03901b80bc054028013c09a049011003a9c0ce03901b80bc05a02a014009e02200d805c01c006a203100c805402601164806401a00b00500250114080848a015006801c00c49014806401a00b004a022d283040832803400c00520260120023401600af051028012208c00855429584b815c06e02f014009e03e01800bc04001ffe04f02000fe06e02f00f8076033015808003e00e8003f41e80ec06e02f2f81780bb059023411603a80030417c0b305802ac14e0a20500102f816c0a004f826813008e043007b6603b01bec706af7035417c0b0053023805d3901cbf01f60ea06d02e80f5fc0fb075036817407af807b83981ac0b603b7503981c80a2ba05b02d01660a2ba05a02cc1440328003e41e80f106c02e0153a501af7034019e0ca044821fb817c0b0057829810c0840175a82be8270130041010807fe81a507881c63c05e010007c034016007554295802800d7c0a004f826812c08ed605b026012e086eae273a20450218109b40ba04e026c115a00cd058028013e0910458043a11c17660bb05bfc0349d00d006783241880910438123a11c5c1d40e603f81c40dfd00d8068032418c0c4af051024411e084e84719075039b3b19873a197ebf15a6be159fec1d60cbfb07683afdc1ce0c7,0x11a2116611101085106d0ffd0f7f0f1c0ef90e960dfe0d4c0d020cab0c940c570c000bdd0b860b230a7c09d8098e093808ba084a0827080f07b907a20759071006c70698065c062005c905b3056a050704ae047e042703f503ac03700358032902ed028a0272024f023901d6017d013400f800c600ae0096007e0066004400220000) else (0x5001e20d5060024410e08001f00ec041fc0f006a83001740a604b01b80c203e017809c04000fbf03f81e20d505682000dc03e01dff03c41aa0c005d02b011a08a04001b807c02a014809c019aa0cf05802b414008e046021802000880035417007f03b80de7412e05d02b80f406e01f00f0076030017802f540bff40d904041c3dc0d505f02bc15a0a60474d42660b803c010007f038814009a0490186a80bc02200f8003d81d00d503c7703a81bc0d5063023811404eddc0d5d283540cbcb8e060e607201e40e2069012c041fe0e406f035419e0be05d82d811c087ee07503901bc0d5067823810ff00f707703781aa0cf05b0238115aa0cf04f823ed403540c2021008ff83bc1c80cf0514001f20ee07203781aa0be05981fbfc1bc0d506783040c0041d506000fc03f0106a830004001f00c805ffc1c80de06a83401920c7047013b4a0e506af08354122035c440d5ff07883781aa0c1050024409dfe0de06a8304122060d5018e802c01520a004f824410e010c1058027c12208c044021c0210007f830416e0b00548280081aa0d0058028010e0480087f83ec1f20f707203541677804001e40ec0680308124071a505682a6d403540c202100fcf02180bc04601b80bc04001f007002000ffe0f107383541820b7054827b801aa0ce060828412208003701700a004d024803b681980cb055ea833c12208fee07583a41aa0d00678324122089f106a82b412204cf106a830415a07cff07883bc1c80a2ec06a834015a0910267883841aa0c1048ea82e813c09bd505782a011e089d505f02e814009f0470228113dc0e806082f816e0b005782a411e0840147883941aa0ad054f8835415209102477035417c0b305802b411c02ed9835406b6a01aa0410108047b81aa0be05982c01520a501800b8023aa0ab052824011a08a,0x14d3145513a41333127511f811ae1116110110d1107b0fef0fc00f830f200f080ee50e7f0df40d910d210cf20cb30c770c060bb00b810b2a0aba0a970a680a5009ed09a4098f092c08c90865080f07b90755073206f30669060605620533050404940458041c03e00397035b032c02f0028d020301c7018b0128010500c600490000)) else (if page < 14 then (0x1e00d506701b80ce050014803b5404201f008c401e20e9073835412007102800a403e00e88035418c0ac0540240110050007002f5415e09f047dc01aa071036019c0a004f014f8835419408c0388133c41aa0ca0568230099aa0b105782b00e2029003c001d00d502080e4053ec0e806a82e00f1aa0c005b826812008e0456a82c415e0ac048f883b01aa0ca0488133541340960470104042011d983c41dc0d5058029411c0710176a813c05e00f8003c41aa0ce0488147a01cc0d506803381220489a84cc10007803841aa0d006782440cf0007883b81d80d506802b0122070b884001e00d503701b69c0eb06a834419a0cb037019c0a1f00bf04001fa0ec07583540dd4e08003c01d40d503701b6e010007803540dc0688003d81aa071034819f5419e0af047ecc2800d506001fc070020d506782440f2071034da80b003801aa0790280083f41f40f007003540f206e02800f4041b306a83000fe07a03700e0041d80d506802b012004c8003f41aa0cd06082b754103e20d506082c414be20ea07483241451006a814009202d010004401daa0ac0540297b01d00e506a8293c41da0e6056828a000f1077035419e0700085a80880354120050026808001dc6425c0d503700f807602f0076a82fe000f606a82e00f1aa0c102080f4077a50a0035418008001f00ec0417e07f03c01aa08003b80f806ffc0d506002d807a0399a84cc17e07f035410007703880f806f0007d035417807ca003fc1f40d506002f010003e01b80835405e01f007ea833c14009f0488182fc0fe07d03841aa0bc04001b807c037a083f81f40e606a82f015c08001f00dc067fc0fa07383541800bc05b02b813e03e01d5041fc0d5057020007c03701980abd81e20e706a82e008203901bea83000c2021d503f81bc05f7e07f03d81aa0b804001b807c03b,0x14e51482145313c8134a131b12b7126e122511cf1185114910f310b7106e10180fa70f780f2e0ed80e590de80d9e0d2d0cc90c720c280bde0baf0b580b0f0ab60a3909d5098c0942092d08f108b50851082207e607aa075306ed06870672063505f90595053104e80469042c03ae037f033602b8022d01a3013200cf00a000710000) else (0x1e80e506a82b00f60640174041aa0ac04780ba020d5056021c05d0106a813005d0006a81ec05daa0b0045813005daa0ad05302400a002ed506802c014e08c04381b80d805002480e005d0007d03d81dc0d503f6a82c414a02ea7035419c06e02b814009a00eef06a80ba000fa07603540f9d00d5068033815e0a8048023c0dc050026c001d00e506a83381600ad053829412006e026f603a81aa0d00670133e210006a83380a3c80d50176a813c02200fe806a8318110048,0x5bd0567052a04ed04bd048d045104080371032702f802940272023501ab011300ca008d006b003c0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<916 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3358 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x10002000200000000010000000000008000010000000000000400000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3359 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3359 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3359 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3359 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3359 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3359 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3359 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3359 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3359 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3359 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3359 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3359 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3359 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3359 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 20, refAt (896+i.val)<3359 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<916) : refAt i<3359 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3359, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<916) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3359, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<916
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd82348033608a200cd809f80336019a020580df80816044a020e8002c01bc000b04570002c1c14000b06470002c1664000b043f0002c0644000b04550002c1564000b05a30002c116c000b06a50002c1c44000b05e50002c11d4000b05f90002c1624000b04870002c1204000b047b0002c11dc000b06ef0002c0a5c000b054d0002c101c000b05c90002c100c000b06b10002c1164000b019f0002c0e84000b04410002c15cc000b052d0002c15bc000b04430002c15b4000b056b0002c1554000b042f0002c0df4000b03c30002c0d84000b04130002c0e6c000b06b50002c118c000b013d0002c0014040b02350102c081404db043b0136c17c404db04390136c174404db04010136c094404db03f901264094608b20251831e80946089e025180088094600da0251803880062040b04130102c115c040b04590102c18f4040b00990102c0ba4040b005d0102c0944040b00730102c113c040b00110036401be0e0a006f8323801be0b32006f821f801be08b2006f80cf801be08aa006f82ac801be0b46006f81d0801be0e3e006f8388801be0882006f82b9801be0ae2006f8296801be08b6006f835c801be0d4a006f8331801be098a006f8265801be0c7a006f8236801be0b8e006f82d2801be09ba006f82b7801be0ada006f82b5801be0ace006f82b2801be0aaa006f81b5801be0536006f82f9801be0b92006f814b801be0872006f8138801be080e006f8144801be0a9a006f82a8801be088a006f822e801be0b4e006f822f801be0876006f821e801be0156006f805c801be040a006f82ca801be04f2006f8237801be0126006f82af801be0e2e006f82e2801be085e006f81be801be0786006f81b0801be05d2006f8136801be04f6006f8037815e601d605798071815e60dc6057981278113a0abf042902e0409e6074202798382809e60c8e027982cc809e60882027982b7809e60ad20279815f816e2040b045b0102c09c4040b045d0102c117c040b00b90102c1164040b00ab0102c1c14040b06470102c1664040b04410102c0a6c040b036b0102c10fc040b019f0102c1c7c040b05730102c1ae4040b06710102c18f4040b04550102c159c040b055b0102c155c040b02790102c1abc040b03950102c0df4040b04710102c1714040b02dd0102c08140abf006d02afc00440abf044f02afc182c0abf05db02afc185c0abf013d02afc10040abf046902afc05740abf01ff02afc082402d1020582388081608ba020581d0808160e3e02058388808160e0a02058323808160b3202058220808160ae20205835c808160d4a020582b7808160ad6020582b4808160aca020581028157e042e055f80ff8157e02ba055f82348157e06b2055f83478157e05da055f82188157e07a2055f82dc8157e085205c0813cc116c04f30705013cc191c04f30599013cc110404f3029b013cc0dac04f30459013cc0e8404f30711013cc10fc04f30571013cc1ae404f3063d013cc15bc04f30569013cc159404f30579013cc09b404f3027b013cc09e40abf03ad02afc01bc0abf05b902afc107c0abf01c502afc11bc0abf01bf02afc063c0abf046302afc1c040abf032f02afc10540abd03a1838880e860e0a03a1832380e860b3203a1822080e86087e03a182b980e860ae203a1829680e8608b603a1835c80e860d4a03a1833880e860cc603a1826280e86099603a1831e80e8608da03a182e380e860b4a03a1826e80e8608aa03a182b780e860ada03a182ac80e86073203a181c980e86074205b38390816ce06c205b382fb816ce08b205b38358816ce0e4605b38392816ce033e05b38136816ce0b4605b382d98184e052e061383708184e0512061381388184e080e061382228184e08be0613822e8184e08760613821e8184e01560613805c8184e07d6061381f18184e00de061382378184e08e60613810b8184e0b2a061380ed808320bef056f02fbc1c140bef052d02fbc15b40bef064702fbc16640bef044102fbc10fc0bef039302fbc0e640bef036102fbc1c840bef03a102fbc0e7c0bef071102fbc15cc0bef057102fbc116c0bef06a502fbc198c0bef04c502fbc132c0bef046d02fbc171c0bef05a502fbc13740bef044302fbc11540bef060d02fbc115c0bef05f70309c17240c2702970309c1b840c2705ef0309c100c0c27028f0309c11140c27066f0309c11740c2702770309c10ec0c27043d0309c11a40c2705490309c14fc0c27008f0309c18740c2703e30309c04fc0c2707010309c066c0c2704730309c16540e3105f78382817de0c8e05f782cc817de088205f78306817de08ae05f782b7817de0a5a05f782b6817de087e05f781c9817de073205f781b0817de04de05f78390817de073e05f782b8817de08b605f7831e817de0ab205f782f2817de08ea05f782fc817de0b1205f78243817de090205f7823d817de08aa05f781fb817de0b2205f78364817de0dee05f78309817de089e05f78228817de028605f7837e817de0e3605f78386817de080605f782a0817de036205f7823b817de0bee072782ee81c9e00c2001a838fc1c140e3f0647038fc16640e3f0441038fc10fc0e3f0571038fc14b40e3f045b038fc18f40e3f0559038fc17940e3f0475038fc17e40e3f0589038fc121c0e3f0481038fc11ec0e3f0455038fc15bc0e3f056d038fc1c7c0e4f039f0393c0e640e4f03930393c0d840e4f07210393c1c9c0e53060d0394c09bc0e5304570394c1ca40e5703f70395c16440e5706c90395c1bdc0e5706130395c113c0e5704510395c050c0e5706fd0395c1c6c0e57070d0395c100c0e5705410395c06c40e5704770395c17dc0e5705dd0395c018400350729839381ca60ade0729838281ca60a5a072982b681ca60c8e072982cc81ca608820729821f81ca60e3e072981c981ca60732072981b081ca607420729838881ca608b60729835281ca6052e0729837081ca605060729822281ca608be0729821e81ca60c3a072981f181ca603e204728393c15bc0e4f07050393c14b40e4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7050000c191c000305990000c10fc0003006f0000c115c000306ef0000c0a5c000302890000c117c000304070000c15c4000305c90000c100c000302770000c11640003019f0000c0e840003071f0000c1104000305730000c1ae4000306710000c159c0003055b0000c155c000301910000c0014000304710000c1714000300b10000c0b74000300cd0000c11cc000307170000c0f34000302ad0000c0bf4000304010000c04440003000100a1c185c0287046900a1c0574028701ff00a1c082402d10001822780006000202508088c0e84022307050088c191c022305990088c10fc0223013f0088c1c1c0223034702344033608b200cd823880336016200cd822d803360e0a00cd8323803360b3200cd821f803360dde00cd80cf80336074200cd838f803360ae600cd82b8803360d7200cd8352803360ce200cd833180336098a00cd8265803360c7a00cd8236803360b8e00cd82d28033609ba00cd8218803360b2a00cd80668044605ea0111805e80446041e0111810b80446044a011181148044600da011180df80446022201fe8066c1c14019b06470066c1664019b043f0066c1164019b019f0066c1004019b00cd00a1c113c028701430102c000404a100cd8382803360ae200cd833180336098a00cd8265803360c8e00cd82cc80336087e00cd8236803360b8e00cd82d28033609ba00cd82b9803360b2a00cd8218803360e3e00cd8220803360d7200cd8338803360c7a00cd830b8033604c6) (ReplayFast.packedGroup 1 0x304550000c1564000305a30000c116c000306a50000c1c44000305e50000c11d4000305f90000c1624000304870000c12040003047b0000c11dc0003))))
def a0 : List (Nat × Nat) := [(0,0x6a830415808e04301e409a02e), (55,0x3541580a9047021809a02e), (464,0x4041aa02e), (687,0xf807b83981ac0b6), (911,0x3540f602e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82338003e0e0e000f82288003e0dfa000f800780046072a001181c88004606fe001182328004600220071800e801c6023a00718037801c60bda0071808c801c608c60071820a80c2a00df06470037c166400df043f0037c15cc00df05710037c198c00df04c50037c132c00df046d0037c171c00df05a50037c137400df01a50037c068400df04cf0037c135c00df04db02694003e08aa000f82ac8003e08b6000f80028003e0002000f82c88003e089e000f837b8003e08a2000f837e8003e0e0a000f83238003e0b32000f81d08003e0d92000f83838003e08ce000f81fb8003e08b2000f82208003e087e000f82b98003e0ae2000f83388003e0cc6000f82628003e0996000f82368003e0b8e000f82d28003e09ba000f82298003e0a0a000f8007801be0736006f835a801be06d6006f8384801be08c6006f822b801be033e006f8359801be023a006f80e0801be0bda006f837a801be0342006f8267801be09ae006f826d8134a001f04550007c1564001f045b0007c0014001f00010007c1644001f044f0007c1bdc001f04510007c1bf4001f07050007c191c001f05990007c0e84001f06c90007c1c1c001f03f70007c1164001f07110007c1a94001f06710007c18f4001f05e50007c11d4001f05f90007c1624001f04870007c1204001f047b0007c1abc001f06b10007c1014001f06030007c10e4001f04450007c10ec001f043d0007c183c001f045d0007c0304001f000f0037c168c00df04770037c1c7400df00250037c004400df00390037c00f40039000f83588003e08aa000f82ac8003e08b6000f80028003e0002000f82c88003e089e000f837b8003e08a2000f837e8003e0e0a000f83238003e0b32000f81d08003e0d92000f83838003e07ee000f822c8003e0e22000f83528003e0c7a000f82fc8003e0b12000f82438003e0bca000f823a8003e0ace000f82708003e0a72000f829d8003e0a86000f82a08003e0b56000f83808003e0532000f83598003e080e000f83008003e0bfe000f8038817ea000b07050002c191c000b05990002c1104000b043f0002c14b4000b056f0002c15b4000b03970002c0e74000b071501b040006000200058388800160e0a00058323800160b320005822080016087e000582968001608b600058352800160ade000582b6800160b9200058139800160d62000580028003e072a000f81cd80d82000b00050007c0004001f07110007c1a94001f05c90007c1524001f05670007c106c001f045b0007c0a5c001f06250007c01bc001f02730007c115c001f053f0007c14e4001f05570007c1564001f05e50007c11d4001f05f90007c1624001f04870007c1384001f05ab0007c1164001f000f0066c08fc019b07050066c191c019b05990066c10fc019b019f0066c15cc019b05710066c19c4019b06630066c1314019b04cb0066c11b4019b05c70066c1694019b04dd0066c02f4019b04670066c042c019b00cd0070c0fe401c307030070c1be401c301c10070c047401c306f50070c046c01c304cf0070c068401c304d30070c136c09ad00cd81268113a017b041d0192401be0742006f8388801be0e0a006f8323801be0b32006f821f801be083e006f8095801be064a07068002c0004000b05390002c1164000b03a10002c1c44000b07050002c191c000b05990002c1104000b043f0002c15cc000b05710002c14b4000b045b0002c1ae4000b06a50002c19c4000b063d0002c1154000b056f0002c15b4000b056b0002c159c000b05650002c156c000b05550002c1194000b037f0002c001400df05c90037c0a5c00df02730037c152400df053f0037c09d400df04070037c115c00df06b10037c117400df028b0037c0d8400df03670037c0e6c00df06b50037c11bc00df055f0037c1c2400df06bd0037c0c4c00df04630037c025400df041d0037c0fe400df03f50037c0b0c00df06650037c092400df04010037c01bc017b0617005ec098c017b0469005ec0d44017b0145005ec054c017b0431005ec0f44017b0167005ec0ef4017b02cb005ec05e4017b0471005ec0be4017b019d005ec02d400d9006f81d0801be0e3e006f8388801be0e0a006f8323801be0b32006f821f801be0ae6006f82b8801be0cc6006f8262801be0996006f8236801be0b8e006f82d2801be09ba006f82b7801be0886006f821e801be0be2006f821c801be059e006f838b801be0b2a06be8002c1c14000b06470002c1664000b04410002c1194000b037f0002c10fc000b045b0002c0e8c000b06e7035e400060e0a00018323800060b320001822080006087e000182968000608aa000182b7800060ada000182ac800060b46000180008001608ca0005838e8001606fe000581ce800160e2a03608000c1564000305e50000c11d4000305f90000c1624000304870000c12040003047b0000c11dc000304550000c168c000304590000c0e840003071f0000c1c44000307050000c191c000305990000c11040003043f0000c15cc000305710000c116c000306a50000c15bc000304430000c15ac000305670000c156c000305570000c01bc000304570000c1bbc000305c90000c0a5c000304030000c09dc000302890000c117c000300010002c10f4000b04610002c17c4000b00ab0002c10e4000b02df0002c0ac4000b02a70002c1a8c000b00990002c0014017b0717005ec1714017b037d02ea4001608c200058323800160b320005821f800160ae6000582b8800160d720005833180016098a00058265800160c7a00058236800160b8e000582d28001609ba00058218800160b2a0005805e800160d020005810e80382000307050000c15c40003006f0000c1c44000306a50000c116c000305590000c1794000304750000c17e4000305890000c121c000304810000c11ec000304770000c191c000305990000c10fc000304570000c1bbc000305c90000c100c000304550000c09dc000303a10000c11040003056f0000c15a4000300010002c11bc000b03670002c0af4076d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1181fc800460b22001181a280046068600118336800460bde0011814b800460dc2001182348004608c6001182018004604ee0011829f80046050a0011814780046051a0011822280046049e0011823e800460baa0011821e8004604c6001182388004608a2001180ae80046002e06268007c1c14001f06470007c1664001f04410007c0004001f03810007c1abc001f04670007c01bc001f03a10007c1c1c001f00050007c1c2c0e350001800280006074200018382800060c8e000182cc8000608820001821f8000608b600018338800060c7a000182368000608aa00018229800060ada000182b4800060ab2000182828000608b2000180008003e07ee000f82c88003e0d92000f837b8003e089e) (ReplayFast.packedGroup 2 0xf83828003e0c8e000f82cc8003e0882000f80008003e0702000f80028003e0742000f83888003e075a000f83578003e08ce000f80378003e0e0e000f83068003e087e000f82b88003e08b6000f835c8003e0d4a000f82ac8003e0bca000f823a8003e08f2000f82fc8003e0b12000f82438003e0906000f822a8003e0ade000f82b58003e001e))))
def a1 : List (Nat × Nat) := [(0,0x35415802e), (2,0x35416202e), (7,0xe806a833809a02e), (55,0x7283540de04f), (94,0x1dc0d0067832818c08e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5870004c155c001305550004c05bc001301770004c0174001303f30004c002400330249000cc122400330263000cc122c00330451000cc123c00330693000cc12340033002900054005e08d2001781fc8005e08ae001780008005e0d72001783388005e0c7a001782b78005e0ad60017800b8006602ce001980bb8006602fa0019802e8006607e6001981248006605d200198131800660baa001982288006608e20019806180066016a00e2800bc0fe4002f0457000bc0004002f040b000bc1a94002f0663000bc1314002f04cb000bc18f4002f046d000bc171c002f05a5000bc1374002f0401000bc0354002f0043000bc0924002f0451000bc0fcc002f053d000bc096c002f034d000bc0174002f0473000bc0214002f0595003e4003e08ae000f831e8003e0ad6000f82b48003e08c2000f804c8003e001e0017802e8005e01d2001780bb8005e0022001782008005e0d0a001781ac811a2002304550008c114c002304930008c172c002304bb0008c12dc002304b30008c12bc0023058d0008c12ac002304a70008c128c0023055b0008c15bc002304430008c10f4002305f10008c181c0023049d0008c127c0023049b0008c1264002304970008c1254002304910008c15ac002305690008c1b1c002306c30008c11cc002304210008c0d1c06bd000f822a8003e08a6000f82498003e0b96000f825d8003e096e000f82598003e095e000f82c68003e0956000f82538003e0946000f82ad8003e0ade000f82218003e087a000f82f88003e0c0e000f824e8003e093e000f824d8003e0932000f824b8003e092a000f82488003e08c2000f804c8003e07f2000f822c8003e0d72000f831e8003e0ab2000f82f28003e08ea000f823c8003e08fe000f82428003e0b0e000f82b58003e0ad2000f82b38003e0aae000f82aa8003e07e6000f80048003e0492000f82448003e0802000f82458003e091e000f82468003e0166000f806d8003e01d6000f80be8003e00da000f83618003e033a000f82108003e06be000f81a38003e08e2000f83878003e0baa000f816b8003e085a05c28002c115c000b05590002c1794000b04750002c11e4000b05f90002c1624000b04870002c120c000b047d0002c0004000b063d0002c114c000b05050002c1024000b061f0002c113c000b06690002c0524000b00070002c007c000b00230002c0184000b01c10002c0014001f000f0008c17740023005d0008c02640023009b0008c025c002304610008c1784002302d90008c013c0023045f0008c178c002300670008c00ac0015000f80008003e089e000f83348003e0ab2000f82f28003e08ea000f823c8003e0bf2000f82c48003e090e000f82418003e08fa000f835c8003e0cc6000f82628003e0996000f831e8003e08da000f82e38003e0b4a000f826e8003e00aa000f80288003e099e000f822e8003e09a6000f826d8003e09ae000f80d18003e00d2000f80df8003e0016000f80ca8003e07fa000f830e81ba2000b04570002c0004000b06b90002c198c000b04c50002c132c000b063d0002c11b4000b05c70002c1694000b04dd0002c15bc000b056b0002c1754000b04710002c0014001f005d0007c0154001f04cf0007c134c001f04db0007c135c001f01950007c068c037d0005835280016081e0005804c8001605f204608000c1ae4000306a50000c18f4000304550000c15b40003056b0000c159c000305570000c116c000307050000c15c4000305730000c191c000305990000c10fc000304410000c1c44000303a10000c0014000300010007c1834001f03810007c115c001f000f0008c1b240023066d0008c1824002305ef0008c0a5c002304030008c10e40023045d0008c09dc002302850008c0a0c002304450008c15140023045f0008c16840023043b0008c10f4002300b90008c1a840023008f0008c0044002f0465000bc187c002f0329000bc113c002f03ad000bc0c4c002f06e3000bc1ad4002f03f5000bc038c002f0463000bc0394002f0007000bc0524003100118382800460c8e001182cc8004608820011800080046000a00118352800460e220011822d80046001e00118364800460c120011821c80046088a0011821e800460c3a00118217800460bde0011822e800460c1a0011822b8004608760011804780046052e001181418004608be00118350800460cda001182b88004608060011822a8004604ee0011829f800460a920011820e8004607020011838f80046087e0011835c800460c7a001182b3800460836001180cd800460c4a0011819280046073600118199800460d5e001183808004608d200118137800460326001180ae8004600be00118101807fa001f07050007c191c001f05990007c1104001f00010007c1834001f04570007c0e04001f03a10007c10fc001f05730007c116c001f06710007c18f4001f046d0007c1154001f04530007c1564001f05050007c119c001f07070007c01bc001f000f0008c0e6c002306b50008c1c24002304630008c0044002f03f7000bc1644002f06f7000bc17b4002f044f000bc1144002f011d000bc001c002f06fd000d400460e0a001182b9800460c8e001182cc800460882001180008004607020011821f80046001e001181cd800460e12001181b38004608de001182118004608ce001180378004607420011838380046000a0011838f800460e22001182b88004608b60011835c800460d4a00118338800460c7a001182b3800460aca00118304800460bde0011814b8004608720011822e800460abe0011814180046088a0011822f8004608760011821e8004601720011830e80046085e001180cd800460b8a001180df800460e2e001181128004603b602108007c1c14001f06470007c1664001f03a10007c1c1c001f04410007c0004001f03810007c0014001f07110007c116c001f06a50007c1154001f05670007c1564001f06af0007c003c0023071d0008c187c002305a30008c1c6c002305410008c0a5c0023028f0008c17fc0de1) (ReplayFast.packedGroup 3 0x982ac800260bca0009823a8002608f2000982fc800260b12000982438002609060009823e8002600ca0009822a800260b4600098352800260b960009825d80026096e0009825980026095e000982c68002609560009825380026094600098229800260926000982b7800260886000982ad800260aaa0009800b800260876000982f8800260c0e0009824e80026093e0009824d8002609320009824b80026092a000982488002600120019836180066080200198316800660492001981798006608a200198161800660b3606108004c0fe4001304570004c1564001305e50004c11d4001304790004c17e4001305890004c121c001304830004c11f4001300010004c18f40013047f0004c12140013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46f0004c1ae4001306a50004c19c40013056f0004c110c0013000f0004c185c001304690004c054c00130009000bc103c002f0095000bc0264002f02f3000bc1174002f043b000bc1004002f0263000bc17c4002f0167000bc1144002f059b000bc05bc002f0693000bc117c002f002f00054002608de000982348002602a6000981fc800260002) (ReplayFast.packedGroup 1 0x4c0004001305590004c1794001304750004c11e4001305f90004c1624001304870004c120c0013047d0004c1164001300650004c115c0013))))
def a2 : List (Nat × Nat) := [(0,0x1aa02e), (2,0x8003c41d80ea07303541600ad054029011c08a03c81c40d0064026012809200c), (4,0x2000f807883b01d40e606a834019e0b005602a012208e04501c40d0050025012404c00c), (7,0x8003b01d40d5068033c1800b005602a012208e03c81c40d005002480a804c00c), (8,0x58028010006a834019e0c003c8140070020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750004c11e4001305f90004c1624001304870004c120c0013030f0004c11f4001305a30004c0c4c001303f50004c0e640013039d0004c108c001300010004c1ae4001306a50004c19c40013063d0004c172c001304bb0004c12dc001304b30004c12bc0013058d0004c12ac001304a70004c128c0013047f0004c1214001305870004c114c001304930004c15bc001304430004c156c001305570004c1554001300090005c10f4001704610005c17c4001700990005c181c001702c10005c12740017049f0005c126c001704990005c125c001704950005c12440017000b0007c187c001f04590007c0194001f000f0008c01440023045d0008c0adc002302550008c0fec002304510008c1a4c0023064d0008c16c4002300dd0008c039c0071000b822a8002e08a6000b82498002e0b96000b825d8002e096e000b82598002e095e000b82c68002e0956000b82538002e0946000b82ad8002e0ade000b82218002e087a000b82f88002e0c0e000b824e8002e093e000b824d8002e0932000b824b8002e092a000b82488002e08c2000b804c8002e0002000b831e8002e089e000b83348002e000e000b83028002e003e000b80728002e02e200108004c1194001303290004c15b40013056b0004c0e44001303190004c0c34001304550004c0014001305bf0004c0d94001304570004c15fc0013057b0004c0d8c0013052f0004c0e3c001305590004c0c3c001305a30004c196c0013031d0004c1794001304750004c11e4001305f90004c1624001304870004c120c0013047d0004c1ad4001303990004c0e74001304230004c00040013040b0004c19c40013063d0004c15a4001300090005c1084001703590005c0984001706170005c0d1c001704010005c1144001704730005c1a4c001706fb0005c1a0c001700d30005c00f4001700810005c01e4001704ff001d4002608de0009822b8002608aa000982ac800260b46000982708002608c6000982b6800260ad600098232800260626000981fa8002600020009835c800260d4a00098338800260c7a000982ad800260aaa000982348002602a6000980048002e0c3e000b82278002e0cd2000b80038002e003e000b81198002e02e2000b81158002e02ce000b82008002e0dfa000b80248002e08a2000b81798002e04aa000b820780b0a001304630004c11bc001304690004c054c001304550004c1564001305a30004c13840013056d0004c15ac001304650004c0c4c001300010004c1ae4001306710004c15bc001304430004c1594001305550004c1af4001300090005c1004001702470005c098c001701670005c08ac001704510005c05d4001703fb0005c1a4c0017055d0005c16b4001700390005c00cc001700c30005c117c0017043b0005c166c0be10009835e8002607f200098000800260ab2000982f28002608ea0009823c800260bf2000982c480026090e000982418002608fa0009822c8002600ca000982378002608ae000982b6800260ad600098232800260626000981fa8002606320009820c80026081600098352800260c7a000982ad800260aaa000981248002607e6000980048002e081a000b80288002e012a000b81618002e00ba000b81798002e05fa000b80398002e010a000b805f8002e0826000b80368002e035e007c8004c1154001305590004c168c0013053d0004c0fcc001300010004c1794001304750004c11e4001305f90004c1624001304870004c120c0013047d0004c1164001300650004c118c001301530004c115c001306b90004c1a940013063d0004c11b40013056f0004c15b40013056b0004c14140013045d0004c0adc0013040f0004c0024001702e70005c1754001704710005c0674001700b50005c01b4001700730005c0414001701c50005c07ac0017005b0005c03fc001701010005c06fc001706310005c0134001705e90005c146c001706830005c078403bd00098000800260ab2000982f28002608ea0009823c800260bf2000982c480026090e000982418002608fa0009822c8002600ca00098352800260ade00098221800260ad6000982ad800260aae0009821d8002605ea000982f8800260826000982cd8002608be000983088002605ba0009822880026085e000981e3800260d26000980178002601920009821680026014e000980548002a000b04550002c1194000b03290002c15b4000b056b0002c0e44000b03190002c0c34000b06b50002c118c000b05590002c1794000b04750002c11e4000b05f90002c1624000b04870002c120c000b030f0002c11f4000b03130002c0fd4000b04190002c0e64000b039d0002c108c000b00010002c1ae4000b06a50002c19c4000b06630002c1314000b04cb0002c18f4000b046d0002c171c000b05a50002c1374000b052d0002c15c4000b03670002c15dc000b036b0002c11bc000b04570002c0014001304590004c1af4001300650004c002400330055000cc133c003304d3000cc136c003304d7000cc0664003301a3000cc005c00330421000cc051400330153000cc06fc003301c5000cc073c0033006d000cc059c00330413000cc100400330685000cc035c05e9001780008005e00a20017822e8005e0ab2001782f28005e08ea0017823c8005e0bf2001782c48005e090e001782418005e08fa0017822c8005e00ca001781fa8005e0d72001782b78005e0886001782b58005e0ad2001782348005e06b2001781af8005e04ca0017830b8005e068e001782288005e087a001782308005e0186001782f88005e0b3606788004c0004001305590004c1794001304750004c11e4001305f90004c1624001304870004c120c0013047d0004c1164001300650004c115c0013046f0004c102c0013063d0004c15bc001304430004c15ac001305690004c0024002f01b3000bc0514002f0469000bc0d64002f035f000bc0994002f0617000bc0d1c002f0401000bc1144002f043d000bc1184002f0473000bc030c002f05f1000bc0264002f06c7000bc03b400f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5835c800160c7a0005822a800160ada000582b5800160ad2000582ac800160722000581c78001607320005818c8001606260005818680016061e0005835a800160b460005823180016000a0009832d800260b7e000981b28002606c60009822b8002608de000980048002e0366000b80a28002e0292000b82348002e089e000b81ac8002e04c2000b830f8002e0c2e000b800b8002e0802000b82288002e08c2000b83498002e0c9a000b804c8002e01ba000b8076801da001304650004c0ca40013056d0004c15ac001303910004c0c640013030d0004c1154001300050004c16fc001303630004c11bc001303650004c115c0013057f0004c15ec001306b50004c118c001305590004c17940013) (ReplayFast.packedGroup 2 0x1f06230007c0004001f05590007c1794001f04750007c11e4001f05f90007c1624001f04870007c120c001f04070007c018c001f00650007c117c001f047d0007c095c001f023b0007c0c3c046d000b82b68002e0b2e04628004c11940013023b0004c0c3c0de50005823280016065200058000800160816))))
def a3 : List (Nat × Nat) := [(2,0x3c41d20d506782380e204c), (4,0x3c41aa0cf048822c0e204c), (5,0x3a01aa0d0067824410e048), (7,0x35419e0cd04f824405a02b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182cd8010604aa0041822380106088a0041812d8010604c6043c801fc10c4007f03ff001fc00a4007f0467001fc0004007f040b001fc1a94007f063d001fc15bc007f0443001fc01e4007f007f001fc109c007f0537001fc009c007f065b001fc007c007f03bf001fc166c007f0255001fc0f34007f0447001fc1114007f025b001fc10ec007f02f1021e4009e0002002783318009e098a002782658009e08da002782e38009e0b4a0027826e8009e0ae2002782b98009e0c8e002782678009e0b32002782698009e087e0027826d8009e034604d6800fc10c4003f06a5000fc1974003f065b000fc0efc07990015807680056005200158233800560ab2001582f28005608ea001582fc800560b12001582438005609c2001582d5800560a720015800080056081600158352800560c7a001582b7800560886001582b3800560aae0015822f800560b42001580138005600f20015833480056002a001f82278007e08a2001f800f800fe0046003f81a6800fe08ba003f812e800fe0b9a003f8131800fe088e003f821e81112003f0027000fc117c003f021d000fc1ae4003f0671000fc190c003f04a1000fc1294003f04a9000fc162c003f04ad000fc12c4003f04b5000fc12e4003f046d000fc171c003f05a5000fc1374003f059d000fc131c003f0567000fc1594003f0473000fc007c007f020d001fc083c007f045d001fc0774007f01f5001fc12f4007f04c1001fc130c097d0033812c800ce0a8e03208013c155c004f05670013c14e4004f05a10013c117c004f00ed0013c00a4004f04670013c1564004f05e50013c11d4004f05f90013c1624004f04870013c1384004f05ab0013c0004004f06a50013c15bc004f04430013c109c004f06830013c11cc004f00270019c0ffc006700230019c0d340067045d0019c0974006702590019c1734006705470019c111c006704450019c19940067031f0019c10ec0067043d0019c1614006702f101e6400a6000200298205800a60cc600298262800a60c7a00298236800a60b8e002982d2800a609ba0029826c800a60dbe0029803c800a600fe0029829b800a600de002980d5800a603520029821f800a60b3200298330800a6099200298266800a609a20029826a800a609b600298267800a60aea04d68013c03b4004f00e70013c0004004f040b0013c19c4004f063d0013c172c004f04bb0013c12dc004f04b30013c12bc004f058d0013c12ac004f04a70013c128c004f04550013c114c004f04930013c15bc004f04430013c156c004f04510013c1a4c004f002f0013c01e4004f007f0013c00ec004f00370013c14dc004f04010013c1bf4004f00270014c113c005300290019c00ac006703470019c11a4006700430019c18b40067043b0019c1244006705f10019c1254006706070019c125c0067049d0019c12640067049f024d400ae0002002b8338800ae0ad6002b82b4800ae0ace002b82b2800ae08ce002b81a9800ae0352002b8210800ae06ae002b8235800ae068a03588014c1bf40053044f0014c00040053046d0014c114c005305050014c00a4005704670015c06ac005701a90015c10fc005705990015c16dc005706610015c14ac005701850015c178c0057003f0015c01040057063f0230400a60dfa00298227800a6080200298000800a60ade00298221800a608da00298229800a60a0a0029820e800a60052002b8342800ae0086002b8020800ae0c82002b821d800ae0882002b8235800ae0be2002b82cc800ae0346002b8303800ae0cc2002b82f1800ae030a052a8014c15ac005305690014c11a40053033501ae4008e07fe0023812a8008e069a0258800fc1034003f0557000fc159c003f0539000fc1684003f045f000fc1564003f05e5000fc11d4003f05f9000fc1624003f0487000fc1384003f05ab000fc0874003f00ed000fc0004003f040b000fc1ae4003f06a5000fc19c4003f0643000fc1284003f04a5000fc12a4003f058b000fc12b4003f04b1000fc12d4003f04b9000fc18f4003f046d000fc171c003f05a5000fc1374003f059d000fc131c003f0455000fc1594003f055b000fc11cc003f0683000fc01e4003f007d000fc0834003f020f000fc19a4003f0015000fc100c003f0429000fc10b4003f01f1000fc07d4003f044f000fc1144003f0471000fc1304003f0255000fc130c003f05a9000fc0964003f02b5000fc12fc003f0401000fc098c003f0261000fc16ec003f04bd000fc11a4003f009f000fc0764003f067d000fc11bc003f067b000fc0f9c003f02df034b400660002001982b78006608860019821e800660be200198008800660cd200198227800660cae001981ff8006608120019821c8006608c200198205800660d7200198352800660c7a001982ac800660bca0019823a800660bf2001982c480066090e001982408006608f60019822a800660ad6001982b3800660ab6001982ab80066001e0019803e8006609d60019823b800660b560019829c8006609f20019827880066002e0019822f800660b42001982de8006601560019812a8006601be0019816f8006604b2001980758006601de001981a68006600da001980538006608e60019821280066085a001980f880066078a0470800bc100c002f032b000bc106c002f0657000bc15bc002f0443000bc10f4002f05f1000bc10e4002f0437000bc1184002f0001000bc102c002f06b9000bc18f4002f059b000bc1174002f0051000bc021c002f0457000bc0374002f022d000bc1a24002f034d000bc005c00330647000cc16640033043f000cc110400330005000cc0e2c0033037f000cc0a8c00330457000cc156c00330555000cc0a04003303ad000cc0f6c0589001782188005e0a72001783528005e08aa0017832e8005e0ca6001783288005e0cb203ca8008c00040023040b0008c18f4002305f90008c1624002304870008c1564002305e50008c11d4002300790008c01dc002300630008c01940023045f0008c16ac0023059b0008c015c08b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x437001fc115c007f036f001fc111c007f0445001fc1bac007f0667001fc10ec007f02ef021e4005e0052001782338005e00020017822a8005e007e001783348005e089e001780208005e002e004d82cc801360c8e004d83298007a002f0001000bc00fc002f0669000bc113c002f0041000bc1564002f05e5000bc11d4002f05f9000bc1624002f0487000bc1384002f05ab000bc13f4002f03ff000bc00a4002f0467000bc14e4002f040b000bc1a94002f063d000bc159c002f043f000bc1104002f0337000bc0e2c002f0321000bc0c8c002f001f000bc151c002f0573000bc096c002f0563000bc1004002f0263000bc005c009b007d0026c069c004d004181ff801060d4a004182b7801060886) (ReplayFast.packedGroup 2 0x2f0015000bc0874002f00ed000bc0004002f040b000bc1ae4002f0671000bc18f4002f056f000bc110c002f0017001fc11cc007f0683001fc01e4007f007d001fc0834007f0669001fc10a4007f044f001fc0104007f045d001fc076c007f0689001fc0144007f069d001fc11bc007f))))
def a4 : List (Nat × Nat) := [(8,0x6cc25c0d503700f805a00e), (10,0x5041aa0ba047021c07c02a), (11,0xa083781aa09f047021c07c02a), (12,0x25c0d5067833418009f03700f805a020), (15,0x1fe0ee07203781aa0cf05d82d811c087), (17,0x7f833c17c0b704f826811c087), (19,0x7283540de066), (20,0x12e06a813c07c02a), (21,0x7f837c1aa0ce050027812206f), (25,0x3b81bc0d006782f813e09a047021c09c01e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ad002fc12c400bf04b5002fc12e400bf046d002fc171c00bf05a5002fc137400bf059d002fc131c00bf0567002fc159400bf0167002fc05a400bf005f0030c0ca400c3032f0030c119400c304630030c055c00c3014d0030c130400c304bd0030c130c097d005f81c58017e07c6005f83528017e0862005f81e58017e00aa005f82348017e083a005f83218017e0942005f82528017e0952005f82c58017e095a005f82588017e096a005f825c8017e08da005f82e38017e0b4a005f826e8017e0b3a005f82638017e08aa005f82b68017e0ad2005f82b38017e0aca005f82ac8017e0aaa005f802e8017e0982005f82618017e097e005f825e8017e029e005f80a68017e00b6005f82378017e08c6005f81ff8017e0cae005f81d88017e06da005f81858017e0646005f81808017e0b46005f82d38017e0aa60258802ec056400bb0157002ec11c400bb061d002ec119400bb0383002ec1af400bb02a5002ec188c00bb06d7002ec00140759005b80008016e08a2005b83498016e0ce2005b82ac8016e0bca005b823a8016e0bf2005b82c48016e090e005b82408016e08f6005b82b68016e0ad2005b80a78016e029a005b828a8016e08de005b82318016e0762005b81b68016e0616005b81838016e08ba005b81808016e07e6005b8315811da00ab056b002ac15a400ab0421002ac0d1c00ab033301af4013e0d72004f83388013e0c86004f82508013e094a004f82548013e0b16004f82568013e0962004f825a8013e0972004f82368013e0b8e004f82d28013e09ba004f82ce8013e098e004f82b38013e0aca004f82348013e02ce004f80b48013e0a32004f82928013e097a004f82608013e098604be8026c119c009b004d0027c0d34009f03470027c1144009f00430234401360802004d8233801360c9e004d8320801360092044e8025c1a94009705cb0025c12ec009704b70025c12cc009704af0025c1634009704ab0025c129c009704a30025c1154009704530025c124c0097056f0025c110c0097055b0025c10ec009702f30025c17c4009704010025c099c009706070025c1b0c0097049d0025c12440097049f0025c12540097049b0025c1264092d001f83528007e0aae001f82b38007e0a72001f81228007e04aa001f81318007e0b52001f82d08007e054a001f801f8007e08de001f82b78007e0886001f82cd8007e088e001f82cc8007e087e001f815d8007e08ae001f80c88007e088a001f821d8007e05de001f81ff8007e04b6001f82ac8007e0bca001f823a8007e0bf2001f82c48007e090e001f82708007e0b56001f80008007e0816001f835c8007e0ce2001f831e8007e003e004b81a68012e08ce004b83838012e0dbe004b80d48012e0082004b803c8012e0242004b80e38012e0236004b80df8012e0832004b80858012e084a06e48020c0004008304670020c06a4008306df0020c1ae4008306710020c18f4008300650020c140c008304590020c046c0083061f0020c1874008301cd0020c066c037d001f83528007e0aae001f82b38007e0a72001f81228007e04aa001f81318007e0b52001f82d08007e054a001f801f8007e08de001f82b78007e0886001f82cd8007e088e001f82cc8007e087e001f815d8007e08ae001f80c88007e088a001f821d8007e05ce001f82078007e0c2e001f82348007e07fe001f812d8007e07f2001f82ac8007e0bca001f823a8007e0bf2001f82c48007e090e001f82708007e0b56001f80008007e0d72001f83388007e0c7a001f82b28007e08e6001f81aa8007e0d06001f819b8007e0c6a001f81248007e028a001f80a98007e07e6001f800f8010602ee004180bd80106039e0041802d801060082004b80df8012e0896004b82038012e00ca004b82128012e052a04588020c0004008304730020c1a0c008302550020c15bc008304430020c166c008304470020c1664008304410020c10fc008304450020c10f40083043b0020c10340083040b0020c1ae4008306a50020c19c40083063d0020c00a4008300790020c01f4008304670020c19a4008304030020c0d240083044f0020c11a4008302a50020c098c008303370020c16a4008306350020c18ec008302490020c0514008304570020c0fcc008301930020c00fc0083046f0020c0264008301530020c007c008301cf0020c07b4008302230020c06fc008301e70020c07940083020f0020c1094008304290020c07ec0083042d0020c0adc008302ef0387400fe081a003f81f5800fe057a003f815c800fe059202fc800fc115c003f0193000fc11a4003f0145000fc105c003f0001000fc11cc003f0683000fc1ae4003f0671000fc18f4003f05cb000fc12ec003f04b7000fc12cc003f04af000fc1634003f04ab000fc129c003f04a3000fc1564003f05e5000fc11d4003f0479000fc11fc003f0485000fc161c003f0455000fc114c003f0493000fc156c003f0557000fc1554003f0167000fc05b4003f0047000fc0364003f0045000fc1224003f048d000fc122c003f048f000fc1244003f0495000fc125c003f0499000fc126c003f049f000fc1274003f0017000fc0854003f021f000fc0894003f005b000fc03fc003f01bf000fc012c003f0113000fc187c08b1001780008005e08e6001783418005e081a0017835c8005e0d4a001783388005e0c86001782508005e094a001782548005e0b16001782568005e09620017825a8005e0972001782368005e0b8e001782d28005e09ba001782ce8005e098e001782b38005e0aca001781068005e041e001782148005e0a460017815b8005e09820017815e8005e0986001782378005e097e001780ec812f2002b0015000bc03b4002f0029000bc119c002f0001000bc102c002f06a5000bc18f4002f056f000bc110c002f0017000fc1144003f0693000fc01e4003f007f000fc109c003f0683000fc14dc003f0473000fc009c003f065b000fc007c007f03bf001fc166c007f03cd001fc111c007f0445001fc1664007f043d001fc0f8c0881) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7182b7801c60886007181f1801c60c3a00718131801c60d56007180cd801c602ba00718228801c6022a00718280801c6007600718067801c6019200718061801c608ba0071822f801c60876007182cd817c200d300010034c18f400d305f90034c162400d304870034c156400d305e50034c11d400d3044f0034c19a400d3001d0034c006c00d3000d0034c000c0b5500618000801860c7a006182fc801860b1200618243801860ab2006182f28018608ea0061819b8018606520061819780186089e006182328018608c60061833480186003a0061800d80186001a00618001816aa00bf03e3002fc015400bf0469002fc1ae400bf0671002fc190c00bf04a1002fc129400bf04a9002fc162c00bf) (ReplayFast.packedGroup 2 0x39c000400e704730039c1a0c00e702230039c05f400e706b90039c18f400e7056f0039c110c00e7043d0039c118400e705f10039c031400e706c70039c19ec00e700df0039c117c00e7059b034d401c60716007180c0801c602ea007181fc801c6083600718000801c60ce2))))
def a5 : List (Nat × Nat) := [(10,0x5041bc0d5047021c07c02a), (11,0x17e07f03541820b705302580ba03e), (15,0x1e20d506082e416e0a604f824410e03e), (31,0x3e41e20c105f02ec16e0b00530280136096), (32,0x1e20d50670304122071034014005600b), (37,0x2c010006a83041700b004f81e40a0040), (38,0x3fc1e20d50608138082021), (39,0x5801c00d50280080036017), (42,0x2000ff07883841aa0cf), (45,0x3fc1ee0f106a834019e09e03081640ae020), (46,0x2000f107703541a00cf06081840ba05b), (47,0x16007f83c41bc0d506783040a0020), (48,0x4401e20d5068833c0a0020), (52,0x4401aa0900280134092020), (56,0xb083fc1e20d5067830415a0a104881840a004d010003801800b), (57,0x5841fc0f106a830015a020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9812981a42016f0421005bc0004016f056f005bc110c016f056b005bc15a4016f035f005bc0d74016f03e1005bc0f94016f066f005bc1104016f002d005bc1664016f00b3005bc19a4016f0693005bc113c016f02650228402ce0cc600b38262802ce0c8e00b38330802ce099200b38266802ce000200b38205802ce0c7a00b38008802ce00ee00b38353802ce08b200b3822f802ce0c5e00b382cd802ce08ae00b3802881172004304210010c048c004300ed0010c0394004300010010c102c004306710010c18f4004305590010c1794004304750010c17e4004305890010c121c004304810010c11ec0043056d0010c15ac004305690010c0d5c0043034b0010c0d1c004304510010c119c004306930010c02b4004300290010c01dc004300a90010c045c0043011b0010c1054004300fb0010c13bc0043041f0010c118c004303090010c11dc004305ab0010c0d64004303f30010c08bc004304f50010c1004004300210227402a60c7a00a98000802a6081600a98349802a601da00a98056802a600ee00a98233802a6005200a98091802a60ce200a982fc802a60b1200a98243802a60ab200a982f2802a608ea00a98054802ce023200b38281802ce09de05aa8056c0004015b056f0056c110c015b00c90056c030c015b00cf0056c117c015b043b0056c1174015b059b02f8402a6083200a98000802a60d2600a98233802a60ade00a98221802a60ada00a982b5802a6083e00a98087802a60e0e00a98232802a6089200a9818c802a6062e00a982f8802a6048200a9822c802a6002200a98064802a6019e00a9822f802a60b36045c8053c1ae4014f06710053c05ac08d1009f8215807a2011704110045c00040117040b0045c1a940117063d0045c1564011705e50045c11d4011704790045c17e4011705890045c121c011704830045c01dc0117007d0045c1a4c011704fb0045c101c011704510045c11f401170257016a401ce082200738209801ce000200738205801ce0d7200738338801ce0c7a007382b7801ce088600738239801ce00e6008b83418022e018a008b81078022e041a008b82168022e0136008b821e8022e006a008b82f88022e01da008b821b8022e0b36008b822e8022e0116009f83468027e00ee009f83458027e0d260450804dc10a40137042d004dc190c013704a1004dc1294013704a9004dc162c013704ad004dc12c4013704b5004dc12e40137046d004dc171c013705a5004dc13740137059d004dc131c01370567004dc159401370097004dc07bc013704c1004dc130c013704bf004dc12f4013701d9004dc077401370095022e4025e08e2009781f481a5a012b056f004ac15a4012b046f004ac0fac012b02bd01dc402460d72009183388024608420091809f8024602ce00918042805a2011f05df0047c1664011f043f0047c10dc011f044d021c401ce000200738239801ce018a00738341801ce0d7200738338801ce0ade00738221801ce088200738224801ce0b32007382f8801ce0bbe007382cd801ce006a0073822e801ce043a0073834e80832006b056f001ac110c006b043d001ac17c4006b059b001ac1174006b0413001ac1154006b0453001ac124c006b05cb001ac12ec006b04b7001ac12cc006b04af001ac1634006b04ab001ac129c006b04a3001ac156c006b0607001ac1274006b049f001ac126c006b0499001ac125c006b0495001ac1244006b002d001ac1184006b06b9001ac18f4006b0559001ac1794006b0475001ac11e4006b047f001ac1214006b0587001ac155c006b0555001ac0374006b0091001ac1a6c006b0489001ac1a54006b048b001ac0ef4006b048f001ac11c4006b00b702464004e08aa001382298004e0926001382e58004e09760013825b8004e0966001382578004e0b1a001382558004e094e001382518004e0ab6001382b78004e08860013821e8004e0be2001383038004e093a0013824f8004e09360013824c8004e092e0013824a8004e0922001380428004e005a001383428004e08c2001382108004e0d72001383388004e0c86001382508004e094a001382548004e0b16001382568004e09620013825a8004e09720013831e8004e0ab2001382f28004e08ea0013823c8004e08fe001382428004e0b0e001382368004e0b8e001382d28004e09ba001382ce8004e098e001382b38004e0aca001382ab8004e0aaa001380a68004e02aa001380818004e097a001382448004e02d20013825f8004e0916001380b98004e02fa001382618004e091e001382608004e091a00138009800d608b200358039800d607b60035806f800d608260035805b800d6015a0035834b800d608e2003581de8117a005b056f0016c110c005b043d0016c17c4005b04610016c0004005b00bb0016c02fc005b045f0016c166c08b9001382b78004e08860013821e8004e0be2001382308004e00020013835c8004e0c7a001382ab8004e016600138009800b6006a002d806f800b6005a008f805f8023e08be008f82cd81172010f04690043c1ae4010f06710043c190c010f04a10043c1294010f04a90043c162c010f04ad0043c12c4010f04b50043c12e4010f05590043c1794010f04750043c11e4010f047f0043c1214010f05870043c11b4010f05c70043c1694010f04dd0043c1674010f04c70043c159c010f05650043c155c010f05550043c059c010f01690043c1b0c010f046f0043c021c011f014d0047c0554011f04bd0047c1224011f04bf0047c122c011f04c30047c123c011f04c10047c056c09190087819b8021e08c6008781b68002a010b06430042c1284010b04a50042c12a4010b058b0042c12b4010b04b10042c12d4010b04b90042c1564010b05e50042c11d4010b04790042c11fc010b04850042c161c010b046d0042c171c010b05a50042c1374010b059d0042c131c010b05670042c1594010b05570042c1554010b01570042c057c010b04c10042c1234010b04c30042c123c010b04bf0042c122c010b04bd0042c05440911) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x21831e800860ad6002182b480086004200c1805b80306083e00c1805c80306017e00c1822780306018200c581ad80316080200c5800d80316003a00c5806180316005a00c580568031604ce04508061c00040187040b0061c18f4018705f90061c1624018704870061c1564018705e50061c11d4018700790061c01dc018704f50061c139c0b5500c182b780306088600c181f08030607ca00c1833780306088200c180168030601660598805fc02dc017f00b9005fc1084017f056f005fc110c017f056b005fc15a4017f0253005fc0d14017f063f005fc0d6c017f0441005fc00b4017f066f005fc02cc0b3100b98210802e6000200b98334802e60d2600b9836f802e6089e00b98228802e608ce) (ReplayFast.packedGroup 2 0x316083e00c58000803160d7200c5831e8031607ae00c581f08031607ba00c582388031608d600c5823780316035200c5823380316064e00c581968031608ca00c5823180316033600c580c7806e2018304210060c15ac018305690060c00b4018300ad0060c0f94018304510060c0d2c0183026701ad400860842002180768008601ca))))
def a6 : List (Nat × Nat) := [(9,0x7c83c41aa0c0030816409a049), (16,0x14107f83841aa06e), (22,0x35418003f), (26,0x2800d506002ec07a020), (57,0x5f81fc0d505d810407a020), (66,0xb500d503081740b204d), (67,0xb5016007883801aa0cf048821c0a0020), (69,0x9703e81aa0bc05d81b807c026), (71,0xd983c4182041), (72,0x16a02c00d5038818409a020), (74,0x1ec0f106a830416e078), (75,0x1f40f106a830417807c), (77,0x3c41aa0c105e01fc0f6077), (79,0x5e010007903b01d00b0038), (83,0x2c00e006a81700b0020), (84,0x5042000d506701b809601f), (86,0x35407e01f), (89,0x6cc34a12e06a81b807c00e), (91,0x4b81fe0e106f03541a006e), (92,0x7083541a200f), (95,0x4b81fe0e106f035412206e), (96,0x7f83841aa03f), (97,0x4b81aa06e01f003801a009), (98,0x5c02020ff07083541a206f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a30070c115401c304530070c124c01c3056f0070c110c01c3055b0070c110401c3046b0070c1b3401c304490070c166401c305f10070c16dc01c306470070c10e401c3049d0070c127c01c3049b0070c126401c304970070c125401c304910070c038401d304670074c194c01d3034d0074c03a401d706510075c113c01d7046f0075c052c01d70655036140386000200e1836f8038201d304310074c1a9401d304550074c194c01d3034d0074c1b1401d3065102374038608da00e182e3803860b4a00e1826e8038609b200e1833180386098a00e18220803860b3200e18323803860cc200e1826480386099a00e1826a803860d9a00e18235803860d7200e18338803860c7a00e1820e80386026a00e1808c80386037a00e1829a803860d9e00e182ba8133a0153006f0054c0084015304690054c03b4015300e70054c00040153040b0054c18f40153056f0054c110c015306930054c02b4015300790054c01dc015300c90054c010c0153043b0054c17c4015300a90070c02cc01c3044102cc402a601ce00a98076802a600de00a98000802a60d2600a98205802a60c7a00a98056802a600f200a9803b802a6019200a9837e802a6089e00a98010802a608d200a98091802a60ce200a98066802a6083a00a9836e802a60152011a8064c02b4019300010064c1a4c019303ff0064c19c4019305f90064c1624019304870064c1564019305e50064c11d4019300390064c00ec019304ed0064c13fc0b55006f8010801be08d2006f80be801be01ce006f8072801be0ada006f82b5801be084e006f8062801be0056006f8233801be00de00c981a68032608a200c9806480386019a00e1802780386036600e1821f803860d5600e182cc80386028200e180a3803860c8e00e182328038608c600e1806d8038606ee00e1818680c6201b70455006dc15b401b70569006dc16fc01b706b5006dc0bfc0b2500cf81d38033e074a00cf81bb81ad2019b05cb0066c12ec019b04b70066c12cc019b04af0066c1634019b04ab0066c129c019b04a30066c1154019b04530066c124c019b056f0066c110c019b055b0066c1a14019b004d0066c18b4019b043b0066c1244019b05f10066c1254019b06070066c125c019b049d0066c1264019b049f024d4013e08a2004f80568013e0002004f83498013e0ce2004f801c8013e009e003a8064c107c019303370064c0184019306fd0227401be0056006f8233801be018a006f8213801be0042006f8234801be01ca006f8218801be0d4a006f82b7801be0886006f822a801be0ab6006f81e6801be0796006f803780326066e00c9820f80326089e00c9803080326080200c98024803260dfa00c9821d8032608a200c982f8803260cae00c9821c8032604b600c9812e80326056600c98168816f200df04270037c1a9400df04310037c0f2c00df03cd0037c00ac00df04670037c031400df00210037c11a400df017d0037c000400df06b90037c19c400df04550037c01bc019301b30064c069c019300270064c0324019b05bf0066c1614019b03bb0066c01a4019b03230066c11c4019b015d0066c188c019b06570066c05a4019b044f0066c1bf408a100c980158032608ce00c9821380326004200c982348032602fa00c9835c803260ce200c982b6803260ad200c982c0803260af600c981d780326064200c982c98032608de00c98311803260cae00c9823180326089e00c982288032602a600c9837e8059a00df002b0037c119c00df00c50037c109c00df04690037c1a9400df05cb0037c12ec00df04b70037c12cc00df04af0037c163400df04ab0037c129c00df04a30037c115400df04530037c124c00df056f0037c110c00df056d0037c15a400df055b0037c10fc00df06ab0037c112400df05990037c17c400df05b70037c191c00df04390037c127400df06510037c127c00df046f0037c126c00df04990037c125c00df04950037c124400df06550037c1b0c00df01410037c051c00df04630037c01a400df05bf0037c1ad400df05810185401a608ca006982b6801a60ad6006982c2801a60b0603188015c0004005706630015c13140057046d0015c171c005705a50015c1374005704d90015c06a40057006f0015c06ac005701ad0015c10fc005705990015c1984005704c90015c1334005704d10015c1354005704db0015c133c00570575026b400860002002182b5800860ad200218210800860042002b8062800ae07c2002b802a800ae08ce002b836f800ae00560069803480d7a018b00010062c198c018b04c50062c11b4018b05c70062c1694018b04dd0062c1364018b04410062c11ac018b05990062c069c018b01a30062c191c018b06610062c1324018b04cd0062c1344018b04d50062c136c018b04cf0062c15d409ad00698015801a6018200698010801a6084200698076801a601ce00698000801a60ce2006982fc801a60b1200698243801a60ab2006982f2801a608ea006982b7801a60886006982b5801a60ad2006981ab801a60696006981a3801a606b200698228801a608ce00698200801a60052006980d4801a600720069801d801a6087e0069827f801a60892006982d5801a60be200698012801a6086e0069822e801a60142006982cd8117a005700c10015c0084005704210015c0724005700e70015c0394005700010015c19c40057063d0015c17e4005705890015c121c005705590015c1794005704750015c15ac005705690015c107c005700c50015c01a40057035b0015c0d2c005703470015c1144005704670015c00ac019301a90064c113c0193046b0064c1bf4019305f50064c00ec0193001d0064c13cc0b550069820f801a601da00698072801a600020069831e801a60bf2006982c4801a6090e006982ac801a60bca0069823a801a6080200698129801a6089e0069800e801a600d200c9823380326005200c980d48032609ea00c98235803260bea05aa8034c094c00d304010034c107c00d303270034c0cb400d304650034c01a408c5) (ReplayFast.packedGroup 3 0x55b0075c013401d705f10075c181c01d7049d0075c127c01d7049b0075c126401d704970075c125401d704910075c03a401d700870075c100401d7064103424021e08d20087822a8021e0ab2008780488021e010e00eb80048168a009b04670026c10ec009b043d0026c013400bd00e98054803a608a200e981a6803a601c200e98037803a6004200e98234803a602fa00e98076803a601ca00e98000803a60c7a00e98227803a60cd200e9832a803a6003600e9802f803a6003a00e980168030a01c300a90070c114401c3006f0070c008401c304690070c072401c3017d0070c048c01c304310070c1a9401c305cb0070c12ec01c304b70070c12cc01c304af0070c163401c304ab0070c129c01c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef820f803be029600ef80a2803be027e00ef8190803be089e00ef8231803be001200ef81808168a01d700a90075c114401d704670075c0d3401d700e10075c008401d704690075c05f401d705cb0075c12ec01d704b70075c12cc01d704af0075c163401d704ab0075c129c01d704a30075c115401d704530075c124c01d7056f0075c110c01d7) (ReplayFast.packedGroup 1 0xeb8054803ae08a200eb8233803ae069a00eb832b803ae01c200eb81c5803ae004200eb8234803ae08aa00eb82ac803ae01d6))))
def a7 : List (Nat × Nat) := [(16,0xa083fc1c20d5), (21,0x3540de04f), (38,0xe085801fe0f106f03540a004e), (39,0x58023c0e006a82780a0020), (52,0xfb07583541a004c), (55,0x14108003fc1aa06f), (67,0xb5016007883801aa0cf04881c40a0020), (84,0x14108003fc1aa01f), (98,0x3c01aa06f), (100,0x23c0d5015809c04001f), (102,0x3fc1e20d5030813804201f), (103,0x10007883b81a00cd06482c0144070), (109,0x3c41d40e406a834019e0c9), (112,0x14108003fc1e00d5), (116,0x2d405042000ff06a833c120050), (117,0x28210007f83540e204e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46a800ac02a4002b0467000ac1194002b032b000ac0064002b006f000ac0084002b0469000ac05f4002b00e7000ac0f8c002b00150074c1a14009d00e180548038608ce00e1823280386065600e1800c8038600de00e180e4803860d7200e1831e80386018a00e180de80386037600e18212803860d8a00e1830c8038608de00e1822c8038607a600e180ce811c2003300a9000cc119c00330021000cc11a400330455000cc15b400330569000cc15640033041f000cc006401c3046b0070c052c01c301450070c04fc01c3044f0070c118c01c300750070c168c01c303010070c08bc061100758232801d60ada007582b5801d6061e0075811d80c5a0033041f000cc02a400330467000cc01bc00330021000cc11a400330455000cc15b400330559000cc006400eb014b003ac051400eb013f003ac0e6400eb044f003ac118c00eb0009003ac165c0b450019820f8006601520019823380066004200198234800660ada001982b580066087e001982cc800660c8e0019800c801d6089e007580a0801d6028e00758232801d608c60075806d801d606ee0075818680c620033043f000cc166400330647000cc10d400330021000cc11a40033006f000cc0f8c00330685000cc0e340033041f000cc02a400330467000cc11540033056d000cc15a400330557000cc1554003303f9000cc188c00330019003ac04ec00eb0463003ac182c00eb00db003ac1ac400eb0575003ac1ab400eb029f003ac0ea400eb0621003ac0c2400eb0249003ac192400eb034d013540066015200198233800660c460019821a8006608aa00198229800660926001982e58006609760019825b80066096600198257800660b1a0019825580066094e00198251800660ab6001982b7800660886001980378006607c60019821e800660be20019830380066093a0019824f8006609360019824c80066092e0019824a800660922001981ea8006608e2001980108006608d20019834280066005a0019820f8006602fa001980768006601ce00198338800660ab2001982f28006608ea0019823c8006608fe00198242800660b0e001982ab800660aaa00198232800660c3e0019822c800660d6200198305800660206001980538006602c20019824680066091e001982458006609120019800c801d600ea00e1800a8038608a200e18325800e2002b061f000ac1164002b0465000ac02a4002b0467000ac188c002b006f000ac0f8c002b002d000ac0e34002b0455000ac1564002b034d000ac003c002b0323000ac005401c3030f02d1401d600de007581f1801d6005a007581c6801d6015200758233801d600020075822a801d60ab200758349801d600ea00e1822880386069a00e1819180386002a00e181878168a0033056f000cc110c0033043d000cc17c40033002d000cc0004003300b3000cc006401c306930228402a6004200a98234802a6015200e1809a80386026e00e1809480386025e00e1821f8038608d600e18227803860c3e00e18305803860b3200e18358810d20153002b0054c0004015306df0054c10740153006f0054c0084015301c90054c05f4015301230054c03b4015306b90054c19c40153063d0054c15bc015304430054c11b4015304530054c04640153011b0054c03fc015301050054c00b4015300d50054c0f7c015303d90054c0f8c0153043b0054c11bc015304710054c11040153046b0054c06ec015301bd0054c17c40153018d0054c1664015301910054c06240153019d0054c0654015306070054c14ac015304330054c061c0bcd006f8010801be08d2006f80be801be0246006f8076801be01ca006f8000801be0ce2006f8321801be0942006f8252801be0952006f82c5801be095a006f8258801be096a006f825c801be0ab2006f82f2801be08ea006f823c801be0bf2006f82c4801be090e006f8241801be08da006f82e3801be0b4a006f826e801be0b3a006f8263801be0ace006f82b2801be00de00a980548038608a200e18070803a601d2010f820e8043e0dbe010f80758043e0232010f808d8043e01f6010f81fc8043e01fe010f80828043e005a010f82008043e054a010f807b8043e097a010f825f8043e0986010f82608043e021a010f80838043e08fa010f82328043e067e059e807bc0fe401ef041d007bc000401ef06df007bc19c401ef0119007bc156401ef05e5007bc11d401ef05f9007bc162401ef0487007bc120401ef047b007bc1c4c01ef00f70087c03c4021f04650087c11dc021f033f031a4041608d20105835c804160ce20105832180416094201058252804160952010582c580416095a0105825880416096a0105825c8041608da010582e3804160b4a0105826e804160b3a01058263804160ace010582b28041602ce010580b4804160a2a0105829080416097a0105826080416098604be807fc000401ff040b007fc18f401ff05f9007fc162401ff0487007fc156401ff05e5007fc11d401ff0079007fc01dc01ff0503007fc13bc0b5500fb82e5803ee097600fb825b803ee096600fb8257803ee0b1a00fb8255803ee094e00fb8251803ee08aa00fb8229803ee092600fb82b7803ee088600fb82ad803ee089e00fb8077803ee0caa00fb8024803ee092200fb821d803ee092a00fb82f8803ee092e00fb8303803ee093200fb824e803ee093e049a8077c113c01df063d0077c17e401df05890077c121c01df05590077c179401df04750077c007401df001b0077c13dc01df04e902d5403ae083a00eb809b803ae0dba044e8074c038401d300a90074c114401d300210074c11a401d305cb0074c12ec01d304b70074c12cc01d304af0074c163401d304ab0074c129c01d304a30074c115401d304530074c124c01d3055b0074c119c01d3038b0074c195c01d3034d0074c03ac01d3043f0074c1aac01d305990074c0fe401d305b70074c191c01d3049d0074c127c01d3049b0074c126401d304970074c125401d304910074c03a401df041f0077c051c01df03210077c192408c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1530072c0c8401cb064902314005600020015800a80396089e00e583348039608ca00e5800c8039600de00e580108039608d200e58072803a60c7a00e982b6803a60ad600e98070803a607c600e981cf803a6072600e98342803a6062600e981fa8007201c300190070c01bc01c301c90070c03b401c306b90070c198c01c304c50070c18f401c3046d0070c171c01c305a50070c137401c304d90070c15bc01c304430070c110401c300c50070c06f401c304490070c166401c301bb0070c14cc01c305f10070c10cc01c306470070c02cc01c304c90070c00b401c304cd0070c0f7c01c303d90070c134401c3046f0070c11c401c304db0070c197c01c301950070c15d409ad0015800a8038601c2) (ReplayFast.packedGroup 2 0x2b0019000ac02a4002b0467000ac01bc002b0021000ac11a4002b017d000ac039c002b06b9000ac19c4002b0465000ac005401cb043f0072c11ac01cb05990072c0f8c01cb03db0072c0e3401cb03290072c191c01cb06850072c11bc01cb004f0072c059c01cb06570072c0d3401cb))))
def a8 : List (Nat × Nat) := [(10,0xa083fc1aa04c), (12,0xa083fc1aa051), (55,0xa084001fe0d5), (58,0x1aa0d0067824411604c), (84,0xa083fc1aa04f), (112,0x2820ff07803540e200e), (117,0x2000f106a81840a204f), (119,0x880354120050025811c04000e), (123,0x29c0f106a82c0140091037015c0a004f), (125,0x880354120061028012c08e00e), (127,0x4b81aa06e025811c07c00e), (130,0x5801c00d5028012c08e020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59825d80166096e0059825980166095e005982c680166095600598253801660946005982ad801660882005982cc801660b6e0059824e80166093e0059824d8016609320059824b80166092a00598248801660866005982b780166088600598224801660be200598062801660d720059831e801660ad20059808e801660242005980c180166039a0059805980166037600598016801660182005982118016608d20059832a801660d860059800d8016608de0059802c801be076e006f815f8115a0043056f0010c110c004304410010c1124004305f10010c1664004300c50010c0004004306b90010c18f4004305690010c0cac0043033b0010c119c004304630010c1b7c004300210037c048400df01cd0037c02cc00df01bb0037c00b400df04230037c063c00df01930037c11bc00df04570037c0afc076d0021800080086065600218233800860dbe0021819d8008608c600218220800860b320021833080086018a00218338800860bf2002182c480086090e002182ac800860bca0021823a8008601ca0021808c800860236002180788008601ea002182fe816aa00330455000cc114c00330493000cc172c003304bb000cc12dc003304b3000cc12bc0033058d000cc12ac003304a7000cc128c0033055b000cc110400330599000cc16dc0033049d000cc127c0033049b000cc126400330497000cc125400330491000cc198c003304c5000cc198400330647000cc1324003304cd000cc031400330001000cc19c4003305f9000cc162400330487000cc11b4003305c7000cc1694003304dd000cc1564003305e5000cc11d4003300190010c11c40043006f0010c1194004300a90010c11bc004300b70010c071c004301cd0010c073c004300210088c0f94022304690088c1b0c022304010088c19540223062d0088c113c022304510088c0384022300f90088c163c0223052f0088c043c0223032b0088c0cec022304670088c118c022306df0088c0464022300f10088c03d40223011b0088c17f40b55010f82328043e0882010f82cc8043e0c8e010f80628043e0ce2010f82b68043e0ad6010f80818043e021e01118233804460e120111808d8044607120111820c80446047a03168087c1154021f05590087c194c021f06230087c0d34021f00750087c196c0b45010380008040e08aa010382ac8040e07ee0103836f8040e08ce010383298040e069a0103803a8040e0cb605a2807cc113c01f3046d007cc171c01f305a5007cc137401f304d9007cc198c01f304c5007cc110401f30599007cc198401f30647007cc132401f304cd007cc135401f300c5007cc000401f30575007cc133c01f300e5007cc03cc01f30467007cc1b7c01d100f3822a803ce083a00f38329803ce0c4600f381a6803ce061a03228074c113c01d300c50074c19c401d305590074c179401d304750074c17e401d305890074c121c01d304810074c11ec01d304670074c1bfc01d301190074c115c01d300f90074c0a8401d3063b023b40396000200e5833880396065600e5819d8039608ce00e58231803960dbe00e580798046201c304650070c11b401c305c70070c169401c304dd0070c198c01c304c50070c110401c305990070c198401c306470070c132401c304cd0070c134401c304db0070c136401c304d50070c031401c3056d0070c15ac01c304250070c067401c301950070c116401c304d70070c08f401c306190070c15d401c303150070c1b4c099d00b78236802de0b8e00b782d2802de09ba00b78331802de098a00b78220802de0b3200b78330802de0c8e00b78264802de099a00b78268802de09b600b78219802de018a00b7835c802de0c7a00b7826c802de037a00b780dd802de032a00b7832f802de0aea04d68054c0054015306b90054c18f4015303df0054c0f74015304610054c00b4015304690054c1a140153069f0054c037c01530035022f401be0032006f8238801be08aa006f8229801be0926006f82e5801be0976006f825b801be0966006f8257801be0b1a006f8255801be094e006f8251801be0ab6006f8220801be0b32006f82db801be093a006f824f801be0936006f824c801be092e006f824a801be0922006f8062801be0d72006f831e801be0336006f80de801be038e006f80e5801be039e006f8105801be00de00a98237802a607be00a981ee802a608d200a983428024200df041b0037c006400df04710037c115400df04530037c124c00df05cb0037c12ec00df04b70037c12cc00df04af0037c163400df04ab0037c129c00df04a30037c156c00df04410037c166400df05b70037c127400df049f0037c126c00df04990037c125c00df04950037c124400df06b90037c19c400df06430037c128400df04a50037c12a400df058b0037c12b400df04b10037c12d400df04b90037c156400df05e50037c11d400df04790037c11fc00df04850037c161c00df046d0037c171c00df05a50037c137400df059d0037c131c00df05670037c159400df05570037c155400df042b0037c008400df03e50037c11a400df06c30037c057400df016d0037c141c00df014f0037c122400df04bd0037c122c00df04bf0037c123c00df04c30037c123400df04c10037c143400df050b0037c07fc00df0527008a400860ade0021822180086088200218224800860be2002182cc80086018a0021835c80086005a002181f7800860166002181ab80086017200b6800cc031400330015000cc1ae40033063d000cc0f5c003303d9000cc0f4c003303c1000cc11a400330461000cc00b400330685000cc11bc003306c1006f4005600020015835c800560c7a001580e48005600de001580548005608ce0015800c80056002a002180108038608d600e1806280386037a00e1807080396037600e580cd803960cd200e5823880396089e00e581e9803960d8a046e8010c0054004300190010c01bc004300210072c11a401cb017d0072c1ae401cb06710072c0f8c01cb03d50072c1a1401cb04710072c057402d1) (ReplayFast.packedGroup 3 0xa982f2802a608ea00a9823c802a608fe00a98242802a60b0e00a982ab802a60aaa00a980e0802a6038e00a980e7802a6016600a98060802a608d200a9832a802a602ce00a980b4802a6003a00a9800d802a60a1e00a98284802a6091a00a98244802a6091e048a8037c11b400df05c70037c169400df04dd0037c136400df06630037c131400df04410037c166400df06610037c191c00df04c90037c133400df04d50037c10cc00df00c50037c1ae400df063d0037c15bc00df05690037c06f400df01bb0037c1b3c00df04230037c15d400df04cf0037c197c00df018b0037c11bc00df04570037c0afc076d0059800080166089e005983348016600320059822a8016608a600598249801660b96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9822a802a608a600a98249802a60b9600a9825d802a6096e00a98259802a6095e00a982c6802a6095600a98253802a6094600a982ad802a6088200a982cc802a60b6e00a9824e802a6093e00a9824d802a6093200a9824b802a6092a00a98248802a60ade00a98221802a6089200a982f8802a6018a00a9835c802a60ce200a9831e802a60ab2) (ReplayFast.packedGroup 0 0x2a6000200a98227802a60cd2))))
def a9 : List (Nat × Nat) := [(10,0x5041fe0d5), (12,0x2020ff07803540e2050), (16,0x8003c01aa0d106682440e2050), (44,0x53c1fe0f006a82400e2050), (55,0xb805382000f006a83040e2050), (84,0x2e20ff0780354120050), (112,0x14e078035412207d03881b40a004c), (116,0xa703c01aa0d0067030414009f033814002000e), (121,0xff07583901aa0d0067833413e091), (124,0x5381fe0f0075835419a0c1050027c0a0010), (129,0xff07503901aa0d004f824409800f), (135,0xa703fc1f80f007503541a009f04881b00a004c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6610074c191c01d304c90074c133401d304d50074c038401d305750074c133c01d300210074c119401d300190074c15bc01d304430074c112401d305f10074c10e401d304330074c031401d306b90074c18f401d3056b0074c06f401d301bb0074c109401d3019b0074c197c01d306cb0074c11c401d303c70074c18cc08dd00e5806280396088200e5835c803960c7a00e580e380396043200e580de80396084a00e580cd803960da204708070c01bc01c300190070c008401c304650070c01a401c300590070c115401c304530070c124c01c305cb0070c12ec01c304b70070c12cc01c304af0070c163401c304ab0070c129c01c304a30070c156c01c304410070c166401c305b70070c127401c3049f0070c126c01c304990070c125c01c304950070c124401c3046d0070c171c01c305a50070c137401c306630070c131401c306610070c191c01c304c90070c133401c304d10070c136c01c300c50070c1ae401c3063d0070c1b3c01c304d70070c06f401c301c30070c073c01c300e50070c0cd401c300e10074c11a401d304510074c18b4009d00e58000803960ce200e58233803960dbe00e580848046a01c303ff0070c11b401c305c70070c169401c304dd0070c198c01c304c50070c198401c306470070c132401c304cd0070c163c01c304550070c114c01c304930070c172c01c304bb0070c12dc01c304b30070c12bc01c3058d0070c12ac01c304a70070c128c01c3055b0070c16dc01c3049d0070c127c01c3049b0070c126401c304970070c125401c304910070c10c401c306a50070c159401c305550070c0cd401c306530070c188c01c3034d0070c11a401c303cb0070c196c01c300910070c0ed401c304010070c169c04b5006f800c801be0042006f8232801be00d2006f802c801be0cc6006f8262801be0882006f82cc801be0cc2006f8323801be0992006f8266801be0ade006f8221801be0892006f82f8801be018a006f8000801be0d72006f831e801be08da006f82e3801be0b4a006f826e801be00de00e18070803960b1e00e5836780396037a00e580e380396016600e58349803960dbe00e5822880396015204668070c006401c300590070c008401c304650070c01a401c3006f0070c115401c304530070c124c01c305cb0070c12ec01c304b70070c12cc01c304af0070c163401c304ab0070c129c01c304a30070c156c01c304410070c166401c305b70070c127401c3049f0070c126c01c304990070c125c01c304950070c124401c3046d0070c171c01c305a50070c137401c306630070c131401c306610070c191c01c304c90070c133401c304d10070c136c01c304d90070c135401c3056f0070c110c01c304490070c17c401c300c50070c000401c305750070c133c01c300e10072c1b6401cb00b70072c11a401cb04510072c1a4c01cb062d0072c02cc01cb017b004840386018a00e18000803860ce200e182368038608a600e182b6803860ad200e182828038608ce00e1836f803860bda00e1808c803860dfe00e1823180386082a00e1822b8038604620308805bc10c4016f06a5005bc1154016f041d005bc194c016f0623005bc0d34016f03cd005bc16140645006f8220801be0b32006f8323801be0862006f8000801be0d4a006f822a801be015a006f8228801be00de00b781fb802de0dbe00b78233802de0ca600b781a6802de015200b781e6802de064600b782c2816fa00df00ad0037c114400df046d0037c171c00df05a50037c137400df06630037c131400df04410037c166400df06610037c191c00df04c90037c133400df04d10037c136c00df00c50037c19c400df006f005bc163c016f04d7005bc02a4016f0467005bc0424023500a98218802a60d4a00a9822a802a6083a00a98329802a60c4600a981a6802a6079600a982c080c8200df002d0037c02b400df04510037c098c00df03f90037c11b400df05c70037c169400df04dd0037c136400df06630037c131400df04410037c166400df06610037c191c00df04c90037c133400df04d50037c10c400df06a50037c115400df05750037c133c00df00e90037c107400df06530037c188c00df034d0037c0f3400df05850191401a608da006982e3801a60b4a0069826e801a60cc600698262801a60882006982cc801a60cc200698323801a6099200698266801a609a20069826d801a6018a0069835c801a60c7a006980e6801a60442006980de801a6084a006980cd801a6032e00698238801a60da204d68010c0164004303f90010c0064004304410010c1664004306470010c10d40043056f0010c110c004304490010c17c4004300c50010c1ae40043063d0010c11540043056d0010c15ac004305590010c106c004300210034c01bc00d300690054c0484015301cd0054c02cc015301bd0054c00b4015300ad0054c1094015304510054c1864015303130054c098c015306b10054c08ec015302a10054c18ec0b4500698220801a60b3200698323801a600b20069800c801a6004200698037801a60836006981fc801a6086a006982b7801a6088600698224801a60be200698062801a60d720069831e801a608aa006982ac801a600d200a980de802a6038e00a98059802a6005a00a98056802a608a200a98131802a601f200a98087802a60d7600a98358802a6054200a9831d802a60b3e05a28037c106c00df00010037c1a4c00df06df0037c114400df04670037c03cc020500698010801a6083600698062801a60ade006982b5801a6084a00698367801a601c200698034801be078e0470802cc006400b30455002cc114c00b30493002cc172c00b304bb002cc12dc00b304b3002cc12bc00b3058d002cc12ac00b304a7002cc128c00b3055b002cc110400b30599002cc16dc00b3049d002cc127c00b3049b002cc126400b30497002cc125400b30491002cc005400b306b9002cc18f400b3044f002cc016400df00a90037c01bc016f0461005bc00b4016f0605005bc1a7c016f00df005bc00d408bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4510025c012c01e302f70078c0a7401e30413016e402fe08e200bf822a802fe08a600bf8249802fe0b9600bf825d802fe096e00bf8259802fe095e00bf82c6802fe095600bf8253802fe094600bf82ad802fe088200bf82cc802fe0b6e00bf824e802fe093e00bf824d802fe093200bf824b802fe092a00bf8248802fe0ade00bf8221802fe089200bf82f8802fe087200bf8323802fe018a00bf835c802fe0d4a00bf8216802fe079200bf81df802fe0c6600bf805f803c60b7a00f18237803c608d200f18155803c60d8600f180ae803c6080200f18342803c603fe00f182ef803c6082602f68074c11b401d305c70074c169401d304dd0074c136401d306630074c131401d304410074c166401d3) (ReplayFast.packedGroup 2 0x25c1004009704550025c114c009704930025c172c009704bb0025c12dc009704b30025c12bc0097058d0025c12ac009704a70025c128c0097055b0025c16dc0097049d0025c127c0097049b0025c1264009704970025c1254009704910025c1a94009705570025c1a140097062d0025c177c0097))))
def a10 : List (Nat × Nat) := [(16,0x1fe0f006a83340e2050), (37,0xd285802000fc06a82e817009103c81840a0021), (44,0x1fe0f006a82400e2050), (52,0x53c2000f006a81c40a004d), (55,0x1fe0f006a83400e2050), (84,0x10007f839c1c80d5068033c13e091), (91,0x10007f83ac1c80d5068033c13e091), (95,0x5f02c012e08003fc1f80fb07b83c01d60d504881b00a004d), (112,0x1fe0f007503540e2050), (114,0x9784001e00eb06a81c40a004d), (116,0x2e00ff07803540e2050)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f800a801be0816006f835c801be0ce2006f831e801be0a62006f82b9801be0622006f8324801be069a006f8228801be0d26006f8056801be019a006f8315801be08ba006f8034801be00fe006f8203801be00de00b182cd802c6077e00b18222802c606e600b1821d802c606f200b181ba802c608b200b18238802c6016a00b181c9802c60dda00e28037c101c00df04e30037c000400df045f0037c185400df00630037c08dc00df0239022c401a60106006980bd8013a00b30019002cc0e2c00b30623002cc118c00b30455002cc156400b3000b002cc168c00b3004b002cc182c00b30457002cc000400b305e5002cc11d400b305f9002cc162400b30487002cc120400b3047b002cc11dc00b30053002cc001400b303f9002cc102c00b306b9002cc18f400b30399002cc0da400b3039d002cc1ad400b30391002cc0c1400b300b7002cc14c400b30311002cc093400b30451002cc08e400b3054d002cc1a4c00b300ad002cc116400b30373002cc067c00b3042d002cc0efc00b303bb002cc117c00b30471002cc018c00b300b1002cc057400b3007f002cc081c03fd004b820e8012e08aa004b82b68012e0ad2004b81928012e0b26004b818881ad2001704630005c15b4001705690005c0c040017022f0184400160c460005822a800160ab20005803a80016000a000b80058168a004300190010c1154004305590010c107c004300210025c11a4009701350025c052c009701450025c04fc009704670025c113c009706230025c01d4009700050025c002c0b45002182b78008608860021800c800860b5e002182cc8008607c20021802a81c1a00330015000cc1ae40033063d000cc15ac00330569000cc110400330599000cc00640043041f0010c012c00430021002cc11a400b300c1002cc0f9400b30357002cc0d7400b30461002cc100400b3069f002cc037c00b30035022f4008600320021820f800860cc600218262800860882002182cc800860cc200218323800860992002182668008608da002182e3800860b4a0021826e8008608aa002182b6800860ad2002182ac80086026a002180a580086028a0021809f8008600420059823380166089e00598231801660b1e0059803a8016605fe005982d180166045e03088025c00640097041f0025c198c009704c50025c1104009705990025c1984009706470025c1324009704cd0025c11b4009705c70025c1694009704dd0025c11540097056d0025c15a4009705590025c012c00b3058f002cc016400d304690034c04d400d3014b0034c051400d3013f0034c119c00d3044f0034c118c00d300750034c0bfc00d305a30034c08bc06110059800c80166083e00598220801660b320059800a801660d720059831e801660ad6005982b4801660842005980608016606b2005981af801660802005981a38016608ce0059809c80166089e005981348016608c20059834f8016601be0059801a8117a009700190025c107c0097056f0025c110c009704410025c1124009705f10025c1664009700c50025c00040097056b0025c15a4009705750025c0084009704690025c0d7c009700c10025c0d2c009703470025c1144009704670025c1a4c009701390025c04c4009700b30025c113c009706db0025c071c0097042303664008600320021820f800860882002182cc800860c8e0021822a800860ab20021809a800860296002180a280086027e0021823380086089e002182318008608ca00218329800860c46002181868008600ea0021819280086060205a2800cc115400330453000cc124c003305cb000cc12ec003304b7000cc12cc003304af000cc1634003304ab000cc129c003304a3000cc156c00330441000cc1664003305b7000cc12740033049f000cc126c00330499000cc125c00330495000cc12440033056f000cc110c00330449000cc17c400330439000cc10d4003300c5000cc0064004300590010c0084009704650025c01a40097006f0025c0384009700e50025c03a4009701cb0025c073c0097020b0025c0894009706d50025c02e4009704690025c0244009706850025c1004009705df0025c012c017f042f005fc1b44017f03bb005fc0dec017f0697005fc1ac4017f02db005fc0a84017f063702de4012e08aa004b82298012e0926004b82e58012e0976004b825b8012e0966004b82578012e0b1a004b82558012e094e004b82518012e0ab6004b82208012e0b32004b82db8012e093a004b824f8012e0936004b824c8012e092e004b824a8012e0922004b82348012e0c5a004b82288012e08ca004b80628012e0862004b80008012e0d72004b83528012e0ce2004b83218012e0942004b82528012e0952004b82c58012e095a004b82588012e096a004b825c8012e0ab2004b82f28012e08ea004b823c8012e08fe004b82428012e0b0e004b82368012e0b8e004b82d28012e09ba004b82ce8012e098e004b82b38012e0aca004b82ab8012e0aaa004b82388012e02ba004b80b68012e0a0e004b82448012e0916004b82478012e091a004b82868012e0a16004b80ff8012e03fa004b808a8012e0a4e004b82608012e009600bf8216802fe098600bf81e7802fe097e00bf81a6802fe097a00bf8233802fe0dbe07128025c15d4009705310025c1104009705990025c1984009705b70025c15bc009704430025c1124009705f10025c10c40097046d0025c1414009700bf0025c012c01e3042b0078c0ec401e3045d0078c173401e301d30078c07e403ed004b82348012e08aa004b82298012e0926004b82e58012e0976004b825b8012e0966004b82578012e0b1a004b82558012e094e004b82518012e0ab6004b82cc8012e0b6e004b824e8012e093e004b824d8012e0932004b824b8012e092a004b82488012e0ade004b82218012e0892004b82f88012e0872004b82b28012e08de004b82af8012e0b36004b81558012e009606c2805cc15bc01730443005cc110401730449005cc17c401730599005cc0314017300c1005cc02e40165) (ReplayFast.packedGroup 3 0x2d005bc02b4016f0451005bc0d34016f02630320402c60c4600b181c5802c6083a00b1800a802c6000200b18205802c60d7200b18352802c60c7a00b1803b802c60d2600b18228802c6069a00b18191802c60aa600b1812e802c6080200b18131802c608c200b1806e802c6013200b18376802c607b6046e8013c0004004f01a70013401be08c6006f82b6801be0ad2006f8234801be00b2006f8183801be07e6006f800c801be0716006f8311801be08aa006f82ac801be0016006f82d1801be0096006f820a801be0c16006f822b801be0002006f82f2801be08ea006f82fc801be0b12006f8243801be0902006f823d801be08ee006f8029801be083a006f8010801be0ade006f8221801be0b5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99805b802660c46009981c580266083a0099801080266002a0099835c802660d4a0099831e802660ade00998221802660aca009982aa8026607fe009981a680266064600998026802660aa6009982f88026604b20099812e802660872009982d380266080200998131802660552009981598026608c20099806e80266013206ea805bc1074016f) (ReplayFast.packedGroup 0 0x99822a802660ab2009982d1802660032))))
def a11 : List (Nat × Nat) := [(2,0x7883541a00cf04881c4098048), (5,0x1aa0d0067824410e048), (12,0x7f83c01aa071), (16,0x7f83540e2051), (19,0x7283540e206f), (37,0xf107703541a00cf064831811c08b), (44,0xff07483541a00cf04881c40c2048), (52,0x25e0e006a82780a0020), (55,0xff07583801aa0d006782440e2048), (76,0x5801fe0e806a834019e09f04882180e2029), (88,0x12e07f83c41d00d5068033c12208b03700f8052026), (91,0x1fe0f106a833c12203f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8276801fe09ca007f8126801fe08ba007f803b801fe046a007f8013801fe0c5205be8018c0fec006300010018c1a4c006304170018c102c006306430018c1284006304a50018c12a40063058b0018c12b4006304b10018c12d4006304b90018c18f4006305590018c1794006304750018c17e4006305890018c121c006304810018c11ec0063046d0018c171c006305a50018c13740063059d0018c131c006305670018c1594006304df0018c13fc00630031003fc11dc00ff007f0049c01e4012704c10049c100c012701b10049c130c0127022b0049c12fc012703f30049c12f40127014d0049c1474020100718000801c608a200718349801c6081600718338801c60c7a007182fc801c60b1200718243801c60b960071825d801c6096e00718259801c6095e007182c6801c6095600718253801c60946007182ac801c60bca0071823a801c608aa00718229801c60926007182ad801c6086e00718303801c6093a0071824f801c609360071824c801c6092e0071824a801c6092200718043801c602ea0071801d801c6007200718017801c608be007182cd801c608ba00718044801c6004a0071803f801c609fe05aa8017c0004005f06930017c102c005f063d0017c17e4005f05890017c121c005f05590017c1794005f04750017c00bc00e300a10038c16ac00e304ed003f40166085e005981de8016605b60696800ac188c002b0019000ac02dc002b004b000ac11a4002b000b000ac105c002b004d000ac1144002b041d000ac0334002b0059000ac0c74002b006f000ac0f8c002b038b000ac024c002b045f000ac005400e3042f0038c0ef400e302db034b400560032001581c580056016e001580058005600960015823480056082e0015802680056083a0015822880056019a001583118005600b20015818e8005601260015822f80056082a0015803780056054a001581f1800560002001583498005607f20015801080056002a0071835c801c60ce2007182fc801c60b1200718243801c60ab2007182f2801c608ea007182b2801c60aae00718238801c6013200718372801c6075a0071820d801c602ba007182be801c602d2007182b0801c602ea00718270801c60a72007182da801c60076007182d5801c6049200718126801c609e600718038808fa01330471004cc000401330451004cc1a4c01330417004cc188c01330469004cc1ae401330671004cc115401330559004cc109401330391004cc0264015305710054c15d4015303030054c1604015305a30054c199c015304e30054c0024015301530054c106c015301670054c0e1c015301750054c08e4015302870054c00ec015303fd011b40266082a00998152802660c46009981fc802660d720099831e8026608aa009982b2802660ac200998356802660b6a009982a48026608b20099812480266016a009981768026601c60099837680266050204568049c1054012700190049c01bc012702a50049c0f8c012700010049c1144012706930049c105c012704690049c0084012700150049c1ae4012706710049c18f4012705590049c1794012704750049c11e4012705f90049c1624012704870049c120c0127056f0049c15a4012705650049c1a84012700e30049c103c012700990049c11c4012700a90049c0e44012706ed0049c115c012705b90049c11bc012701530049c024c015701670055c1174015701750055c18a40157003b0055c15840157002f0055c14e408f900a9820a802a6000200a98228802a60d2600a98234802a60d7200a98338802a60bf200a982c4802a6090e00a982ac802a60bca00a9823a802a60aca00a98372802a6075a00a980ae802a60afa00a980b4802a60ac200a980ba802a609c200a9801d802a6005e05aa804cc0064013303e3004cc000401330451004cc1a4c0133040b004cc18f401330455004cc15bc0133056b004cc10bc0133061d004cc116401330063004cc01e401330027004cc0264015303ad0054c0f1c0153057d0054c0eec0b7d00998207802660032009981f18026608aa009981c88026606ea00998376802660b7e0099822b802660b0200998314802660d0e045c802cc006400b3006f002cc0e2c00b3041d002cc0c8c00b300590190401be002a006f835c801be0c7a006f82b7801be0ad6006f8230801be01be006f8209801be006a006f822f801be015e006f8055801be08e2006f822c801be07aa006f81c28175200b30001002cc1a4c00b30019002cc0e2c00b30021002cc10c400b3040b002cc1a9400b3063d002cc115400b303e3002cc017c00b303cd002cc0f2c00b30175002cc161400b30581002cc16fc00b30027002cc01dc00b300c9003c40136016e004d8311801360716004d820e80136002a004d835c801360c7a004d82b280136069a004d8191801360642004d820a80136009a0059802c801be04c6006f8230801be01be006f801a801be08be006f833f801be015e006f82b0801be08e2006f82b8801be07aa00a8802cc0ffc00b306a5002cc115400b30559002cc097400b3025b002cc154c00b3054702d1401360802004d832081a120097041d0025c11a4009700210025c0064009705cb0025c12ec009704b70025c12cc009704af0025c1634009704ab0025c129c009704a30025c1154009704530025c124c0097056f0025c110c0097055b0025c05ec0097004b0026c0d34009b004d002cc17c400b30607002cc127400b3049f002cc126c00b30499002cc125c00b30495002cc124400b30087002cc100400b3064103424012e08d2004b80108012e0032004b82288012e019a00688005c0064001700b70005c188c0017038b0005c1074001704690005c0084001700010005c1564001705e50005c11d4001705f90005c1624001704870005c12040017047b0005c1154001704630005c182c001704570005c002c009705a30025c11dc009700530025c012c00b302ff002cc016400df006f004cc16fc01330027004cc02c40133017b004cc026401730451005cc033400d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d000ac1144002b00cd000ac01bc002b03e3000ac0054004b01750012c059c004b01690012c0534004b005d0012c12f4004b04c10012c130c097d0015820e800560032001581c5800560c46001582b7800560886001582d78005600420015805b800560096001582348005600160015820b80056009a0015822880056019a0015803880056088a0015821d80056002a002581928009600de00258152800960002002583498009607f200258205800960ce20025831e800960ab2002582f28009608ea0025823c800960bf2002582c480096090e002582418009608aa002582aa8009600760025801c80096009e002580bf8009600620025823e800960b560025829c800960a9e0025818880096004a) (ReplayFast.packedGroup 2 0x5c00640017038b0005c1074001704690005c0084001706b90005c19c4001706430005c1284001704a50005c12a40017058b0005c12b4001704b10005c12d4001704b90005c11b4001705c70005c1694001704dd0005c1674001704c70005c159c001705650005c02dc0017000b000ac105c002b))))
def a12 : List (Nat × Nat) := [(5,0x3fc1c00d5068033c122071), (23,0x97035407c03b019807c036017), (44,0x2000ff07e83541820bb), (55,0x1fe0f106a830007c020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2781898009e084a002781c88009e037e0027807e8009e060e04628012c047c004b00210012c060c004b004f0012c0ffc004b06b90012c11a4004b06710012c059c004b01210012c0054004b00190012c002c004b00030012c119c004b002b0012c0004004b06df0012c102c004b06a50012c18f4004b05590012c1794004b04750012c11e4004b05f90012c1624004b04870012c120c004b04550012c0fe4004b02a50012c098c004b00250013c1194004f061f0013c167c004f04590013c168c004f047d0013c0914004f063b0013c18d4004f00650013c0924004f04570013c054c004f007b0013c14f4004f06110013c14fc004f00510013c11bc004f025f0013c00fc08b90025835c8009608d200258010800960ce2002580c18009602d2002580b380096039a00258090800960032002580058009607c60025800a8009600060025823380096005600258000800960c860025825080096094a00258254800960b16002582568009609620025825a8009609720025831e8009608da002582e3800960b4a0025826e800960b3a00258263800960ace002582b28009602ba002580ab8009608e20025830e8009609820025802c8009608b2002582618009608be002580cf80096097e0025803180096037e0025825e8009600520025821180096029a002580a780096018e0025836d8009608de00258333800960766045c800ac000c002b0467000ac00ac002b0001000ac1b7c002b0469000ac0084002b0019000ac1ae4002b0671000ac190c002b04a1000ac1294002b04a9000ac162c002b04ad000ac12c4002b04b5000ac12e4002b046d000ac171c002b05a5000ac1374002b059d000ac131c002b0453000ac159c002b0565000ac1414002b00150012c0cfc004b03430012c1194004b04630012c17b4004b01830012c059c004b01690012c0534004b01570012c12f4004b04c10012c130c097d0015800c80056073e00158010800560006001580068005600160015823380056005600158000800560dbe00158234800560ade00158221800560b5e0015835c800560ce20015832180056094200158252800560952001582c580056095a0015825880056096a0015825c800560c7a001582e58005609760015825b80056096600158257800560b1a0015825580056094e00158251800560ab2001582f28005608ea0015823c8005608fe00158242800560b0e00158236800560b8e001582d28005609ba001582ce80056098e0015822a8005608a600158249800560ace001582b2800560ab6001582ab800560aaa001582278005600360015800e80056002600158090800560306001580618005602ce001580b4800560a120015828780056091200158246800560916001582478005609220015824a80056092e0015824c8005609360015824f80056093a0015830380056088a0015821d8005601760015822f8005600b2001582388005602ba001580ac8005608ca00158260800560672001582618005608c60015825f80056029a04bc8009c119c0027002b0009c0004002706df0009c19c40027011b0009c03ec0231000d8233800360056000d8000800360dbe000d833880036023a000d80b8800360236000d8082804620017002d00374000e08d2000380108000e00320003835c8000e0ce2000380018002e066e000b81948002e0746000b81cf8002e065e000b82278002e08ca000b82318002e0016000d803080036007a000d80b88003602ce000d80278003602a6000d81a68003608de000d802f8004a0017038b0005c1074001704310005c1a940017056f0005c110c001704550005c156c001704010005c0334001700490005c1a14001704510005c10ec001702f30005c0bd40017034d0005c195c0017025d0005c096c001705f10005c0f34001703cb0005c10e4001702cd0005c0abc0b790003800c8000e07160003820e8000e08d2000382188000e0d4a000382b78000e0886000382b38000e0aae000380058000e089e00038001800360802000d8066800360092000d83428003608a2000d821d8003607c6000d81a6800360cae000d812e800360be2000d819180036079a000d82a9800360b42000d8168810e2000700010001c002c0007044f0001c19a4000700190001c0e2c0007041d0001c0084000704310001c1a940007063d0001c11540007056d0001c15ac000705670001c00540007002d0001c02b4000703e30001c11440007034d0001c195c000703230001c0c840007005f0001c0f34000703cb0001c1064000701710001c1614000705810001c006c0007001d0001c16fc000703f50001c000c001b04e30006c0034004b05630012c0dfc0625000381f98000e082a000382ac8000e0bca0003823a8000e08f2000382fc8000e0b12000382438000e09060003822a8000e0ada000382b48000e0aca0003823e8000e0b560003829c8000e0006002582b0800960d6a0306800ac0004002b000b000ac113c002b0669000ac0064002b038b000ac1074002b0021000ac10c4002b06a5000ac18f4002b0455000ac01bc002b03e3000ac0054004b034d0012c195c004b03230012c0c84004b005f0012c0f34004b03cb0012c05c4004b017b0012c1614004b05810012c006c004b001d0012c16fc004b00270061400560032001580378005600020015800580056089e0015833480056004200158338800560c7a001582fc800560b1200158243800560ab2001582f28005608ea0015822880056002a002580b88009602ea0025800d80096003a0025801d800960072002582798009609ca05aa800ac0064002b03e3000ac0e2c002b0469000ac0084002b06b9000ac19c4002b0643000ac1284002b04a5000ac12a4002b058b000ac12b4002b04b1000ac12d4002b04b9000ac11b4002b05c7000ac1694002b04dd000ac1674002b04c7000ac159c002b0565000ac059c002b0169000ac0174002b04c1000ac130c002b04bf000ac12f4002b014d000ac053c002b005b000ac118c002b046f000ac0db40ccd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x19000ac19c4002b0643000ac1284002b04a5000ac12a4002b058b000ac12b4002b04b1000ac12d4002b04b9000ac1564002b05e5000ac11d4002b0479000ac17e4002b0589000ac121c002b0483000ac11b4002b05c7000ac1694002b04dd000ac1674002b04c7000ac159c002b0565000ac002c002b000d000ac0054003b001d0012c046c004b01190012c004c004b01050012c0fe4004b02a50012c05ec004b00ff0012c02b4004b04510012c098c004b00f70012c12f4004b04bf0012c130c004b04c10012c041c004b010d0012c1194004b059f023e400760032001d80058007607c6001d800a800760042001d800180076001a001d8233800760056001d8000800760dbe001d8234800760ade001d8221800760b5e001d835c800760ce2001d831e800760b96001d825d80076096e001d825980076095e001d82c6800760956001d8253800760946001d82ac800760bca001d823a8007608f2001d823f80076090a001d82c38007608aa001d8229800760926001d82b6800760ad6001d82b4800760ab6001d82ab800760aaa001d8090800760306001d80e68007602ce001d80b480076004a001d8227800760036001d800e8009e07e6002782848009e07ea002780618009e0a1e002782448009e091a002782458009e091e002782488009e092a0027824b8009e09320027824d8009e093e0027824e8009e0c0e002782228009e08760027805d8009e08be0027802c8009e08e2002780ae8009e08ca) (ReplayFast.packedGroup 0 0xac000c002b0467000ac00ac002b0001000ac1b7c002b0469000ac0084002b))))
def a13 : List (Nat × Nat) := [(1,0xff070035419e071), (5,0xff0788354180020), (6,0x2220e006a83380a0020), (9,0x5382200d506702400c2050), (10,0xff07003540e2020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x218235800860d7200218338800860042004181948010600c2004182328010602e2004180b380106010a01688010c0004004300030010c11ac0043000b0010c0f8c004304550010c10fc004305990010c191c0043061b0010c1aac004306690010c0fe4004300190010c0054004304350010c1adc004304530010c124c004305cb0010c12ec004304b70010c12cc004304af0010c1634004304ab0010c129c004304a30010c156c004305b70010c12740043049f0010c126c004304990010c125c004304950010c12440043063d0010c0e9c004303a50010c0084008304630020c00a4008305bf0020c0d8c008303650020c11bc008304570020c1b0c008300070020c05c4003500298000800a60cd2002981fc800a608d20029822a800a608a600298249800a60b960029825d800a6096e00298259800a6095e002982c6800a6095600298253800a60946002982ad800a6087e002982cc800a60b6e0029824e800a6093e0029824d800a609320029824b800a6092a00298248800a608d60029835c800a60ce2002981bb800a606ea00298232800a608e200298354800a602ba002980b8805a20043043f0010c1664004306470010c10d40043046b0010c036c004303710010c0de40d610019800a8006608d20019800180066087e001982cc80066086a001982358006600160019835b8006607c60019822a800660c8e0019830d80066083e001980758006608ce00198355800660282001980a38006608ca001980678118a002b0003000ac10fc002b0599000ac10d4002b046b000ac002c002b06b7000ac0f8c002b0455000ac191c002b061b000ac15bc002b0443000ac1124002b05f1000ac0004002b00c1000ac0154002b0617000ac119c002b044f000ac1b7c002b002b000ac02cc002b0081000ac0484002b0015000cc107c0033012d000cc04cc003303a7000cc0e9400330465000cc118c00330377035a4005608ce001580158005600020015836f800560ce20015808d8005601de01188001c00040007040b0001c19c40007063d0001c17e4000705890001c121c000705590001c1794000704750001c11b4000704530001c1414000700190001c008400070003000ac0304002b03e1000ac0154002b0467000ac1b7c002b002b000ac00540053044f0014c00a40083000b0020c0104009302670024c1144009305d90024c0204009300830024c04840093001b0024c00e40093003b0024c046c009304e50024c14a40bd500418014801060032004180018010607c20041802a8010608ce004180158010600020041836f8010601820041821080106004200418205801060ce20041831e801060bf2004182c480106090e004182ac801060bca0041823a8010608da00418229801060ad6004182b4801060a0a004181ac8010606b60041819e801060682004181a58010608ca004182318010608a2004182f680106024205d88014c00540053044f0014c0064005300030014c0f84005304210014c15ac005305690014c1004005306fd0014c0d6c0053034b0228400560032001580018005607c200158060800560842001582b5800560ad2001581a2800560c2e001581ac800560802006e8001c0084000700190001c00040007040b0001c18f4000705f90001c1624000704870001c1564000705e50001c11d40007056f0001c15a4000704690001c000c002b0467000ac1b7c002b002b000ac0054005304010014c1a14005303e30014c00940053044f0014c0074005301210014c0494005301270014c0124005300d50014c00a4008300770020c0104009705ab0025c139c009704ef0025c015c009700530025c1174009704570025c182c009702bb0025c105c009705b90025c11bc009701530025c063c020100418000801060082004b827a8012e00ca004b82818012e036a004b822c8012e0c3a004b830f8012e02ba004b820d80452009300190024c0084009300030024c0054009304010024c11a4009306850024c00940093044f0024c0074009301270024c0a94009303e30024c119c009306a50024c1564009305e50024c11d4009304790024c17e4009305890024c121c009304830024c172c009304bb0024c12dc009304b30024c12bc0093058d0024c12ac009304a70024c128c009304550024c114c009304930024c15bc009304430024c156c009305570024c10ec009302f50024c17c4009304390024c181c0093049d0024c127c0093049b0024c1264009304970024c1254009304910024c18b4009304510024c00c4009305a30024c11f4009302450024c00fc009302490024c18e40093033f0024c0fd4009304650024c08fc0093010b0024c18740093015d0024c066c0229003f822a800fe0ab2003f82d1800fe08a2003f8352800fe0a7a003f8308800fe0592025e8018c11440063056f0018c110c0063043b0018c17c4006304390018c1a94006303e30018c113c006302a50018c0bcc006304550018c156c006305590018c1554006305390018c090c006300270018c095c0063054b0018c16f40063024b0018c093c006306370018c0d0c006303f3011a4009e08a2002783528009e0aaa0027812f8009e055205ce800ec119c003b002b000ec0004003b06df000ec19c4003b001d008d400960b960025825d80096096e0025825980096095e002582c6800960956002582538009609460025822a8009608a600258249800960ade00258221800960ab60025832a800960092002582488009608760025824a800960be20025824b800960c0e0025824c80096093a0025824f8126a003b0419000ec00ac003b0643000ec1284003b04a5000ec12a4003b058b000ec12b4003b04b1000ec12d4003b04b9000ec1564003b05e5000ec11d4003b0479000ec17e4003b0589000ec121c003b0483000ec11b4003b05c7000ec1694003b04dd000ec1674003b04c7000ec159c003b0565000ec0a94003b00f7000ec12f4003b04bf000ec130c003b04c1000ec041c003b010d000ec1194003b06f3000ec08ec08f9) (ReplayFast.packedGroup 3 0x4bb0003c12dc000f04b30003c12bc000f058d0003c12ac000f04a70003c128c000f055b0003c16dc000f049d0003c127c000f049b0003c1264000f04970003c1254000f04910003c191c000f061b0003c1ae4000f06710003c18f4000f01670003c05a4000f06c30003c0214000f046f0003c1194000f033f0003c0ce4000f031b0003c113c000f001b0003c118c000f03ab0003c001c0083036f022b4008600320021800a8008608d20021822a8008608a600218249800860b960021825d80086096e0021825980086095e002182c680086095600218253800860946002182ad8008600060021821f800860b32002182db80086093a0021824f8008609360021824c80086092e0021824a800860922))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x783388001e08da000782298001e0a0a000780038006e0306001b80098006e067e001b81a18006e08ca001b82f68118a000f00010003c0084000f04670003c1b7c000f00150003c0064000f000d0003c11a4000f00030003c10fc000f05990003c10d4000f046b0003c002c000f06b70003c0f8c000f04550003c114c000f04930003c172c000f) (ReplayFast.packedGroup 1 0x1e0042000782338001e0056000780008001e0dbe0007800a8001e0032000780068001e08d2000780018001e08d6))))
def a14 : List (Nat × Nat) := [(1,0x3fc1aa071), (3,0x7f83541a2020), (10,0x7f83841aa020), (12,0x7f83540a2020), (14,0x14e078835419c0c105002440e2050), (16,0x7f835419e020), (18,0x6a8184042011), (19,0x6a82e41660a004d023810c01e), (20,0x7683ac1c00d50380140040011), (24,0xff07883541820a0045810003c010), (31,0x6a82f41660a0047022811201e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3000ac11cc002b0671000ac0004002b0451000ac034c002b0683000ac1ae4002b0013000ac084c002b020d000ac0034002b020f000ac002c002b009b000ac104c002b0429000ac05d4002b00e7000ac001c002b0469000ac18f4002b02eb000ac0b9c002b00e3000ac0054003306a3000cc078c02cd001380068004e000e001382348004e08a2001382b78004e08860013800980066088e00198222800660b320019821d80066087e00198021800660032001b80348006e083e001b809a8006e0296001b80a28006e027e001b82338006e000a044e800ac10fc002b000d000ac001c002b0469000ac107c002b0707000ac052c002b0145000ac04fc002b000502274004e001a001380038004e08d2001380018004e08e6001380008004e08a2001380698004e0d26001383388004e0b960013825d8004e096e001382598004e095e001382c68004e0956001382538004e09460013822a8004e08a6001382498004e0ab6001383038004e093a0013824f8004e09360013824c8004e092e0013824a8004e0922001383168004e00720013800a800ea001b00030006c11cc001b00010006c1144001b00d30006c1a4c001b06830006c1ae4001b06710006c190c001b04a10006c1294001b04a90006c162c001b04ad0006c12c4001b04b50006c12e4001b046d0006c171c001b05a50006c1374001b059d0006c131c001b056f0006c110c001b05670006c1594001b04410006c1124001b05990006c17c4001b00b30006c10dc001b00830006c0864001b020f0006c0834001b069d0006c1174001b059b0006c117c001b00a50006c07d4001b00370006c1304001b051f0006c130c001b04bf025e4001e0006000782398001e0002000782288001e01a6000783498001e0d060007835c8001e0ce2000782b78001e088600078003800360016000d8009800360072000d801d80036002a000d822380036088a000d821d800360032000d8040800360432000d80068006e041e001b81068006e05d2009a800cc000c00330473000cc0004003300d3000cc1a4c00330683000cc102c0033063d000cc01dc003300c9003c4005600060015823980056000200158069800560d26001583418005608160015835c800560ce20015831e80056086e0015800a8006608be001982cd8006608ba00198046800660112001981068006604320076800ac000c002b0473000ac0004002b00d3000ac1a0c002b06b9000ac19c4002b002f000ac0294002b021901074004e08a2001380038004e0016001381f68004e0006001382398004e0002001380698004e0d060013835c8004e0ce2001382b78004e08860013801e8004e0426001381078004e041a001382148004e0136001380068004e05d2001381718004e08760013833a8004e0d02001382f88004e08ba001382cd8117a001b04510006c001c001b000b0006c0fb4001b04210006c000c001b06710006c15ac001b05690006c159c001b05650006c0d64001b035b0006c107c001b006101a74002e0006000b82398002e0002000b82288002e01a6000b83498002e0d06000b82058002e0d72000b83388002e0c7a000b82b78002e0886000b821e8002e08c2000b82f88002e086e000b80058003600ee000d803c800360bae000d80648003608be000d807380036006a00de8005c15bc001704430005c10f4001705f10005c10dc001704610005c000c001704730005c0004001704510005c034c001706930005c1ae4001706710005c18f4001700830005c03b4001702190005c00ec001700df0005c01cc0017009d022f4001e0b960007825d8001e096e000782598001e095e000782c68001e0956000782538001e0946000782ac8001e0bca0007823a8001e08f20007823f8001e090a000782c38001e08aa000782298001e0926000782ad8001e0aae000782aa8001e0dfa000782278001e0c8a0007830b8001e093a000782308001e093e000782d88001e0936000782488001e09320007824b81252000705cb0001c12ec000704b70001c12cc000704af0001c1634000704ab0001c129c000704a30001c1564000705e50001c11d4000704790001c11fc000704850001c161c000704550001c114c000704930001c156c000705570001c1554000700030003c10fc000f046b0003c1664000f05b70003c1274000f049f0003c126c000f04990003c125c000f04950003c1244000f00070005c002c001b044f0006c0034002704510009c18b4002705b10009c11a4002706170230400360016000d822780036000e000d8200800360ade000d8221800360006000d821f800360892000d82f8800360872000d82cc80036086a000d8235800360d4a000d822a800360ab2000d82ab8003607fe000d80068004e08d2001383428004e0bbe001381f18004e0d6e001380188004e05ea001382d18004e048a0013801f8004e04920013831c8004e067e001381fa8004e0522023e8006c001c001b04010006c000c001b046b0006c15ac001b05690006c1084001b03e10006c0d2c06b5000b80038002e0802000b80018002e08d6000b82b58002e0ad2000b80128002e0dfa000b82348002e08a2000b81f08002e0696035a8003c1154000f04530003c124c000f05cb0003c12ec000f04b70003c12cc000f04af0003c1634000f04ab0003c129c000f04a30003c156c000f00030003c10fc000f05990003c16dc000f049d0003c127c000f049b0003c1264000f04970003c1254000f04910003c11ac000f06470003c186c000f04350003c002c000f05df0003c0f8c000f06b70003c0054000f04690003c0064000f00210003c119c000f000d0003c001c002703a70009c0e940027001b0009c00ac002702630009c113c002700130014c00a4008301830020c16fc008306c30020c0d8c08dd002b801580106000200418205801060ce20041831e801060bf2004182c480106090e004182ac801060bca0041823a8010608a20041803480106015a05d8800dc1a94003702f3000dc0bd40037027f000dc0a4c0d61) (ReplayFast.packedGroup 4 0x17042d0005c101c001704210005c001c001703ff0005c0004001700030005c11cc001706830005c1ae4001706a50005c19c4001706430005c1284001704a50005c12a40017058b0005c12b4001704b10005c12d4001704b90005c1564001705e50005c11d4001704790005c17e4001705890005c121c001704830005c11b4001705c70005c1694001704dd0005c1674001704c70005c159c001705650005c1554001704110005c0b64001702db0005c1164001704710005c0194001701ef0005c11f4001705ab0005c1304001705390005c090c001702570005c139c001704ef0005c014c001704c30005c173c001705a90005c0974001702d30005c115c001704bf0005c0acc001703550005c182c001704bd0005c1a8c001700090005c105c0017013d0005c054c0017018f0005c0764001701010005c087c0419000782b78001e0886000782288001e001a000780038002e08d2000b80058004e0d0a001380218004e00260015821d80056088e04448005c15bc001704430005c002c002b0013000ac111c002b0445000ac1664002b0015021d4004e0006001382398004e0ce2001380008004e08a2001380698004e0d060013835c8004e00260019810980066041a0019800680066041e0019804d800660d2600198205800660c7a001980418006600f20019821b800660022001980518006608b20019816c8117a002b))
def a15 : List (Nat × Nat) := [(1,0x1fe0d5), (3,0x1aa09e), (5,0x4001e20d506082f41760b805002440f607103080f8056027)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb830b8002e07da000b82278002e06b2000b83348002e083e000b819e8002e072a000b81a08002e0666000b82328002e08c6000b82338002e0bda000b81108002e041e000b80078002e085a000b81738002e002a070e8004c15bc001304430004c111c001304450004c10ec001300d90004c035c001300d50004c1664001304410004c000c001304730004c1ae4001305cb0004c12ec001304b70004c12cc001304af0004c1634001304ab0004c129c001304a30004c1564001305e50004c11d4001304790004c11fc001304850004c161c001304550004c114c001304930004c156c001305570004c1554001300250004c011c001300450004c113c001304890004c12340013048b0004c123c001304910004c1254001304970004c12640013049b0004c127c0013049d0004c002c0013000f0004c089c001302290004c0024004303eb0010c0fa40043046f0010c11c4004301d10010c004c004301fd0010c0804004301630010c026c013d000982b780026088600098223800260b320009822080026088a0009821d8002601aa0009800580026001e0009811080026004a0009822780026054a0009821f800260802000983528002605fa00098004800860036002183838007200370411000dc003c00370219000dc113c003702a5000dc001c003703ff000dc000400370003000dc11cc00370683000dc102c003706a5000dc18f400370559000dc179400370475000dc11e4003705f9000dc162400370487000dc120c00370337000dc195c0037024b000dc006400370077000dc01f4003704fb000dc11f400370539000dc095c0037002702e940066089e0019815280066000e00198000800660ab2001982f28006608ea001982fc800660b12001982438006609020019823d8006608060019800c8006e08ba001b815d8006e003e001b822b8006e00a60476800cc113c00330007000cc000400330559000cc179400330475000cc17e400330589000cc121c00330481000cc11ec00330051000cc015c00330457000cc18ec08ed001382208004e087e001380cd8004e033a0013830f811620013000b0004c15bc001304430004c111c001305990004c1104001300030004c11cc0013045f0004c00240027042d0009c07c4012d0009822f800260ade0009822180026088e000982cc800260882000982228002608760009806a80026001600098007800260452000981108002604360009810c80026004a000982278002601ae0009821f8002608020009800080026000600098239800260d0600098205800260d720009831e800260ab2000982f28002608ea0009823c800260bf2000982c480026090e00098241800260ce60009823e80026002600098217800260032000980ff80026036e000980cd800260012001c800cc00940033044f000cc11040033043f000cc100400330165000cc057400330009000e4004e0006001382b78004e0ad6001382b38004e08e20013804b8004e0baa001382c18170a001f00010007c000c001f04730007c1a0c001f06b90007c19c4001f020f0007c026c0419000b82b78002e0886000b82238002e088a000b821d8002e01aa000b80008002e0006000b82398002e0d06000b835c8002e0ce2000b81758002e05ce000b80058003e0432000f81068003e002a000f82148003e08e2000f83408003e05b6045e8005c15bc001704430005c111c001704450005c10ec001702e70005c0bac0017055b0005c172c001704bb0005c12dc001704b30005c12bc0017058d0005c12ac001704a70005c128c001704550005c114c001704930005c155c001700450005c1234001705590005c1794001704750005c11e40017047f0005c1214001705870005c1554001700470005c12240017048b0005c123c001704910005c1254001704970005c12640017049b0005c127c0017049d0005c1664001704410005c00940017044f0005c0a94001700d70005c03540017043f0005c1004001700070005c0004001700030005c11cc001706830005c102c001706a50005c18f4001705f90005c1624001704870005c002c001f03f70007c1b7c001f04670007c0cdc001f02490007c092c001f03f50007c003c0027045f0009c1844002704e30009c08e4002705ab0009c1164002704eb0009c018c00f9000f80038003e0c7a000f816c8003e05b6000f822c8003e08e2000f80ce8003e002a000f810b8003e0026000f80368003e02ba000f800781192002b0001000ac000c002b0473000ac1a0c002b06b9000ac19c4002b0643000ac1284002b04a5000ac12a4002b058b000ac12b4002b04b1000ac12d4002b04b9000ac11b4002b05c7000ac1694002b04dd000ac1674002b04c7000ac159c002b0565000ac083c002b020d000ac07bc002b0429000ac1304002b06a3000ac130c002b01d9000ac12fc0979001382388004e08b20013835c8004e0c7a0013810b8004e0452001380358004e0a2201fc8005c15bc001704430005c111c001704450005c10ec001702e70005c0bac001705990005c1104001700250005c113c001702a50005c035c001700d50005c10fc001704010005c0004001700030005c11cc001706830005c102c001706b90005c19c40017063d0005c1564001705e50005c11d4001704790005c17e4001705890005c121c001704830005c01dc001700790005c002c0027020f0009c0884002702290009c00340027045f0009c0b64002702db0009c1164002704710009c0674002700650009c07fc0027047d0009c05940027015d0009c00240039000d8227800360882000d821f80036000e000d8000800360006000d8239800360d06000d8338800360ab2000d82f28003608ea000d823c800360bf2000d82c480036090e000d82418003600ce000d80318003608fa000d82d58003608b2000d829c800360486000d811c8003609ce000d8277800360c3e000d833b80036027e000d808c8119a001700030005c11cc001700010005c002c001b045f0006c07c4001b00630006c187408b1) (ReplayFast.packedGroup 3 0x5690012c1414004b06690012c0094005304690014c0fb4005303590014c107c0053033d0014c0d04005303330014c1194005304630014c119c005305ed0014c0484005302210014c002c001d002180018008608e600218000800860196002180688008608be002182cd81172001704370005c0004001700030005c11cc001706830005c102c001706b90005c19c40017063d0005c01e4001700110005c083c001700a30005c1164001702d9022f4002608020009800080026000600098239800260d060009835c800260ce2000982b7800260886000982368002608a6000982b5800260ad20009828280026088e00098222800260b320009821d80026087e000982208002601aa000980048002e08d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298256800a609620029825a800a6097200298236800a60b8e002982d2800a609ba002982ce800a6098e002982b3800a60aca00298233800a60dba0029808d800a601ee00298293800a6097a00298260800a6098604be8012c0024004b00210012c1004004b00010012c000c004b04730012c1a0c004b06710012c11b4004b04530012c15ac004b) (ReplayFast.packedGroup 1 0x298000800a6000600298239800a60d0600298338800a60c8600298250800a6094a00298254800a60b16))))
def a16 : List (Nat × Nat) := [(4,0xd90354182021), (5,0xd985f825c0d506082f407c00e), (6,0x7c429c0d505802800c203b015809c02000e), (7,0x2fc0f106a830417803e), (9,0x1f106a82440fa06d), (10,0x2fc10006a82e00fa03e), (12,0xf106a83401820b905000f804e010), (13,0x1e20d506783041780bb05c828007c010), (16,0x6cc1aa03f), (18,0xf106a8304042011), (20,0x29c100078835419c0b005002440f600e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5170013c074c004f01ef0013c07540a25001780008005e0cd2001782278005e000e0017836f8005e08ce001783488005e0842001782368005e0b8e001782d28005e09ba001783318005e098a001782208005e0b32001783308005e0c8e001782648005e099a001782688005e09b60017826c8005e09aa001782ef8005e086a001782358005e00420017821c8005e0006001782398005e0d060017835c8005e0ce20017831e8005e003e0017820f8005e0656001781988005e08ca001782318005e0cd6001780e78005e044a001781068005e0d320017822e8005e054e0017815e8005e0552001782378005e002e002780a9805b2003f0001000fc19a4003f044f000fc0094003f03f7000fc0924003f024b000fc007c004f027d0013c0a440d610025815080096053a06b0800fc103c003f0001000fc19a4003f044f000fc0fdc003f0007000fc1a94003f055b000fc1554003f0249000fc092c003f02f5000fc09f4003f02c7000fc0b0c003f06b1000fc166c003f02390308400660012001980108006608720019820080066000e001981ff800660002001983528006608aa001982ad80066011e0019801280066089e001981528006600160019817d80066001a001981fb800660dbe0019823380066066e0019800d80066049200198125800660b7a0019830880066054e0019800f800660a9600268006c0084001b000b0006c003c001b02190006c023c001b044f0006c0a94001b06a50006c0bd4001b02fb0006c0004001b00030006c11cc001b06830006c102c001b063d0006c01dc001b00b30006c0064001b05990006c0e7c087d000b82278002e0c2e000b82348002e054a000b80108002e0002000b80018002e08e6000b83418002e0816000b831e8002e0016000d810c800360442000d80148003600ee000d803c800360166000d8008800360b32000d822c80036001a002f816c8117a005304130014c113c005302a50014c023c005304390014c001c005303ff0014c0004005306a50014c156c005305570014c1554005303f70014c1b7c005304670014c0cdc005302490014c092c0053003f0014c14e4005302390014c152c005305cf0014c009c0053059b0014c0bcc005303e9016e4002e089e000b81528002e011e000b821c8002e000e000b81ff8002e0002000b83528002e0056000b81798002e0016002981fb800a60dbe00298233800a6066e00298124800a604960029801f800a60a72002982a58009a0017002b0005c19c4001706b90005c000c001700210005c11cc001700010005c1a0c0017020f0005c023c001704390005c002c005301210014400ae0006002b8239800ae0ce2002b8010800ae0002002b8341800ae0d72002b8106800ae0852002b81f5800ae05ca002b8237800ae0d02002b80ed800ae08be002b82cd811720053044f0014c0a94005300070014c0ffc005306a50014c0bcc005300290015c0cdc005706570015c09240057024b0015c00fc005705390015c152c004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4010004c0004001300030004c11cc001306830004c1ae4001306710004c198c001304c50004c11b4001305c70004c1694001304dd0004c136400130009000cc0084003300190012c1104004b046b0012c1664004b06470012c1984004b04c90012c1334004b04d10012c1354004b04db0012c005c004b00b30012c0864004b020f0012c0834004b06990012c10a4004b045d0012c166c004b045f0012c1a04004b01f30012c0af4004b04d70012c11bc004b05750012c075c099d001782208005e0b32001782ef8005e086a001780108005e0c0e0017821c8005e000e001781ff8005e0006001780008005e0d72001783528005e0ab6001782ab8005e0aaa001781fb8005e0cd20017836f8005e089e001782338005e0d22001782108005e004a0017800b8009e05e60027817d8009e05c2002782098009e07e2002782158009e004e00298124800a604960029801f800a605220029829c800a60a960029816e800a60b3605ce8013c11c4004f04210013c11b4004f05c70013c1694004f04dd0013c198c004f04c50013c1104004f05990013c1984004f06470013c1324004f04cd0013c1344004f04db0013c1364004f04d50013c11ac004f00010013c000c004f04730013c1a0c004f06b90013c19c4004f063d0013c15bc004f05050013c107c004f032b0013c0cc4004f04650013c118c004f019b0013c0574004f066b0013c073c004f020b0013c0894004f016d0013c07f4004f01ff0013c0834004f) (ReplayFast.packedGroup 0 0x1982ba8133a0013))))
def a17 : List (Nat × Nat) := [(4,0x354182021), (5,0x6cc1e20d506082f4140010), (6,0x6cc1e20d5060828002000e), (11,0x3660f006a830414000f), (12,0x9981d6066), (15,0x1b306a83401820b9052828008000f), (21,0x6cc2fc10107883541820bd)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<918 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<918 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<918 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<918 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<918 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<918 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<918 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<918 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<918 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<918 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<918 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<918 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<918 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<918 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<918 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<918 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<918 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<918 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<918 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<918 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<918 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<918 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<918 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<918 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<918 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<918 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<918 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<918 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<918 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<918 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<918 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<918 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<918 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<918 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<918 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<918 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<918 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<918 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<918 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<918 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<918 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<918 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<918 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<918 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<918 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<918 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<918 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<918 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<918 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<918 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<918 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 1, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<918 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3265) : outRef i%2≠0 → outRef i/2<918 ∧ newAt (outRef i/2)=i := by
  by_cases he0_26 : i<1664
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
    · by_cases he13_19 : i<1216
      · by_cases he13_16 : i<1024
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
      · by_cases he19_22 : i<1408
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
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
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
      · by_cases he32_35 : i<2240
        · by_cases he32_33 : i<2112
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
        · by_cases he35_37 : i<2368
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
    · by_cases he39_45 : i<2880
      · by_cases he39_42 : i<2688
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
      · by_cases he45_48 : i<3072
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
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3265 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3265 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3265 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3265 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3265 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3265 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3265 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3265 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3265 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3265 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3265 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3265 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3265 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3265 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 22, newAt (896+i.val)<3265 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<918) : newAt i<3265 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_7 : i<448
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
