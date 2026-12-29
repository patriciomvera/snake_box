import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x26012ec974bd05e42f1f95eb411ba8dd933837c1ce0e15466a324e428ed46e26251e89704b6a3012c28944aea244eb84853b89db08e846d39e1184e5845d39231418b0ce864a7c22e1994846622e32688a845222711317b41fc0f907a975c1e25d32e783bc1dc0ed else (if page < 2 then 0x5a31dc4f827c05a02cf4ede7a258f9dadd6aeb43d02c79e947b13d82cc5e8cf453d7acc0f38b1d74df2ccc24a0c30c199548865b5211969c6ea41e7173579889b42cf9638b1e5942ee97a8bb89e271738c1c57cc32721394a004ef51f2f45471cc2e5811a490c471 else 0xa4851028614009f84f232013b8c773ef9e3ce4e6bf31b9688d446b23891b88d9704bec927ce00803bea60869427d5400f956884448bd49ad0d776b2a259afc8907a8a249accfdc6bb3d2e033008651218991500664fb2790c2ec1760322592aebb7ecb251d72681)) else (if page < 4 then 0xe8ef457a0d4508bb1690b645a52d617f7a1dcad9f8cfa3a29ce7e64f2dca1a50f288949e3c45412a2744fa09cd9e5b129093049d26646849952c7263c6725932c2e81f3cb9cbcd8e63f2d478e3c81e60f707a31df14f0a745391e014dc7585291d1149c7439db192 else (if page < 5 then 0xaa0d35129750ba9e4eaea8089f9db4ed695089ca534eaa7614a4a91d1490e3340a89a1cd0d9349a27d13267f449a7d4d168908133f6204101f28d3f5ca2d00c8053f3d11500927d4059fa694280a941a00e4f9439e95737397263731598cccec6758f399ccce53ef else 0x9e05815b4f3bde60596ecab651605b33a6bacbc662b2ed99335766257e999163fe69483d6e2ba0952adbd7292a05b758a572529f5c7ca6e5355f85b6ae4653b29cb01f4bfa57d25e8ff45fa11cffe7b73a79bbccce5d247d24492f494a49e9b294da8a25329a694f))) else (if page < 9 then (if page < 7 then 0xe6ff33b978f8ba633e81f1af987ca5cadf74fb6ba13ee2c61cae7843d8dee74b37b23dc2963607a57dc61db345c76c3ba68b6ed77705ca9dd145976b5163a69d2ce937483a31d09e75737b99bcbb6f4b7edbe6dedb0c585ec9b6166cdb665b2ada59e23662cf0daa else (if page < 8 then 0xae944f2bad6fc894c4daba95d8b815ec3a7bd3be9bf4a7a37ceca9640de06d03581a412e09104aaa25d23a79d3ae9b746b9c0ff0a813fddfeaff3807c04aa35014a8ed96202f520b2d4056a3d659b975f19fa4fe1a7f74e7a6bd31e96f49fa43d19e8574079f1ceb else 0xc90296323fadbd65a7e719c9f7c66e3313ed8cbc6527eb5898c9d61e8f72a070c3869cb4e1c71d38b209504867ec8819f742067bd066437219a08d03e42cc1060330162ccc0d9eec58e2c0c0a604cf5180715f8aec56c4ae2715d5891c50abb9125898574224f134)) else (if page < 11 then (if page < 10 then 0xd1dbf1b5f5a33d1d6be76c1a37d7aed7f6ecf2979ebcd1e54f2e7bb3de75d1a15d0ce84f431ae5d0d678dd08e7a73fe7cf5a5b63cfbeb473e3b5269434a5a7ad34ce36717621ae1ccf31398c2c59d87afa361bb0c55f2afd582ace5632ed35c5924c9164854b3ade else 0xc686edf76da7d866c35a1a70d1867c5422a714e8aac53e2a31568a9455373303a81de99e0a3b35d99e9af671b79d346cd3723b77dcd3fe9ffaffb80f694604301cd8fc08f4abb24d286da363db23db3ee3df46fc47e468d5f87a3cd7de8d3473af7db268e35ecfcc) else (if page < 12 then 0xe22d26290948ad0ff0aa837427a1251828bf9fcde268067f5c2be14709e7113999c84f2f3a53c9ce7e7477ef9cdccfcc4e62932298dcd937e92dadfaefcb2b923991d490647d2b995c4ade5612b48fa47cf25d92dde964af253bca8dbe3571a91bbc69ef031a3bbb else 0xad656cab5b5e7af25796bcd5e8e3154d2aa1a6faa9e9c6a9da6de097052aa3c43aab69cf82ba70e2270478a9505a84541ea4da59a94696ea49c04a92f01f4b5c39e01f01b871c52e1bd33f487a49d216fa29e3a46d206f9748bc35d24690748fc40df36913869be3)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xe505c7ae61734db66daee6db71e1f71db6e1c3de4ced16dcf6eeb765ba6e1970ab87f08783fc81e10708b90166ab42da0ed15c1be0bf1ef913666d947026cc1b27b346cbb819b2ae0471cecbf664d96f21ec27611b0858f2c7baffd7f6c137dbb00e386faf8f1a81 else (if page < 15 then 0xc21e14b743c63dd1f1938cdc92c2ae15f0097ffbfedff2ff57fbc05e03301f80dc086e6f027c5cc09605702f80ec08e05373dc5de2ff2430317cadcaf163919c9ddc1deb6f4b7a4bd1de86f797bdbddf13b717c4fe42728ae9974edbef1236f9b7eba96e0b893c9b else 0x2f91790bc65dfc2ee13f94dca3e50f27adf5671e3ff19f8c3c59a68d272871c26e074cd77e1bdd8e5c6061dbba0800ee11e7ee977156cbf633b095766b6b44c640cf2750b0b7858dd46187755baddd7f1af92bbaee356ec38d9bb1e36f25f94984dc24611f08d845)) else (if page < 17 then 0x89644a224311a88bc45620f10588043fa1e30ef8264025ebeeec765391dc7edb166933459a0cc665f32a97c8bdd5d52ea174cba55d1ae316feb775b22d796b8b2b5802bc14949ed410a07d0328083fe9fd8fc07d83ca9e1cf0c7813bb9dd0ec675f3369988cbe600 else (if page < 18 then 0x349dd66d445672b29590ac73262b14930ac309e2afb9ccabcd462ae2b80ab5827beeda7c899574225d1ea8244492244c3c88f24b222c5be136f1f221b9c4884441625ab7c87d98c4cd1caf30e56bb7ed9fabaf3ba9444a0a4f526b93549a63df14589ec4ea26b12e else 0x72c395dca6e507273931c96e4968ab44da24d0f68333fd9fccfd67a33c99d6cea66e3369870c2f615b095836c1960a3035812c025fd2fd17daa985482a1d50aa8354029f94eea6e535a9a94d0a61c175ab932b5b64ca525132699179d3a2931ed494c61b34d54695))) else (if page < 22 then (if page < 20 then 0xb47d58aabb46ba34d1a28cb463a03d01a8074019fecfee6f33789bacdbe6d336797ccbda5e32ec973cb9a5c121690a484e42520e90348164051fe8b545a62cf165841c2020fd07b83a41960c506082e4169e30f13786bc2de14f07781bc09e02efd731b981cbae5a else (if page < 21 then 0x1fe133898a4b61fa9530a5e3f62579548a7852e10b08484204d126092cc9620d606a034487e3ff1fc0fdc18c0c306087e83f01f613188d845a214108883c2440fa07983541a60d00600ab02a628e12908683f6136087836418e044eb9f59bac3d5dbe6dd52d2d693 else 0xb8dd90ec115fc9694b3e7e74f99eac9d64e733c99dc98674d3a5933ccda2c91635ed38e97a8fdd5ec38e5fb6e0758a2c4d90ec8657b3585ac0b0263e26253109433ab9d510b885a44722351306592ec9762a00fe445021c90cc8589f0b8912a8e124a4a4f0816403)) else (if page < 24 then (if page < 23 then 0xda46a17507969cb3e59736b9aecb0e74f3979a0ce5670720f905cd6e69314b8a3228e64731b986cb3658f12d892c7b63cb24b911c87e4132058f5c67e2d31658a2c5062472118f9c6462ab13387772139167ed7195f1cb563d7606526a7b93e49f1afda7c235b5f7 else 0xe29f14783dbe2df08003803bdee08703f7bfc00dc96c4f6b1b12dabee3b68faf4d79ec73637af0d98ebc7635a84d1868bf49ba4bd14e98f4c3a2cd36670b381a12d08e6fb4c5a0fd2b67c33df970dc9e64b31da72d35662f4b9a54cc5675b4959dbcece7573a9934) else (if page < 25 then 0x6e8daf52d8405921b7c9594ce986bc39951872139b2a65e332174953532dd16eb0933fa692242338a1cd40073126f0b76589e39fa592e79574b27400ed6f935b15d8c6ffb62fbfde44721b5d3aeae3cf1df791c74d6af1c78dfc8be3ef1eb8ebc72e376fe37f5c2d else 0x2bb55e9fdaf435cd3e69cf75175a42418aeb4c2242a48284d0a88660ca4583975cbd51b1a3169c9bd559e90d662b2e547deb37807c831b4b73802a04cbf1cc994679416008dca7fca4c21d87296f62c23be08b978569e5e59f90ce6f8e4c3ab51fd48dc3908fccf9))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then 0x9344cba140574888b0a9a9f0ad91dabd5704f965044e924ac3891d9e5d2d715c17c342087c945d32abf5638562562b678ab277f31af5e9cb0d774592d57aab4de647637b0c886e220e1065523644c253df72f986dcbfdea3097a3138e4e6b3bad8b7c88e645ef97e else (if page < 28 then 0x74ad3e24b325aae7613bae3d6feb775b3ad7d69eb2f593ac1d5ceacf54faa5d4fea5617123b5bbad40d852182c64908b17082fe5b728b206d88c14b100115d24fa4d5a6991848b28553e4af1a70f7995e41d04da04d05e315ac74e1d65ae97fcf42b6925f2128948 else 0x1da2b88c8581952999def6763e924a5e12e2426212908942004d22f06285842c31648b2c5801a00d1067032e1960d0867833419d0d1865434a1a403301800b605a032819df0150950ea4e2e462d0217955c00e01b0ad3559aae9864c2260d11485742b1cedface96)) else (if page < 30 then 0xa209eda6f86983501a5cd246969c63620df50902cdbb7161b998a1f2a871ae2093be9decb6743c849e358a564743ac660cdc0278a809efb304123c37e385b3c56d0c4d0ca4790d034d9bde194728393bf98f7158e1abbb1afd88d2c1ae0deb3597dabde9f195a360 else (if page < 31 then 0xb79218c506a8f2b940b44de10abf8c2f56130e184d189c48e0780046c1c76f5703b3b1f612d5a4c610991344dc66bce2f0ecae697341c0b0f2e7e6b7c8c595f40e90e21771802501dc83aa63a4f318755b32eccb7c54552dae0c1c6ef1398a2642162a3243120cc2 else 0xd38dc59803bd3aa8ab60e02b0a46425dd792f2ad3ed2c834a460ca10cdb34432307b71e0d706c847d7021690818e6359164d57c8472c4213193153b2b22e520fb151cc647283f4be255ce13272acc221459e332cac642487e76141f90d76df193748d58b5b659cc))) else (if page < 35 then (if page < 33 then 0x92c0d882276f9b7b62af0f063d17f0ad67a169e2560d1d33e01c7289731b8090f2db1d32ee443459e4a849559516e155aaade436cb938417068ee07e1bc0a3c8fa0da869886123d62d4395d5caabbfc8a288702a5a11c6ca1787aab5f5e98c3843199887661d456f else (if page < 34 then 0x36c66147dd6ca4b4c1d6bbcd7aaf038886a6b167041795c1a6dcca54e880f45a2ab583df08947907b34d83b413ac4e2b018a21000700448c46049cb5db71a62ab5c12d4bd2a130d42f084d58b8ef763babe8207c49520f742ba4110ae52263d2b9fb5a22a5150953 else 0xaddec46a51c020337dafb6439b7006a001885515f363addeeb0741d08464e11acbd8d7c4332536350e5ab2f0d91c796707223cd9025236dc4914241de4e79e5c51da98421590ab1db0f8ee80b8605b493eb36abb040d62b27cd0ab17db6167562bb3aa45b0d84e7)) else (if page < 37 then (if page < 36 then 0xac85b861ea74114793c5eb6a6039cdff880f977660d3119430c1d3bd6e595c47327b9d86188450ac2429e881599a81c0635db0bf02c0bc065004a885907508a83891b82000e01775ca8ced78038db6042945bc21809475d0544bbfab4572b4f6129a0ec30151c8b3 else 0xcafe1ae3951c88bd46019362d812cb54712e2720bce2285e320dd6cbd1243d8f790ee5b59dada28aee5ab130aa27cf6205088cc3133cc189daf1e1214c8672f99623611b4564841305ab6e5c2ab3457c32e193a7a871436dfc651786ec382c128d8bcf5108502d53) else (if page < 38 then 0xbe9a568719a2837730b19d8fcebf24ceb2378706039b5b081327049268621918d38200e181c178b6b8eb40776abbf1e39826a0cdd57db9106d22e8beda9967d8f8caf2a355b996c9256ac4035aadd58193352baac9d9eaa88213399a44ae9300d17cb0458a2c3980 else 0x5494bde60630a70669d83e531c11fe087174621152376f13a168c0d34bf17c6e6c161b8e6490a16a3860d40d8c33450999534715b6d2bde6153080bee29a64b0a93628f88a063c61588acd8e090a9bd9c05b2847a2381c1a14d2a217ac98160a6d3951a9c8265a99)))) else (if page < 46 then (if page < 42 then (if page < 40 then 0x990053061f6f721d56deae2c3d3949baa0c32701df41a87c24fc0a731f8060098755c47081508926d8a205018000db2be59e6beeb62c1b6329588342dc8006f869a65a9e805003a93bd6002c4840c249a78086040b78b109883101caee8b509540ac4d29e24f789e else (if page < 41 then 0x6044d1156c2a7c54daa25d4b2113989016a427c53d8a2697820b0a29ac22af6d537ab4b5364b2258884b9ddeeed4d42a9ad3aa6daf51a3706c1206afa20d07810d9e160aafb859a589600407ef2f09803619a6baebe849397d6cf051502c806a69d23790104d3279 else 0x3625a00dca2a03578c6c4f2a5d10b98e4d126e70e6db52d9eb9b1218a3083f83b47862dd8776c68f63d5deb8c3a290e2e6c50e1c6f24885b87304b5509dd14ac1582f37146608ff7c2317235e5aac45e8d87f6918114588e07321f550299855683f20f08fa378180)) else (if page < 44 then (if page < 43 then 0xc7e34e11185010b1b205b20d816deb97e082fd76aaa811670e8843b5b35c1550f81403f4e32e5cd152fe4e70fadb3b5d0dee4cba1c256067aeeb745728bad4f6816173bba11469f81c1e9b0a2a3678304f9552aaed4ea0b9a0074f6ce1a1e97acac6c998c587d1c9 else 0x36c80380574009f039502d8f3136e94680dc26d1a2d566c6802d09250a72e37d806bb0611c955c97235a5cd6e72c1268af16cdc4926cf5958843711c18a311ce4d12437fd88a1f435b1cc830f4c88745880e85a79534b96db0982d791a29357d83adb0d7cb36f8dc) else (if page < 45 then 0x8cc49e204f353ab6959935b6a4c754cae902ab72c441fcb0b94e2426456fb2c486414c1e3671fa921424617cb7d071c11b0a0b0e07300f01706a67c18b82444c99a08d061bb4b1745393706d057e0bf06ec4d46b160209d0aa054e5fb2fc733505d350930cd6626c else 0xcb9a3267025821d3ca14c6a9fd3b50f992225af815db1ed6e6e87355d82db27264ac00992be0330bb00ca2b8641010e4276436f45e0a6ed3789bd4df28671bc5bd31d98f0c7fa24c564b067cb3e4db1061a9112fea0b538838f10fcb79023298b7c073b7616197b4))) else (if page < 49 then (if page < 47 then 0x1bead9c49820011187083a32f000348bd5bbaa66d99a131d232021abe885ed7da6249be196135b43eea8f54503e5d8bece9cc3036180479d1e83ebebd5babd7a4f8afe1c71b0e2771428ea7be03dba3b33ea43637823ccc15d5435185b7060587971a7c7ed188355 else (if page < 48 then 0x4802860417483e32d2147024437b40415617a5580abd4380290b20aba1172c084ae09b552a0d20642c92242a9084e3b60d2232852244f27a33545fe89eab74c504a35232b0931b60b738922ff611aaff43806cb6ddc150c5efcd6cb03971dccbf3d9b11ec6d981 else 0xaf2b50dd743ba4eca311f21144873ec4dfeccdac363fc0fa70bc1c968f81a13792b8549502c16782550b2831bd1e985341ba6edcb74c2ead2a701ec631a4e3172ca04a24db471179b62154f931e0069c40d071995fe09a1c9f6a1101d5ca87a3eb34d2ac95b468f)) else (if page < 51 then (if page < 50 then 0xf5ddbad5803615444484ca3dfbb1007405cea260288c3078a8b837002d7f74a3469b1d507af1d1c0860ae5161f45505f03101610b705c42c0165445b99c2fee6f552861641016a620561611816b8378f946b01690b7ba2401e3c0abf155a9b061927f0cd022c102 else 0x842b2e18940891b84c3a62008a875cd7c09e52356f0f39b3a3da2070285be80573978b8b51e7331c1b13331257807a0cb06e56bf065e6521b99881802c0c54cc9864e49b5212f61a6bc441b923e94980338fe031f05f809e65e7e6bf4de1921a3a086a35d16c3784) else (if page < 52 then 0x3a5b495ed222f30ee6543e091c1f45d62efc6c103a919f32639215bb20c9ec1e50ef0782eff3598295c203bf7619d7bda832235cbae9d0ce4802c1d23f4126a3371021c1d7e4de2d508c36b30378ccbd7c02a20eba890bb14350e92511056a572c349b5b5ab2afbd else 0xebb663f321382))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x4512878d21932a0f614676f0be0991de0381f91e77ac05e14f0e50197977b27d000508b0888044c40e34ea7ef4a01591f701c2d22d37b40680f50a34ce5ca19023c06112f0e127a3eb3387fa01d12965719b72e1fb35e1ae27c6ae1b6625044 else (if page < 2 then 0x9b7ff7f17f66cd5c933f1a40d87f55670031e417204701711415f11513c13e2041336f914e56570d3f24522787743b875d80d5153c00721f23047860541b16852440f71af1b00d000008a08905513602213205c03442c78e18a1c67af5237b3 else 0x1552387d21c01df7661568034857ca1050bc0db1b472454a81f4862da18513403976c07401e07f0d63e903d68075f0537407eb2050a578a7086ad7263dc0906ff2a902a11e1cd76d2457e77ec0f90ca02974e11213521b01104e0200a04d54d4)) else (if page < 5 then (if page < 4 then 0xdc0da00a5a904c0eb04128c10207116b0df3ee3df0dd2d009e01303306202c77657a4563e65ce06a06d3da05f6db27301f3d73e83ed8153e77b13d87ee0aa1b227608045439c63e1a717d7c77aa52035334a33c19f1cc2232147f90ab0c114a else 0x7fc2461b97e87c90730304cf1870511ac17e10d6435df16304b24758a4d222977700718108708e0c505a47f1b368c4d012a05b0a13d969571772c5d426f08237d02d29677270006c0f80f206604d0570e82011604db1010b94c25370e7457474) else (if page < 6 then 0x7510c0cc0ec1642110f012d0100b200109f79e0211cb13b0a71a316a76410a7d57c618b0ae08300c0500c601b0600430310f41377f874506777911318f08109813813d14046a59412479466011d2f77e513915040c4cc1220704d78206c826e else 0x7220ad1970a82283a835c0793c609104010815715d2026b01790bd2240461e245c45a04a11901548d4070360642350a44504d340e0b04b918418978813124262801871d3f411b17b46068b45d2d920945e7823f57280961470b60fd18d095162))) else (if page < 10 then (if page < 8 then 0x371411434f61a80ff0852f810671c3cc18605d44823002b72d7d450476711c10f2f454836207b21c22203e11101a07d7850160020d90bf1dd7fb63802f25b6270b70c35ab6c52007410ee02e0350cb7e93d307c72563d08c7c123b078327069 else (if page < 9 then 0x3e55a76f70fa4592d14ba1a11ff00d7b901202606b02472744a14817511712e6845c801403a0322031fa65202709a0b50e61832a70c046b5000971ec0a20d403f0ef7a280a02511a2777ed12c0e437a0d51252131776a515a17868a24123e264 else 0x6c11a61942160283f02341036f54514e37626b713f2400ed03c0fc1307e435404270400e00647e0480520cf7650498061f847c09228108f3d63d53ef3dd38668d1eb2ea37166c2d43de22d3db72156809d2323e063f2a852a3e25a800b55b3e1)) else (if page < 12 then (if page < 11 then 0x2fc3fa14b7a910b0e910e06509c6051612fd6020636643973b726203b12747805633136c50338916f1160e23f61542ca2c220e23a70c23367d3ab21522e15b12317c15c2376a70a61880947df3232bd77d13a14536b2f90d773a167144104744 else 0x64a58c0b410908615e1693ca2747dd7d10b11426c075b0c90ac2e23660b31490763902ff32d22048e5802064d16d11a23633f900443212111827580b02336a70b5843b63e312011f61a6243004463ea12b0930de0844825e481b0090f321244b) else (if page < 13 then 0x1e63ec5cd5ff1bb28f3376466aa4653f33f830c40522139f0d24681e82ad1f13fb17600824344944c46c47720a3190e03222fe4624a84810ea0f14d64044fb29f1511dc52d50274775a39919a7cf7cd3f75ba4610d10c806f5914536cf64c5c7 else 0x30e3037024470a916c0af54b7817327a310704f7343682c429c6de2315e11f02f31102f11f35aa66b1ea1ef00f5d03e42b82bb))))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x855e328e6fab6272a8347fda3730473b62657d3975dcd450eb7c09322a7b88a3384631b5c4a5c88337ca70301e589e10b5941c1de69a283ba3421577d12688d965908fdb0f284a6670a6dd1d1dd5d44f else (if page < 2 then 0x29b62781c879b626e1c2d8aea5fca84e85b3d944c1762391108c8e57001a5690dae1a2ac8ec04d61388307cc4847924d8b6242eaa13057282644d964d5484430fb4bda8986651c5ac0fc005826a3e5b5 else 0x76c376b8b4d8b624176275184882fdbb176bd19cd6d676faef308d6d75bc5be90271a006217474825d0ef92ab71fe210d955865866068eb265d6d89696d26d89c50a04e1342749efb7e6c759916558d3)) else (if page < 4 then 0x7eb6260e6ed8a3c2310f14c3a0655eb090ec6579851ce9c17c3eb1aae90a40a1f0ba0c092a3047203d2c83c4ff2ccfe77077a14a582a16d8b2fc1c5098f62d897d72c8bbc306d89634976274f623061c else (if page < 5 then 0x9c86b54c6c5c289525545744b21cab1a44965e6d04a2b5e20db291f02c3eab3628254fa5545b6ed1b4092531eb6461069eda8b2a41b46f5608878b4b7aab94cd7eaed6bbf1b4d59f72d6819e0f741b62 else 0xd893433a94643626be0481f298b762d8872d8b62a9762d8b5c3d56dbe762a0f62d897b4c180ad5081bafa6ca93a5a05083626ccb92fea1d8b62c51480bc67d8b62af4c0bae2e61439a22827f6f37f952))) else (if page < 9 then (if page < 7 then 0xd8b62d8b62cef624f762d8802d88b2488d51585114805d8935d8b62d89fb33e7ed88785bae08e36231f62d8b620270dd8b626f762d8a7dd8b62d881555f6260b625a0446668f4ddf42b19a87b624a362 else (if page < 8 then 0x8df62d8b6201e240ce5f07f62d8b62d245acaf4dd1762d8a1895346d8b2d0cb3fd8873d89abd8b622ec3576b13d8b62d8b62d8b62d8b62d8b62d8b62d8b62244c65c762d8b62d8843d8b62d8b62d88bc else 0xd8a01d881470e9dd88bea4b6268679a6e49d3df1d8a9793b62d8b624adbbd8b62d89ad315e4cc6e6d8b62d89e521b620f362d8a7ca60c4822c15eb62d8a9ed8b62d8b2262f62d8ae32746a895b1425d0)) else (if page < 11 then (if page < 10 then 0xd8b62d8804d8810d886283cd4b66f738362d8b6245d40d8b62d8b62d8b62d8b62d8a00d8aaed8b62d8b62d8b6275b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b624b93e23c54c9d9680a71 else 0xd8b62a2f62d0362d8b41d8b62d8b62d8b62d8b62d8b62cb362d8b622524687762d8b62d8b62d8b62c5762d8b51d8b62d8b62d8913d8b62d8b62d8b62ceb62d88f8d8b62d8b62d8b62d8b62d8b6297362) else (if page < 12 then 0xba31ead2bfd8b62a19f852f62d89e9d3362d2b62d8b62d8b62d8a53d8b62d8b62d8b62d8aeed8b62d8b62d8b62d88ad63362d8b62d8a500701d8e8f0d8b62d8b62d8aa0d8b62d8b62d8b52d8a9fd8b62 else 0x1e762d88c8d8b62d880ece762d8b62d8b62aa762d8b62b9f62d883bd8b6270762d8b62a331fd8b62d8b62d8b62d8b62c8762d8b62d8b62d8b62d8b62d8b61d8b33d8b62d8b62d8b62d8859d8362d8acd)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0xd8b6245762d8a0bd8b62d8b62d8b62d8b6294b62d8b62d8aa8a1ed6d8b53d8aedd8b62b7de7d8b62d8806d89b9d8b62d8b62d8b62d8a6b32b62d8b62d8b62d8b62d88c9d8b62d8b62d8b62d8b62d8b62 else (if page < 15 then 0xd8b62d8b62d8b62d8860abed3d8b62d8b62d8b62d8b62d8b62a6762d89bad8b62d8b62d8b62d8b62cc362d88d1d8b62c3b62ac362d8b62d8b62d8ae9d8b62d8b62d8b62a9b62d8a56d8b62d8b62d8b62 else 0xd8b62d8b62caabeb7b34c2aa262192cd464d8a7a960f33733e03ecb290dd368e78ff42b4a44902483ca4f95c97934e3470d837a5a9676272762d8b62d8b62d89f5d8af8d8b62d89b7d8b62d8b62d885c)) else (if page < 17 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8adcd8b62d8b62d8846d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d899dd8947d8b62d8b6269362ccb17d8b62d8b62 else (if page < 18 then 0x48e66d8a5ed8b62d8aabc8f62d8900d8b62d8b62d8b62d8b2486d51d8b2ed8b62cdb62d8b1dc218fd898a635aad89a98ef62404e8d88d2c0c639d99fd8b62d8b25b022fc99f2d7accd8b62d8b62d8b62 else 0xd8b62d8b62d8a3966f62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b1cd8b62d8b62d8b62d8821d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8ae569762d8b62d8b62d88ae2df62d8ac6c6f62))) else (if page < 22 then (if page < 20 then 0xd8b62d8b62c5b62d8b62d89fcd8b62d8b62d8b62d8b62d8b62d8823d8b62d8b62d8b629d762d8b62d8b62d8b6241f62d8b6250f18204806792cb89204e017d8946d8b62d8b62d8b62d8825d8904d8b62 else (if page < 21 then 0xd8b62d8b62d8b62d8b6240f62d8b62d8b62d8b62d8b62c4b62d8a45d8b62d8b62d8b6210762d88cbd8b62d8b62d8b62d8b62d8b6217762d8b62d8b62d8b62d8b62d8b62d8b62d8b62d89eda9f11d8a1a else 0xd8b62d8b62d88e9d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8a4b1d76219b62d8b62d8b62d8b62d8b6290762d8b62d8b62d8b62d8b62d8b62d8b62d8b62d68b0d89e8d8b62d8b62d8b62d8b62)) else (if page < 24 then (if page < 23 then 0xd8b62d8b62d8b09d8b62d8b62d8b62d8b62d8b62d8b62d8b6274b483f2438fb62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8950d8b62c1362d8b62d8afed892dd8b62d8b62d8ad4d8b62d8ae4 else 0xcf362d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8ac5d8b62d3b624c762d8b62d8b62d8b62d8b62d8918d8b62d8b43d88e6cf762d88161ea29c0362d8b62d8b62d8b62) else (if page < 25 then 0x91cd071b62d8b62d89d8d8b62d8b62d8b62d8b62d8b62d8b62d8b62d899575762006ced8b62d8b62d8b62d8b62d8acfd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62adb62d8ab3d8b62 else 0xd8b62a6b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8a51d1f62d8b62d8b62d8ab1d8b62d894dd8b62d8b62d8b62d8b6202b62d8b62d8a23d8b62d8b62d8b01d8affd8b62d8b38d8b624cb62d8b62))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then 0xd8b62d8b62d8b62d8b629cf62d8b62d8b62d89b0d880326762d8b37d8b62a476281b62d8b62d8b62d8b62d8b62d8b62d8b62d8b6246f62d8b62d8b62d8b629552163a03d8b62d8b621562ad8b62d88a2 else (if page < 28 then 0x25762d8b62d8b621a3628f7629df62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b50d8b6238762d8b62d8b62d8b62d8b62b8762c0b621ef62d8b62d8941d8b6274762d8b629fef2 else 0xd8b62d8b62d8a84d8b62d8b62d8b54d8b58d8b62d88087bd19d8b62d89878c09871cb1d89bf93362d8b6264df6d8b62d8b6246b62d8b62d8b62d8b62d8b621969cb5762d889ad8b62d8a69d8b5fd8911)) else (if page < 30 then 0xd8b62a2b62d8b62567624a8ead8861d8912d8b620e362240a9d8b62d8b627b0ba9896cd8a74d8b622876217f62bc70fd8b62d8b62d8b62d8b62d8b62d8889d8b62d8b62d8b62c436256e80d8b6273c9f else (if page < 31 then 0xd8b62d8b62d8b628d762d8b62d881b1002b3676210b62d8831d88ccaf362d8b62d8b62d5e13d8b62d8973d8b62d8b62d8b620b362d894ed8b62d8b62d88450f762d889bd8998d885877f62d8989d6762 else 0x1fb62d893f7640d30d5cd887c1db62d8b621f762088d78388d27b627293c23b6252a6cd8b62d8b62a3762bdb62d8b62d8b62d8b625a9eed88bdbd42ac3362c2f62d88b64ef6233569d8b62d8b6271362))) else (if page < 35 then (if page < 33 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d89422bf62d8b62b1362d8b62d8b6236f62d8b62d8b62d8b6217b62b6212d8b62d8a60d88262e362d8b62 else (if page < 34 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62)) else (if page < 37 then (if page < 36 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62) else (if page < 38 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62)))) else (if page < 46 then (if page < 42 then (if page < 40 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else (if page < 41 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62)) else (if page < 44 then (if page < 43 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62) else (if page < 45 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62))) else (if page < 49 then (if page < 47 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else (if page < 48 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62)) else (if page < 51 then (if page < 50 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62) else (if page < 52 then 0xd8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62d8b62 else 0xd8b62d8b62))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3680f405a00dda02d0128037d016809401b5603b01780af580bc05a02bec05e02d015ca4233e40d2039014ca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260124a015006801c00a404c0240044a015006801c00c00520260044a015006801c00c00520240045481a4052027a901c80a404f520290138097f01b80bc04f520a7014809e9c06e027003d380dc05e027dc05e027003d380a404e007a701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027a905280a404b4a03501280169406a02d012e501a80b404ba80b404a005a5014809400b4a03501480975014809400b4a02d0148096d014809400ba80b40520258c016007002000c80580280088c026007002000c80580280088c02600b0038010006402c0088c02600b003801000640280089902c80e40333201900b8056c815c0320179701b805c00f5c06e017003d701b806402f2e01900b801eb806402e007dc032017003fc032017003ca815406a0159502a805400b2a03500a8016a80d402a005aa03500e8056a807402a0059502a806402b2a03500c805654032015002d500c805400ba806402a005,0xd8e0d600d320d050cd60ca80c7b0c650c370bd30b6f0b0b0aa70a4309df09b009810952092508f608c70898086b083c080d07e007b207850758072906fa06cb069d06700641061205e505b60589055c04f80494043003cc039d036e0340031102e302b502860258022b01ff01d001a101720144011600e800b9008a005b002d0000) else (if page < 2 then (0x2e40f2039014f901c80a40337204101c8067c8104072019b902080e4053e4082039014c101c80a4033e407203500cf901c80d4053c80d4052019b902080e406be408203901ac101c80d403304072035014dc81e4072037b901c80dc033e407203700cf901c80dc0537204101c80dfc81040720378203901b8066080e406e029e406e03500cf203701a80a6080e406e0359b84666c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037013005bb80fc06e017ee03f01b809ff01b809c02fdc06e033013ee033013805fb80fc06e033fc06e033013cd425f35096cd42533405a01d007803801a80c80493405a01d007803801a80c80293405a01d007003501900900293405a01d007803501900900293405a01d007803801a8090029d406a02500af501e80d402be80d404a015ea0350198097a80e406a033b301d80d4067d80dc06a0339784a65c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003b780fc05e027de03f01780af780bc0560279684a65a1199602b007803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800c,0xe020dd30da50d760d480d190ceb0cbd0c8f0c610c340c050bd70ba90b7b0b4c0b1d0aef0ac10a920a640a360a0809db09ae0980096a090608a2083e081007e207b50787075a072c06ff06e906d306bd065905f50591052d04c9049b046d0440041203e403b503880372030e02aa024601e201b4018601580142012c00c800640000) else (0xc502a811400b940aa045002e2813408a005aa04d022801714092045002d5024811400b8a04d02481166812408a005aa04d024811682137a084d68212fa084b682129a084668008002080f80780380180082800c002080f80780380180082800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008304102041018e08204082039c102080e40438204101c80c70410204101ee0810407a039c1040810407f8204101f80870408203f01ce0810407e03d9f845e7c0be03f010007e03a01b007bf80fc05e01fbf03f80fc06f7e03f01b80bff80fc07602ffc076037017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b017c101f80ec06ffa0bd03e80f70417a04101ede81f407a02dfa03d0168077e80f406a02dbd03e810407b7a04101e80b7e810407a02d8203d0168076f408203d01afd02080f406b0407a035016fd01e80ec05b7a03d01d80d7e810407a03b8203d01d80b6080f40760359c02e008003901b00d0050018,0xc680c390c0b0bdc0bae0b7f0b510b220af40ac60ab00a9a0a840a6e0a580a4209de097a091608b2084e081f07f007c1079207630734070506d606a70678066205fe05d005a105720544051704e904bb048d045f0431040303d503a70379034a031b02ec02be029002610232020401d601a70179014b011d00ee00c0009200640000))) else (if page < 4 then (0x1550a6d54293550a0fd03a81740ab5406a01d00b805802a81480895406a01700b005502901100295406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805802a8110029d40ba05500ad4c28b5308beb834c0ae053e605702a814e9e149a784be9e129a784669c06e02f014009e04a023003a9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003b3c0be04f023df027811c01f7c09e04b007d342934d0a0d3425b4d08cd3019806c02e014009a04a00653019806c02e013409404400653019806c02e014009a0440066d02e813401bb40ba04d022dd026812c01bb40ba04d025cd025811401bb409a04b022e581ac09a04bb604f026812e92141a484d69212fa484b692129a484669006802c01400920460220022900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a00490220022f815c09e047ce057023801f1c09e047003e7027811c00f8e057027811eb813c08e007c702b812408f5c092047003e3813c0920479e049023801eb813c092047a284cec8154092045,0xd3d0d270d110cfb0ccd0c690c050ba10b3d0ad90aab0a950a7f0a500a220a0c09f609e009ca09660902089e083a080b07dd07af07990783076d075706f3068f062b05fd05cf05a105730545051704e804ba04a4048e04780462044c043603d2036e030a02a60242021401e601b70189015a012c00fd00cf00a000720044002e0000) else (if page < 5 then (0xe104081840bf0206102f81670817c0ba02181030817c0bb0207f030817ff817c0ae04fdf03f81840bffc0c205f00fef81840be04ffe06102f813f7c0c205f02be102f815c03ffc0c205f02be102f815c09f840be05b027e102f816c0affa0dd03e8177740fa05d02afd02e815403bf40ba055026ee81f40c205dfa06102e80770817409a01dfa06102e8137740c205d02afd03081740ab840ba055026fd02e816c0abf40c205d02de102e816c09b840ba05b02aec81e40b2019f20590248067640c205900cf90308164033b206102c812708164092019f206102c8127640b205500cf902c8154033640aa04900cec81840b2055c205902a8067081640aa049f205902b8066c815c092019d903081640af840b205700ce102c815c093640ae05500cd902b8154093840b205702ad5c2ab57096d5c2335606b01d80bc05802b814802d5606b01d80b0057029011802d5606b01d80bc05802b811802dae07702b805fb817c0ae017ee05f02b811fb815c0a6017be057029805fb817c0ae053,0xbec0bbd0b8e0b600b310b020ad40aa50a770a480a1a09eb09bd098f09610933090508d608a70879084b081c07ee07c0079207630735070706d906ab067d064f062005f205c3059505660538050a04db04ad047f0450042203f403c603980369033b030d02df02b10283026d0257024101dd0179011500e600b8008a005c002e0000) else (0x7f03881bc09ffc0e206f033f103781ac05fc40de06b027db424bfa0ed03e81b7c41da071036c081f40e206db603b00f806d035019009802ced03e81b405bda07d0368137e81b409a02dfa06d03280b7881b409a02dfa07103680b7e81c40da04de206d03280b7e81c40da065fa06d03580b7e81c40da06bb484aed00e803c01c00d20660320123a40d2049014f481e40d2029e903c81a4093e40d2049014f481c40d2029e903881a4093c40d2049014f481e40e2069f207103480a7c81c40d2049f206903280a7c81a40ca049e20690328127c81c40d2065d206702480a7c81a40ce029f20690338127881a40ce049f2071034819ec2157b08556c214fb08536c2149b08506c2137b084d6c212fb084b6c2129b08466c008003081780b80580280082c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800838410206102cf081840ba021e104081840bb0206102e8086040c205d02cf081840be021,0xbbb0b8d0b5f0b310b030aed0abe0a8f0a6009fc09cd099e09700942091408e608b8088a085c082e080007ea07860757072806f906cb069c066d063f061005e205b405860558052a04fc04ce04a0047204440416040003ea03d403be03a80392037c03660350033a0324030e02aa024601e2017e011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x2f212dbc84a6f2119bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f904081e40ebf207903b80e7c81dc0d2039f904081e40efe40ee07501cf903b81d40d37708bdd81ec07e03b81c80cc05601b77039815c06fee07903b80dfdc0f207702bf903b815c06ffc0f207701bff03c81dc0affc0f2077033f903b81cc0affc0f2077039fa81d40aa035f503e81d40abf40ea05501afa81e40ea035f503c81d40abe40ea05501af903a819406bea07d03c81d7e81e40ea035fa07903a8157a81cc0aa035fa0750398156e2161b88556e214fb88536e2149b88506e212fb884b6e2129b88466e008003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c40e206d034c081c40da0698103881bc0dbc40de06d034f781bc09e02ffe06f02780bf7819c09e02ffe06f03380bfbc0e206f027f1037813c05fde07f03881bff81c40de02f,0xc920c7c0c660c500bec0b880b240ac00a5c09f809c9099a096c093d090f08e108cb08670839080a07db07ad077f0751072306f506c706980669063b060c05dd05af05810552052404f604c8049a0484046e04580442042c0416040003ea03d403be035a02f60292022e01ff01d001a101730144011600e800ba008b005d002e0000) else (if page < 8 then (0x8103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe071030c081fc0f20618103f81f40e30207f03e81e6fe179bf85c6fe161bf853efe149bf84befc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbfc0fe07701fff03b817c07ffc0ee06f01fff03b81bc0bffe07f03d81defa179be85c6fa161be8526fa12dbe02000fa07a03a01b00b803cbe03f010007d03d01d00d805cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd03e817407bfa07d03680f7f40fa06d02efe81f40ea03dfd03e81d40bbfa07d03a81b7f410207d01efe82040fa05dfd04081f40dbfa07d03d80f7f40fa07b02efe81f40f606dfd03e81ec0ebfa0fb03e81eef40fa03f01ec0e406a02d00ebf81f40f603bfe07d03d816ef2171bc8586f2157bc8556f214fbc8536f2149bc8506f2137bc84d6f212f,0xbdc0bad0b7e0b4f0b200af10ac20a930a640a350a0609f009da09c409ae09980982091e08ba085607f2078e075f0731070306d506a60690067a0664064e063805d40570050c04a80444041503e603b703880359032a02fb02cc029d026e023f021001e101b2014e012000f200dc00c600b0009a0084006e00580042002c00160000) else (0x2dc1520a7043d782a414e027af054829c10f6e0af054829ef416a0ad052f2829410a025e505a829410b5a0a504280979415a0a5042da82b414a085a9052821404bca0a90528216d41520a5042d682a414a025e505682a414b5a0a90528216d415a0a9052fc8364172099d805c028013209604a0222e014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c028013209404400636413209500cdc826412a019d705b825c02fae0b704b821f5c13e09700beb82dc13e097b704c825c02fae0b704c825f5c132097043db826412e087d704f826412f6e09f04c825e7c132097043ea82d412a015d504a821402b6a09504280575416a095042da827412a015d505a827412baa09d04a8216d413a095042ea826412a015b504c825402baa0b504c82566412a08500aea826412a085b504c825410b3a09904a8216020810308106020810388106020810388186040e2061020c04102079020c04102079030c081e40c20418103c81c4083020790388186040fa061020c081f40e2041,0xcd60ca70c780c490c1a0beb0bbc0b8d0b5e0b2f0b000ad10aa20a730a440a1509e609b70988093208dc0886083007da0784072e06ff06d006a106720643061405e505b605870558052904fa04cb049c046d043e040f03e003b103820353032402f502c6029702680239020a01da01aa017a014b011b00eb00bc008d005e002f0000))) else (if page < 11 then (if page < 10 then (0x3e41720b704cdc82dc152039f905c82dc153720b70548267041720b704ce082e416e0a9f905c82dc16b720b705a8266e416e0b5054e082e416e0b5f907b82e416f7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b5f82dc12e037bf05b829c06fee0bf05b829efc16e0a704bfb82dc166097b7059829c12f7e0b7059825efc16e0b3053df82e416e097f405e02e016a0b20520253d01780b805a82c8128034f405c02d41640a404a00d3d01780b805a8290128034bd05a829412bea0b905a8297d417a0b905ade82e416a095bd05c82d414b6a0b30528257cc16e0b5059df02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177782bc14e08fbf057829c11fde0bf05782afbc15e0ab053f602f01600ad0550290119d80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0167582ec15e0abeb05682ac057d60bb05682afac15e0ad055dc02c01520a60520220051d00b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051d20a905280a6fc16e0af053f382dc14e087b7057829c10fce0a9053821edc1520a7013f382dc1520a7,0xf1a0eeb0ebc0e8d0e5e0e2f0e000dd10da20d730d440d150cbf0c690c130bbd0b670b380b090ada0aab0a7c0a4d0a1e09ef09c0096a091408be08680839080a07db07ac077d074e071f06c90673061d05c705980569053a050b04b5045f040903b303840355032602f702a1024b01f5019f0149011a00eb00bc008d005e002f0000) else (0x66832418a085e5066832418baa0cd0648316000c105f02f01700b00506082f81780b805802800810006082f81780b80500102000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082c40830106082e4083820b90588106020c105e81070417a0b1020e082f417204180830417e041c105f82e4083820bf05e8106020c105f82f70017e0ba05b02b813c03efe05f82e816c0ae04f00fbfc17e0af04fff82fc16e03fff05f82dc15f7e0bb05b82bffc1820bf04fff830417e0afff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec16f0107e830417b800bd05d02d015809c01e7e030017a0ba05a0270079f80bd05d02d015809c01e7e82f415a03dfd05e82b413bfa0bd05a80f6f416a0ad01efe82f416a0adfd06082f407bfa0c105e8277f41820bd056e082f415a09dfd06082f416b820bd05a82b7f417a0bb056fe82f41760b5fd06082f4177800b905b02d015009801c7c82e4132039f905c82a4073f20b905482670417209901cfc8304172099f906082e4153820b90548267e41720b504cfc82e416a0a9f906082e416b820b905a8267041720b5054fc82e416e039,0xd9f0d700d410d120cbb0c650c0e0bb70b600b090ad90aa90a7a0a4a0a1b09ec09bc098d095e092e08d808820853082407f507c6079707680739070a06db06ac067d064d05f705a1054b051c04ed04be048f04600431040203d303a403750346031702e802b902630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x1fe0f706f835fd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b831812c056df06b831c12fbe0d906b834f701b00d50690310128054f406e03601aa0d204a0153d01b80d806a8310128054f506a82540abb20d504a8157641aa0c504afa83641aa0c5dd06c835412be60d7069814fcc1b60d7069f9835c1aa0d3db06b83541a7bc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777833c11e04fef06f833c11f9e0c7047813fbc19e0c7047f7833c19608fef06f833c1979e0cb063823fb01b80d0066832818808cdc06803341940c40460133b01a00cd065031011804cec06e034019a0ca0460133b01b80d0066831011804cdd066831409bba0d1066832fac19a0cb025f5836c19a0cbdb0678334197d00d8068032418c0c40446c03401920c60620220091d00d006483181880880247403601a00c90630220091d00d80680324188088024748364192049e90688324093b20d10648127441920c5024e8832418e049e7063821c08fae0c7043811f9c1ae0c7043f3833c18e087e706b833c18fce0c9063821f3c1920c7043eb833c1920c7d5062821408bca0d506282179419a0c5042ea833418a045d5066831410bca0d50668317541920c5042f283541920c5,0xea50e760e200dca0d740d450d160cc00c6a0c140be50bb60b870b580b290afa0acb0a9c0a6d0a1709c1096b093c090d08de08af08800851082207cc0776072006ca06740645061605e705b80589053304dd0487043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xe106f03701b00d00500182000e106f03701a00a00304001c20dc06c03401400608083841b2061e106c83440c3c20dd06c8187841be0d9030f0837c1ba0618083fc1c20dfe006f83681ac0ce04f017bfc1be0cf02fff837c19e09fff06f835c0bffe0df06b827f7c1ae0cf02fef835c19e09fff06f835c19ffe0df06d833f7c1b60d702fff837c1b60d7ff070837c0bffe0e106f827ffc1c20df067f0837c1ae09fff070837c1afc20df06b833ffc1c20df06df003741b40d406602700b9f80e006e83681a809c02e7e03801ba0da06602700b9fa0dd0668177f41ba0cd04efe83741aa05dfd06e835413bba0d50668177f41ba0d5066f0837419a05dfd070837419bc20dd06a8277f41c20dd06af083741aa0cdfd06e836c19bfa0dd06d8357f41c20dd06df083741b60d5f807003641ac0d40640163e41b20c904cfc83841b2099e106c8324133f20e106c8327e41b20d502cfc83641aa099d906a8324133f20d906a8327841b20d504cfc83841b20d5f906c835c133b20d70648267841b20d704cfc83841b20d7e106c835c193b20d706a8267e41b20d706aec835c1aa0c9,0xcfc0ca60c4f0bf80bc80b990b6a0b3b0b0c0adc0a860a570a2809f909ca099b096c093d090e08df08b008810852082307f407c507960767071106bb06650636060705d805a9057a054b051c04ed04be048f04600431040203d303a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x4041fa0f907afc03d41e40e406a02d00e9ea0d505a81d7f41ea0d503afe83d41aa0b5f907a835416bfa0f907a81d7f41f20f505afe83e41ea0d5fd07c83d41cbfa0f507982d7f41ea0f306afe83e41ea0f38003c41dc0ec0740340161e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c2020f106881c7c41d20d1038c041e20e9038c041e20e9068f883b41d20d18083c41da0e9f107783a41a3e20ef0768347c41de0ed074ff03bc1d40e606702b80ddfe0ef05781bfbc1d60af037ff83c41de06fff07883bc19fe20ef073833ffc1e20ef073ff83c41de0ebfd07683340dbfa0ed06682b7f41da0e5066f883b415a06df1076833415bfa0f107681b7f41e20ed056fe83c41da0cdf1076839415be20ed0728337f41e20ed072f683ac15a06ded07583340dbfa0ed07582b7f41e20ed075fc03c01d20e607203200d1f00f007483981c80a80347803a41cc0e406402a00d1f20e905481a7e41d20c9034fc83a41920a9f10748324153f20f107482a7e41e20e9064f883a41ca0a9f907883a41cbe20e90738327e41e20e9073c001c20de06e03601a00a0,0xd770d470cf10cc20c930c640c350c060bd70ba80b790b4a0b1b0aec0a950a3f09e80991093a090a08db08ab087b084c081c07ed07be078f0739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f02d90283022d01fe01cf01a001710142011300e400b5008600570000) else (if page < 15 then (0x3fc1f40f6077037817c07eff07782fc0fffe0ef06f82fffc1ee0ef06fff83ec1be0bfff07d83bc1bffe0fb07b837ffc1f60f7077c041fe0df03fc041fe0f703fc001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41ba0bd03efe83b417a07dfd07683740fbfa0f505e81f7f41ea0dd03efe83d41ba0bdfd07a83b40fbfa0f50768376020fd06e81f6020fd07681f6020fd07a81f7f41f60bd03efe83ec1ba07dfd07d83b40fbfa0fb07682f7f41f60ed06efe83ec1ea0ddfd07d83d41db0107e83ec0fbfe0fb07981effc1fa0fb05dff83f41f60dbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907483640f30107c83640f3f20f505c81e7e41ee0e906cfc83dc1ea0b9f907b83d41b3f20f707a83a6020ff07c83dffc1ee0b703bff83dc1ae077ff07b835c16ffe0f7079835fe41ee0d705bfc83dc1ce0b7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0f3,0xdce0d780d490d1a0ceb0cbc0c8d0c5e0c2f0bff0bcf0b780b210aca0a730a1d09c6099709680939090a08db08ac087d084e081e07ee07be078f07600731070206d306a406750645061605e705b80589055a050304ac045503fe03a70350032102f102c2029302640235020601d601a701780149011a00eb00bc008d005e002f0000) else (0xfd06082540fa04100afe82a412a07d0148057e415209503c80a402b820a904a8104052015804101ff03f7f41f9f907c7dc1edf507a7c40e1ef0377a41d1e107077c1bddd06e7640b1d702b7540a9d306973c19dcd02672c195c906471c08dc5022704081bf05f6f4079b905c6dc06db501a6cc065af0576b4159ab0556a4051a70536641319700b6541290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60cc06583290107f03f01f00f00700202020fe07e03c01c00c00404041e20e1060c041fa0c1040c041fa0e1060c041fa0f1060c041fa0f9060c041fa0f9070c041fa0f9078c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07e,0xb7c0b330aea0aa10a580a410a2b0a1509ff09e909d309bd09a70991097b0965094f09390923090d08f708e108cb08b5089f08890873085d08470831081b080507ef07d907c307ad07970781076b0755073f0729053104da04830453042303f303c3039303630333030302d302a302730243021301e301b3015c010500ae00570000))) else (if page < 17 then (0xfd07483040fa069020fe838418207d0308107f41be0c103e817c083fa0d706081f40ae041fd06a83040fa055020fe834c18207d0298107f419e0c103e813c083fa0cd06081f409a041fd06583040fa04b020fe832418207d0248107f418e0c103e811c083fa0c506081f408a041fd07c82fc0fa07901fe7832417a04f02480f7f41820b703e810406ffa0f905a81f40f2035fd06082d40fa04101afe83e416607d03c80cff41820b303e8104067fe0f105781fc0e202ffd07c82b40fa079016fe83c415a07d03880b7f41de0ad03e81bc05bfa0e905681f40d202dfd06682b40fa04d016fe830415a07d02080b7f41de0ab03e81bc057fa0c105581f408202bfd07c82a40fa079014fe83c415207d03880a7e41e20a903c81c4053fa0ef05481f40de029f907682a40f206d014fc838415207903080a7f419a0a903e8134053f20c905481e4092029fd06382a40fa047014fe830415207d02080a7e41820a903c8104053fa0b505481f406a029fd05682a40fa02d014fe82ac15207d01580a7f41820a703e810404ffa0c105281f4082025fd07c82640fa07900cfe83c413207d0388067f41c209903e8184033fa0d504c81f40aa019fd06682640fa04d00cfc83241320790248067f418209903e8104033c20c104c8184082019fd05682640fa02d00cfe82a413207d0148067e415209903c80a4033c20a904c8184052019c9054826409202900ce082a413204101480672414e099024809c033920a504c812404a019fd060825c0fa04100bfc82a412e079014805f0415209702080a402ffa0f904a81f40f2015,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 18 then (0xac04c00b0031f009303c78024c0e1e0070009f00180027ac056009e701380279809302666013002790093024640120027800930205b00d80276809301a5a00d00275c0930175700b8027500930145400a0027fc08b03f7e022c0f9e008b0387801c0017c008b030700180017ac08b02b6a022c0a9a8054005e701380179808b0266601300179008b02464012001716043c00458102d8116036b601b002ed0116034b401a002eb805c00bac04580b2a0116028a8014002e8c117160239804580624c11716013fd07c83c40fa079038fe83e41de07d03c81bff41f20e103e81e40c3e20e106781c40c204ff106b83240e2057024fc835419207902a8127e41a60c903c814c093e20cf06481c409e049ed06783240da04f024f0833c1920610278127f41f20c703e81e408ffe0fd06081fc0fa041fd07c83040fa079020fe83dc18207d03b8107f41e20c103e81c4083fa0ef06081f40de041,0xabc0a8d0a6b0a490a270a0509e309c1099f097d095b0939091708f508d308b1088f086d084b0829080707e507c307a1077f075d073b071906f706d506b30691066f064d0638061605f405d205b0058e056c054a0528050604f104dc04ba04a50490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d2d0086034c005a01000696c0b401b00d3f815c07e0177e02b80f802ef805701e005de00ae03800bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002eae02180bb0015c0400175b02b806c02eb405700d005dfc0ac03f00b3f015807c0167802b00e002ce00560180059ac0ac02b00b3501580540166702b009c02ccc0560130059900ac02400b3001580400165b02b006c02cb405600d00595c0ac01700b3f815007e0147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051900a802400a3001500400145b02a006c028b405400d00515c0a801700a2b015002c0147f028c0fde00a30387801c0047c00a3030700180047ac0a302b67013804790048011db028c06d680a301a5a00d00475c0a30175700b8047e009803800630013004000c57026005c018,0xafd0ace0a9f0a700a410a1209f009c1099209630934090508d608a708780849081a07eb07bc079a076b073c070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a5027602470225020301e101bf019d017b01590137011500f300d100af008d005e002f0000)))) else (if page < 22 then (if page < 20 then (0xf807801e00e1fc0e003f0183c01c00700307f03580fc056fc06b01f00adf00d603c015bc01ac07002b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048f0038010f800c0043ce027010f20090043fe06001f8081f80c003e0103e01800780207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c00240103f816c07e01b7c02d80f0036f005b01c006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b6002d8080036fe05a01f8069f00b403c00d3c016807001a7002d00c0034,0xb8c0b5d0b2e0aff0ad00aa10a720a430a1409e509b609870958092908fa08cb089c086d083e080f07e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04f004ce04ac048a04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 21 then (0x42009a200dc401b0803740134401f0803fc013e00d8f007cf017803e7807c01f3c01e007bc01e007f803c00f1a00d9a02d006cd00e8036d00e80366803400b6803400bd0068016b005c90148026480640134806401324012005a4012005c802400b24012007a4012007c802400f1c04e0078e017003ce017003c7007801e7007801ee00f003c501280162805400b2805400b1401a0059401a005a803400b500480161c00f0a005860078c00f3003d801e180163002cc00b6005e005e046efc48611bf45e7b4c593fe07e01f80f9f80f803e01e3f81e007e0387e03c00f8070,0x6f706e406d006bd06aa06990685067206610650063b061a05f905d805b805990584056305420522050104e104c204af048e046d044d042c040c03ed03cc03ac038d036c034b032b030a02ea02cb02aa0289026902480228020901ea01d501c001ac0199018701760162014f013d012c011c010400ec00d400bc008d005e002f0000) else (0x3cc0e7d606be7033f28197d816c0976c0a604bbe05b029df02e816f881840a3c40a2049c2051024f102881370814409b4409a049e2051027e1028813e8813c0934409e04d8e0438a043f603b015fb01d80cfb01980afd80fc077f80ec057f80ec067ec07a03be2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b3808e5011e102080870808403304042019c202100ec101080770808403f0404201fbe03f00fdf00f805ee807402be807402bb605bbb01dcf807ed8077b00efc03ba2051b1018d08086880c6880871010d1004e2009,0x71e070906f406df06ca06a90688066706460625060405e305c205a10580055f053e051d04fc04e804d404b30492047204510431041103f003cf03ae038d036c034b032b030a02e902c902a90296028302620241022001ff01de01bd019c017b015a01390119010400ef00da00c600b300a1008c00770062004e003a002700130000))) else (if page < 24 then (if page < 23 then (0x344163a20a1b1050e88226c411342089d1046d8823634113a208fb1047c782373c15e08fcf04f823f3c11e087af047821f3415a08dcd04e82373411a085ad04682162c0179608bab045c6822f24152089a904c8227241120859904482172411208799044821f1c14e087c704b821e9c12e087a7047821e5c11e087c7044821f1414a085c504a82169412a085a504682165411a0859504482164c10f16087a3042c982162c10b0e085e6053019f703980cfb81cc0a7ec0ee073f606b015fb035812fb819c08fdc0de067d2067013e50228097a819404bb40ca025ea06d032e903280974819408bb40d2065,0x752073d0728071306fe06e906d406bf06aa06950680066b06560634061205f005ce05ac058a056805460531051c050704f204d004ae048c046a04480426040403e203c0039e037c035a0338031602f402d202b0028e02790264024f023a0225021001ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000) else (0x7d83741b7be0dd06df883841a3e20d1064f08344193e20d1066f0834419ba20cd064f8834419fc20d1067e8833c193a20cf066fd82fc1777e0bb055df82ec1677a0bb055de82ec1677e0bd05df88304163e20b1054e082c4153e20b1056e082c415b620ad054e082c415f620af054d882bc15bc20c1050f08284133820a104cf0828413b820a104ed08274133c20a104fe0828413f4209f04cef82fc13fbe09f047df827c11fbe09f04bdf827c12f3e097047ef828413f4209f04bee82f413bba09d04ade827412bb40ba04f027012408adb05ded822eec117b609fbb04fcf822f6c13b7609d9d045ce824e7c13ba6093b3049cb824e54127a00b00500238118088,0x80b07e907c707a507830761073f071d06fb06d906b7069506730651062f060d05eb05c905a7058505630541051f04fd04db04b90497047504530431040f03ed03cb03a9038703650343032102ff02dd02bb0299027702550233021101ef01cd0184016f015a01450130011b010600f100dc00c700b2009d00880073005e00490000)) else (if page < 25 then (0x2e00f006402000dc06802801200610007e83c41d00d005802b40e11703901a80cc064021008be01c008003c81d80d006102e0160070009e806c035419a0c90440122c20f004001c40dc06802800c2e016a0ad0548298110028b1054810005dfa0f106082f01700a00207e83841820bc05c02c0081e20b805482981100690147c838417009904b0220031f20e105b82a413209600c540218108028b6043021006d900860420122e20e004001840bc0580280083fc1e20c105180bbfc1e20ec0740340160070fd07883b81d00d005801c2500a803400e006a0300148016f80fc04001f40e806c0308134079fe0f606d83601ae0d504b015a2e05a01d00780380120056c02dc14009904a0220031b00b7054828013209600c7203501980c8042011004801400600276037019a0c906202300997007802000fe071034013c0617007802000fa0710340134061fa0b005682a814808c0164a01f20f107480e00600290130022f81700a303c81dc0af0007883b01a00b003c81a4053700b005182200517807c02000fa079034016006a029b0038010007903081780a0019f507982cfec1ea0f3eb06582afec1d60abfb075832fbc1d60abef075832fec1da0ebef07683af9c18e0a7e9073829fdc1d20e7ef074839fd41ca0c5f50768397a41ca0a5f50748397b41d20e5f3075f9839fac1cfe60e5eb072f383976c1a60cbdf06d832f7c1b60d3,0x101e0fad0f490ef20e680e120dae0d580d290cd30c7d0c270bd10b7b0b4c0b1d0aee0a8a0a4e09f809a2093e08cd086a081307bd076706eb0695063105cd0577050604bd0459041d03ac03480326030402e202c0029e027c025a0238021601f401d201b0018e016c014a0128010600e400cf00ba00a50090007b0066004400220000) else (0x23006102b80dc05201900a4001c20de06803241400990305f01f808003e81e40d806102a80f2f00f804001e40d006102b80e006f0007e83c41a00ad03c81a40537807e83d416a08003c81a00b0038fd05c02d41640a404a00d3f41ba06102ed000f206102080f8078029b0038010007d030816009a0208c02600b00380148080032014b0038010006102f01700b12c05601b006a03001680a80191907001840bc05c02c0140041fa0f406c035419a0c904a0152000f906082f81600990204001820bb05c02c0140040b082600b003801000640280089481400600200070030011b40c105f82dc1380920456d030417a0ad04f0248115ac086042015ab810c084017780218108070ce043021009dc00860420183fc1b00d7069031812c056fd07803b419806df0076833015806d8003f41f40f406d82f00f805dbc03e010007903401600ae04101bc001f20e806a83241700b503c4d41f008003c81d00d005801c7e83341780b00568290059a80b404e02541080148003f41f40f4078835419a07cd404302100a9980860420132d010c08401a68033415a0a90500238111fe0f605c02dc15e0a604b00db801a808003a01840b805802a814008802000a5b02580ec05601f00e006402600f006002d0120033441920a802700a34019a0b0056828011c088c004302100815808604200b26607203501980c80420117e83ac1780b0056829011802cf807002000fe07903401840b005702800e00410007e83041700b5058028008203fff06d030417e09c049022ba01700b505682a4110028fb06f82fc1380920457703781a00c6057023809c02eff06082f01700b005001025e0f004001c40dc06802800c3401600a00458222601267b01b80d0064031011804c0245801c008003f81840b00570280083f41c20c105c02d4160040a6033015006c02e014008802800647821c09c02e,0x156a151314af143e13cd136912f812a21273121c11b8115410fd109910350fd20f7b0f240ec00e690e130dbd0d8e0d5f0d300d010cd20c7c0c400c040ba00b2f0acb0a670a1109c809640935090608d70881081e078706e206a60650062105f2059b053804a1043003da0384033b02d80282021e01e201ca016700f600a0002f0000)))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then (0x179078038019008003881a00c205c02c013c093d80dc066832818804c8003041780b00548280132040c105a02a413809904b0210030014b803c010007103601a00a00418003f41e20e805e02c015a0a403800b3fc19e0be05802bc14c02efd07883041700a004e8103841b00c906303101100489602b00fa04d01e00d406002d014dc01e008003881b00d0050014de01f007d03c81d80d005801c4b815c07102780f805e026ee06f033c1940c60277403601920c60620122c20a803400e00600290120022500a803400e006e02f0148023681820bf057827012408af907883b01c20a90387883841bc0d80608182f00f804001fc0f206802b81240710007f83d81dc0c105f02e81700b004902280fc040a403200d005802a8134092008fc07003741b40d404e01f40ab2e08700c805f25188417403aab03580fe07302f01600ae05502368032418c0c404401e40e2069ec05d82c015a0a404600b37019a0bc05002741290007f83841b80d004f8182000fd07d03b01b80b503e46013006102b80e006e0190047f83f41f20e806b83540f13405a01f40f203c01a80a40480148003f41f20f607402d4152078bc03e010007903401600aa035014f0026412a08503c81d40c1de0e005781c40de060b803c010007103581a00a0030a001fc0e204101f00f0070020b803c00fe07103601a00a0030f906b82e0140099044006002fb00d505c02801320880428063f81f40f6066032010804401e00e0048015c80d4066032016808403a01100780380120056082c40e0028ed07503901980bd05a82740d90007f83cc1dc0db06b81fa800c0040010407c03c01c6d030417a0b504f0248115c80b4056029410c084da06082e81420920457f83f41f20f607403601aa0788003fc1f40f907703781ae07ee806082a414c0a404cea82e014009904b0220031dc0de06d834019e0cd047013be41920b8050026412c094a703380e205e028013c08c02fa483e010007903a01a00b0038f805402000f207403401600700300148098011980c803601a00b805802801340920440060023f41b40c105e827812408a,0x180d1775172c16c8165815f41576152014ca14741403139f133b12e4129b125211ee118a113410eb10a210310f8c0f280ec50e960e640df30d900d3a0cf10c9a0c430bdf0b890b180ab40a4309ed09a4094008dc0878081507b2072906930664060105aa055304fd04b4046b040803a4035b030502a2024c01e8018400ed00560000) else (if page < 28 then (0x1888bf20b401a6c706d016b4f19d4190048cee0c80246ef0700183b583f80fdbb8d8fb18d3fb10d3ba78cefa70ceb930c4b888bf7880bf37e0ba3690afb2608bb0c88170287c7f10eef8e1b3ceb0800202c00e003f81e40c20570280083fc1c20dc06783040c10007f83841b80cf050018230098030815c08203700c8022c00e006f81840b8058028013c0414902800c004000e0060022920e003081780b8058028008282050018008001c00c0044001fe0f6077036c17c07e8003f01820b805a02c01580a004e01000790007f83c41d80cf05801c29e050018008001c00c0045e028012807c030015008003c81a00b004101c00d40600290100022800c004001fc0820380178083d80fc07703901a80cc06402b010806c022a281080440120050018009e20c905c02a414c0289702b80fe04f02080bc04c00e9602b00fa04d01e00c005a0249602b00d804d02080d406002d01250018008003f810407802f01050018008002080e006a02d0107f83c41820b704c8102c20f804001e40e806802c00e3fc1f20f407883a01700b703c5c02dc13e09904a0220031ec0c105b82bc15209601b7f83e41e80e806082dc0f1fa0f405c02d415a0a904a00d2e00f003f81f40e206c02800be500a803881240700290124001fe0f907403601700b703c7402e016e0af054822005140064826410004902080f00700300100066500a803400e006a02d0148023fc1fa0f107402c015e0ad0387e03b01800b405802b414809c04600f00597804001e40e806802c015c0700378003fc1e20e806802bc0e17b03901a80cc064021008bfc1fa0da06082e01600a004e0248114040b803c010007103601a00a0021,0x1339130712e212b0128b126612411229121111f911e111c911b1119911811169115111391121110910f210db10b6105210090fb20f4e0edd0e860e220dcb0d740ce90c920c3b0b620afe0a740a1d09d40970090c089b083707d3078a072606c3066d061705c1055e04fa04a3043f03e9035e02fa0297020d019c014500ee00640000) else (0x12805401a008203701780a4011820a304c80a25c10801800bff021810807ea9053821004f32097042005e020c104081e7c41d2069990448122da07203501980c804201151c0e406a03301900840229c816807401e00e00480152b02d00e803c01c009002a2a05a01d00780380120055e41cc07603701a00ce0460134e02100b804401e009004001d00a0030010005bc82700b803c010007402800c860280118060026010005801c00c004001e5a050018008001c00c0044bc0a00300100038018008b0814006002000700300117902800c004000e006002232050018008001c00c00455c10c046013005801c008003dc410c046013005801c008003d2410c046013005801c008003cb410c046013005801c008003ca410c046013005801c008003d8410c046013005801c008003d3c10c046013005801c008003cdc10c046013005801c008003d3410c046013005801c008003de410c046013005801c008003c6410c046013005801c008003dfc10c046013005801c008003df410c046013005801c008003dc41080440120050018008002d241080440120050018008002cb41080440120050018008002ca41080440120050018008002d841080440120050018008002de41080440120050018008002f7438f05e02e00780388b843306e01736619e829804d9e0c4c1400209d44c107a01d312047023011000e0060022be02481140120055922b48248025648114086042002800c004ad008a04200280095a0114086005001b1117e415c02ec205fb05700baf416fc144022bcc5bd051008ae8169c144022b785a704f007ade164c13801cb4c57d04e0072c915f4130018c9862305d00eb1217ec168034,0x135512f112c2129312641235120611d611b41192113b10e4108d10360fdf0f7b0ee40e800df60d9f0d480cf10c9a0c430bdf0b7b0b170ab30a4f09eb0987092308bf085b07f70793072f06cb06670603059f053b04d7048c045a042903f803c6036e032f02fd02a40265022601f401c20190015e012c00fa00c80096006400320000))) else (if page < 30 then (0x17807c01f40f207603881a00b0055bc03e0100079034015c06e019ee070835c1a00cf047021c09dac0c105c8158068018d606082e40ac03600c6082e406c03400c6082e416e02800c6082e416803601a0063b81c20d7068033c18c08e02753819c07f037015c0a004f02300bf601ae0b8050026411008700c6d03041700b705a82c014009e04e02481140409a02d00e803c01c00d405a02900a5e01f008003c81d80d005801acb01900ac036013409003c01a80c0053b80bc050027412808cbc03e00fe07d03c81a00ae055d906483141700b0054822010a028ce05f829c11e08a0435c414e08602300dc03200e003de01f008003f81e40d00570148066f00f804001f40f206802a80a40335406a01f40e805b02c015c0aa014bc03e010007f03c81d00d005702ac001fa0df06d03041700b0050027012408a0206d03381820bf04e024811e08a0436702fc15c08f045021801d2c05601f40e203c01800b404800cb7857d04f0270042019e106f835c1820bd05a8248115b00c105a82801320880428062500a803400e006e030014801ef80fc04001fc0fa07403881ac0b97807c02000fa0790340154070019e106e83541820bf05782481152805401a006002d014809800b9e0cb06082fc15e0ac04e024811a08a0426b832416e0a6047022010f7007802000fe071034014005f1804c016007001900b00535c18c0a604f822010e006fd07a036c1b00d706a83100a9b00d706783241880880247e830417c0b80580280081e80bf05e02e016e0b5050026412808801a0063601700b7050026411008700c4001820bc05b82c0140040d806b830416e09904400635c1920c105b8264110018be03f010007d03a01b00aa04d01e5e01f008003f81e40d005801b8066000ff07083701ae0990307c026010007903401600aa04101a80640117807c02000f206802c01540820358003f41f40f906e02ec16a07ca0030010004101e00dc0600208003fc1f40f906f02ec16e07e8003fc1f40f907702f816e07e8003e41c20dc06482800c1fa0e106e82e813c0920454001c20dc06482801320608003fc1820bc05c02dc1600a0a603300d805c028013408802d8c02600b005702080dc032008,0x191918a8184417e11798174f171316d7168e162b15ba155714c0144f13eb136d132412c01250120711a3113210c110500fdf0f470ed70e810e100dc40d610cfe0c9a0c290bb80b550af10a670a1109ad09560900089d084707f1075a06f706a0064a05f40583051204bb043103c0035c02f80294023001d90183012c00c800640000) else (if page < 31 then (0x1fe0f1074033c182070a0020008203e01c00d406001d9b02d80ec05701f00e006e02f003f8839c1c20c105c02a41100700145501a807402f81700b005702a805c0297e07f02000fe07a037015c07d2e05701b807c03001780a400f2805401a006a030014806400b0007e83e41d80dc06082d40f9fa0f906082e015a0a00206382b81500a7051021805e029f9070830416e0af0204001fa0e106e830416e0b504902280815606b01fc0bc05802b811806e0169402a00d003701800a40320079482100aa0440120064018008002d68045002800c004fa07703b01d60ca0554a016c0b405602a00d003801b00c00520088003841b00d706802f41740a004902280c12805401a006e02f0148066e815c0ac055828811402f016c001ba0da06082e015e0a004902280810007083601ae0cf0500183f41b80b5050027410b4e06701b80bc050027809c00f2e09602b815806e03600f806002f01680a8049f00f004001e40e807103601a00ae05001c00c2fc0fe04001fc0fa06e02f00ec05faa0c905882901320859402a00d003501680a4033fa0f406082d414809904280d3f41e80c105c02d414809904280d36016e0a9050026410e018d5064829013208c0440217d01780b705a8290128034bf03f810007f03c81c40bc037017ef83601ae0d0064831012e08802453019807102e014009a044016fa03701b00d506482d410a054d8068032418c09504402140912c05601f40d8030016809003bb80bc05a828013a085ab03580ec05e02c015c09e019003ca015a0a504281a00700300148022a80d403a01700b0055026805000bfa0ec070834019a0c40460132f20ae03700f806002f013003ab815007f03701a007003701800bc05200e0047083601a00c105e82e415a09204782280c1c20df06782e81380920455c01e007f03881a00a004d016e803341920b0050023810bc20df03f817efc0fe07782000fe07602f00dc05f7807c035015807f03e81e40d00570165c01e007f03c81c40d004f0184b815c07f01800bc05402600753819c07f028013c0940460076901c80b4056029810807401e00e0048015d80c105a82c015a0a404600b2f80fc04001f40f206c02e00d405baa0c905a82b4110085b803c010007d03881a00a002d,0x19a9196018fc188b181b179d173916d51671160d15b71554150b148d141c13b81347130812bf123411a9115210ef1071101a0fd10f6d0ed50e3e0dcd0d840d2d0cca0c5a0c040bae0b580ae70a770a1309b0094d08e908a0082f07be074d06ea068605ef0565050f04ab0455042603b5033702d3026f020b0181011e00ad00640000) else (0x161043013c09202600b0038010007e006402000d006102c015c0a004f02480800114907802000fa071034014005b2805b82bc14e06801c00c0052008cc02600840335a029e0a8045011007003701800a404801400600280110007e83841b00d706a830417009204501800815a02900c804501a00b005702a814009200a0047b03781ba0db06b831812c0568003681820b705a82c01400920450102f80fc04001f40f407903600ec06bac0cc03f81e40ee04c8003841b80db06782800c1f40f607a03cc1a40b2fe07d03d81e40d2049021008803c01c009002a9c108037013eb02180ec05e02c015c08c02600b0038010007ad014806402280d005802a813c0920210054001fe0f1074034016006f02780beb404a015008a03400e005e02d0148084015ac0ce03b01b80bc05802b813c08c02100b7c03c010007903b01c40dc06802c0140070030f907083601a00c1054828012408a0300102000e106c03401820b8058028012408a0300102000da06082f416a0b0050025c12408a0207e83841b60d806b83040c10007f830416e0a90500103fc1fa0f607083781ba0c1058028012408a03f0103a01b00d70680330098048023ff03e01be08003f81e40e805802780e006e02fbc03e00fe07d03c81a00b0035014c001c20de06482801320608003681820b8058028013c09504902280817007801fc0f207102780c00530006f83741820b8058028012408a02070833c1600990470230111d00c806082e014808802400a3c41920b80548290110028d405a01f40f2075a403200d0058028012402a005a403200d005802b8140092007ec06d834019a0c40460132500a803400d40600290130022b4022809200a004ff03f01f60f207501ebfc1fa0e106f83401820bd04902280c10007e83841be0cf06082e01600920450102a4112018ff07e83841be0dd05d0248115bb81900ba02400e8039dc0c805f02c015408e02400bbf41c20cd06202b40990007c83841b80d004c8182000da06082f015e0a004e0248114040ad008a0148028013f00f007583a4190068ad008a00c8028013c009804001840ae04f01c00dc0320088003c41dc0ec07401c38419e0b004f82301116007002000fa07903081540a0020e905481c40d3d40ba05782b01560a204500be000c105f02f017008f,0x1a3519c4192d18c918581829177516dd164315e0156214f114a8145114081372134312ac121f11ae1121109710000f760ede0e530dfd0da60d020c9f0c080b970b400ab50a5109d3097d091a08c40888082407c0076a070606c7067e06010576055404f104a5044203f903a2032402e5029c025d01e00196014d00dc00ad004a0000)))) else (if page < 35 then (if page < 33 then (0xb260c802446013007902b810406e0190044d016807902a80f007003501200178183c00e1c0c1e00e6038688310148094042e2029012808c04402175816c097049023c02d61028013405a02901000380113006102c013c07003000c805001c00c0045801c007f03e81840b805802b8143c01320890386602f414a08d04500335819007603401840b0057027812402c0089401e409203701780a4049c00a204201800840220090013c41a20b402600d3501680ae017006402b4003e818408203e01e00e00616007002000c205802b813c041ba0d405a025412408400a50018007d02080dc06002f0100066000fd07c83a01b00b505481e2b405041580a804501b007803801800bc05a029012002af00f803f81e40ec07102c00e0053700b0054829011007903481273017a0ac046822810800cd806082e013209604a0222800c003c818408203e01c00c2000ff07083601a00ba04f024811a08a0304001c20de06c03541a00ba04f0248114060ad0128054029411406801c00dc0600290057f83f41f609e04e02481159804c018de01f008003f81f40f205802b8154053f00e004001f40f207603081600aa05001c008330168095026005400bae0d505002641280880438062f20ce03701780a004f023003ac00e006602000fa05802a81400980208c821809e04901b80a403200e004001e32086027812404c016007002000f5a02320c7045021809e037018809803200ae806b83401920c40440123f41e20c105802b414808c0167c83841820bc05c02c00817803f81f40f20760340160070035b805b82d415a0a9044021c0510007e83e81d80d505e01f3e019008003f81e40d005802b8140092038003d680bc82bc1520a7045015c08c037018802af20c803401600ae050024801fcc1b80d806a8310128054d505682a41320880428117f41e20c105c02b4140040bc03e00fa07903401840b003500cfe83c41d00e105802b40e10007c83cc1d00d806b83540f13605b01fc0f204101c00dc04c016ad011804c02280b003801b80d406201900559306601323009803c816006e02000c802000f0007e83e41a20c105a8102680b401e00e006e035013809002e014,0x18dc18b7185317e217bd178b174f170616bd165915cf155e152f14e6145c140513a21366131d12b9125511ff118e112a107610050fa20f4c0ef60e920e070d7c0cef0c990c770bf90b620b190ab60a5209d4095608e508580802079f074906d80675061e058704fa0496044003ea0394032302cd026901f8016b014600d5007e0000) else (if page < 34 then (0x2fc1700a705002641280880420063bc1740ae05602ac14408a8c02d013008604201e40c20550044001e20e806782c015e070ca03d81c80cc064027012c084022f807803001020610207f03f01f008103f0187a815c0ab051022807602f8083e01e0081030d702b01500318c02600c205501b80d4032008ae05600c4053e20ef05401f8082031d405a02b813002e00af80300082031d806a82e01320960440214031c20cd05802b414008e0447f838419e0c6057813ad010807902a811007803801a8090018008002fe035010007d03a01b00b805802a8110078014e106c035c1aa0d005d02bc13809204782280c1b00b8050026411003500a8017fc1fa0f6077037817c07ef606f03601ae0d506302e813809904902280adf20d505c028013208801a805400bd60cb05802bc14c08e01746013005802380e0040019004001fc01d00d80680324110070024011400bfa0dc056828013a0990460217e41600a90530290110028fd05d82c015e0ad05202300591802c00e006a03100c805800b9008403401600920440188090028005c804201a00b005502480d4062024002de416c07601f00e006e03200b4c02100b004401c009004001900a0030010005da05d02841320920454001fa0f1074034019a0b00387f83c416e0b0057829811c02eb705782a414809904400a2000ff07b03b817c0ab04f027012408a03f4001fe0f607703801ac0ce05f02780fc05eb7857d04f02700c2021ec06803341880c105d028412408a0264b015807d03880c005a02400ecd816c07601f00e006e00f003f402dc1600a90520220051ae0cf05b82a4110087bc03e01ea08003c81a00b004101ade01f00f504001e40d005801c00d7341920c504301530016c07901c8067f41e20ee06802c00f2069024d2019007903881600a00490230022b4035c19e0b7054822811000a0034b01680ac03a01b007803801800b80480155a01ae0cf06302dc15208a044002800dec0de06b835418c09602b78835c19e0af02f811ff41e20ee06802c00f2069014fe83c41dc0c905481c3e01c007f03c81c40c205701c00a4041f00e004001fc0f206102b8124070029010700300130021,0x18be184e17f81787173016c01677162e15d8159b156c150814d914901447141813b5135f1316127f11e8115110ee109810010f910f3b0eca0e4d0dea0d940d310ccd0c500bd30b6f0ad80a8f0a2b09c8097208e7085c08100793072f06cb0675062c05bb054a050e04d2046f03fe038b03010281022b01e2017f013600b9002f0000) else (0xad00c605b82bc13208a044002800de00e004081f40f31804c01840aa0350148064011e00e006702000e206e03401840bc058028013c08d800490200026e00fd076833410007103401400610007e83d01d80dc06d02d413c09204501f2b4032418e08a027811c015fa0f1074038419a0b00386b02180f207602f015c09202600b0038010007c002000180099dcb7c59305d82700399c06e02f014009e046018008001c00c00453819c07f030814009e046017fe83c41d80e807082c00e17807c02000fe0790398160070035f406082d415a0a904a00d3d01b80d706a8310128054a082600b00380100064028008fd078828c052025002fe836817a0ad04f0248115ac09803b01780ae04f024810406e0190047882c014600f003fc83601a00c906302a4091d80bc05682a814802cf907883a40b0050024811807003001480980110007083701aa0d006482800c1460409401a007003501680a404c0089a02d00fa07401c00d405a02900a4a015003801a80b405202600452019006802c013409204400474035c1aa0d0067833410c08402a0123d81bc0d706a833c19209602b4001fa0f10740334160070b0038010007f030816009e0209602b00fa06c01a80b405200c8003f41f20e806a8324170078b003800fe07d030815c0aa050d806a8280132096044006002bf00a803e81e40ec06802c00dc05e0290044d816c03b01c00dc06a02f013005be41e20c105f0264081f20f106082f01320409402a00f206801b80bc052008e006402000d006102f01600aa04d0248022e014609903f81e40ef7807c02000f207603a01600532805401e40d004101800b4052008002f4035c19e0c904c8122000ef07083701a00cf06582800c1d00b005182200512805401a007003001480340100058003841bc0d706802640c19e0c906082bc14008c0447f83041600a303780bbe41d2071034c001e20ee0740324160070bc03e010007903b0184092038014fc03601700920450218108071034e802a412408a04302100fe071037d801c008003f81840b804f0105b027813009704902181092e05700ec06e03001780b404c00e,0x184817d5179917351691166215f11566150d14b7142013f113a5131b12b7126111f0119a114410e0109710410fb70f7b0f250edc0e450de10dcc0d680cf70c930c2f0bb20b4f0af80a940a3009cc09680905087b080a07c107780714068a064105dd055f051604a5046903f803a1034b030202d3027c020b019b012b00c700710000))) else (if page < 37 then (if page < 36 then (0x1fe0f1070835c132060fd07c83c41d00cd05801c2c00e003c81840b80580248107841ae0b705482640314806401600a004f024811000f4d05701b807c030017809801d7807c01fc0f207402c010406ffa0bf05c02c015e0ad054829011808801600a3841920b804c82580310007e83e81f20f707603a417807ca603300d805c0280134088009ff06f833c17409c049022ac20f004001f40e206802800b6f20e004001840bc05c02c4001820b805802800fa03d016e082f01700b705782800810006082f01700b70578283f41c20d806683040c16106601b00b8050026811005b6105601b007803001680900192e05701fc0f607701800bc04c00e9b02d80f205701f00e006e02600cc001fe0c105c02bc14004086042002e000e106a8334132060ff07c830417c0b004c8102c00e004001f40c205e02c0156000ff070835c1920a00305f01f80c105e82000fa07403601730417a07d01efc03a41cc0e406402a3fc1e20c105a82c015e0a00206a02100e805c02c015408802400a00300100058c83801980c803081700b0050027813409204401000300114904c016007002000c80500113005802200e006a029010006402800c0040016c00e003c81840b805802801077715f41b40a204f027012408a02d008803c01c009002ade15f41b601e00e64a2be82e814403a0110078039e20d806483181520880245240aa04401a80a4018008002d2410804401a80a402800c00400175c14c099047022010e0470037f02c015a0a004702140fc07903480a65209802c00e004001900b0023bc17e0ab05102280552805401e40920410148090011e20ee074033415a0708003041780b505802640819c07102f014009e04601800bc04000c0044001fc0f107402c00fc070007801e500a803c81a006a0300148017b51c0e900c8034016009e049003f782e815c0ab05102280550007f83f41c20d806802e81380850304001fe0e106e036c1b0060ff07e83041780b805b82c01412805401a008203801a80a400bfa0d806a834818809402a7f83f41820bc05802bc140040f007402e01600a604401c00514004001fc08203c01c00dc05a020,0x1879183017da1776172d16c916651601156a152114b0144c13f61392133b12d71281122a11e1117d111910a810370fe00fbe0f740f1e0eba0e630df20dc30d7a0d170c800bc10b5d0ac60a6209ae096f090908b3084f07de077b06fe069a065105ed05a4054d04c3045203ee03d6037f032902ab025401f1018d013700d400710000) else (0x54828812408a044d1024811408604273035819c0c8063811b981ac0ce063821808da80cc0640314108044e406a03301900c50225f01f808003f81f40e806b01e00b63205002780bc0520200060023c41c00cf0608180052027003f8833c1820b7057829805dd00d706a834019e0c905102481140859402a00d003801780a400f980920450218098006d706a83041700b704c822010b580a803601a007803801680a404800c0047883a01c00d504c82140c0048f607703a01ce0c60535e01f008003e81e40e605801c00dfc41d00d506482641100850246b83541820b805a8288132092045021fa01aa0d006482641100850246b83541820b805b82d4144099049022ab814809404402140980480175f81fc08003f81e80f206102b80bf11836817407f03e81ec085a00c105802881320920470230115aa0cd05a82a414408a042f402e016a0b005482881140850145e01f008003f81f40f207302c00e35419a0a404a022010b6f0afa0c105080780397c07e02000fa07a03a017005bd00d006202a011005702380a000fb60d5068033c19a0850264b815a0ab03700f806002f013003a020f606d03041700b705a828412c09204500dac207f03080bc04001f00c801fb01aa0d0066832811804cee06b834019e0ca047013abe022e580ac03e80c005a02a0120032580ac03e80ec06002f01680900196102800c004000b00451024c11405a01d00780396103f817805e02000f805a64112028f10688138099d00b805b82d41600a9051024811408801450018004101f00e006a02d0107f83e41820b70580280081fa0f906082d41600a00207f83f41820b705a82c01410007e830417c0b705a82c00810007f83041780b705802a4081fb03e80ee9c0ce030816c0a004f026811801dfe0e106082dc152040fd07083041700ad0205c01e008003881b80d8068a004001fa0c105c02d41600a004001040780380180082000f907a03a01ae0b803c5e01f008003f81e40e606802c0156500a8034010406e029003ff83b816e0b005782a815202e,0x175b171f16e3169a1651160815bf154e14ea1487143113b4135d131412b1122711c4117b110a10a7102a0fc70f4a0ee70e760e1d0dad0d570ce70c760c2d0be10b7d0b0d0ab70a4609ae094a08f4089e0886082207b10767071106ba0698066905df057b052504cf0479041503b1038e031d02d4028b02340182012b00ba00630000)) else (if page < 38 then (0x4001fe0fd07883b41cc0d506082fc1780a204381f2de83681740ae051010805c022f807002a010007903a01a00c205c02c00e00520240047e83541780ad0500274133700b7050026412808804380635816c0ac03c81dc059ac0ce057012408e02ec460ba04f816808403a8003fc1fa0fa07883bc1d80db06a82880f9d40ce066032c11404f026ff835c1a20be04f821f3017a0ac0468228109ac0ce056012408e02cd505f82e014e0a004c822010e08400c4001fe0fa077035c17c07efd076034019a0c404e8132f20a804201e40d004401a80a4028008002de415007102480e0052024b003f41ba0cd03c81840b0050020ea033010e04c02481175c1aa0b8050026410e018cc0438130009fa0f10768130059ae0af0530264110087023801a000f107603a01920b003850415006801c00d405a0290046a021c0a8004ff07e83c81e20e806802c01440708003fc1fa0f407603981c80bc05101f31815e0a904b022010fc80b4056029414408401a80170015808003601040700350168080018005fd07903c41da0e60517f83f41e20e806782c00e1bb8afa0a202d010807402200f0073601ae0c906202b41440920468228110048d4064031415a0a90528112000ff07903c41d00e607202b4144070b2457d06b83541440a004c824811404101c80a7a01ae0d50668324144092045021e881320920450227e41600af05682a414409904902280d2028e805c02c015e0ad054828812408a0146b83541920af05682a4144099049022ba01b00d706a83241440a10490228091fe0fd07d83e41e20e905156807303601ac0d5068033819208a044015c09e0480050013fc1e40f10778390145f20f207883a81d20a2ba05b028813c09204502180ae03600c805ffc1ee0ea07202dc145fe0f907b83a81c80a2ea06d033819608a02d813ffc1fa0fb0730390145bb814409e04e02481140860278108044012007802b6819c0cc065822809e04dea06d033019608a02d8137f41dc0ea07083781ba0cf06602e812408a027012b77164c1440420116d030416009c049023811408604200bb2414409204502273b19340859d0c96042e805c02c01520a6052028812408a,0x18cb182617c0170f16b91656160d15c4157814ed1497144e140513bc133f12e81292120711b0113f10f610a0107110350fd20f7b0f170ee80e780dfa0db10d4e0cc40c7b0c250bb20b280ad20a5409ba094a090e08840807078a070d06b705f605ad056404da0491044803f203a9030202ac025601b2017300f600ba009500700000) else (0x6b02d815007903b80a3f81d80dc06482140fc04cec06e03341920850265841e008003881a00a004d02280c004000e0047802b0082031ff07e83041700b70568282f20f806402a010007903a01a00b005002480e0060029004001ff41e20dc068033418808c0266b02e016c0a004c825011e08500c001e000ff07e83e81ec0cf06082f817a08503f7e835418209d04c8217e016c08003c81d80d005801f00e006e03200b5c419006802c015c0a0049003dc01fe0f007782000e20680280138061b80bc050027413208c042d402140500068003fc1fa0ee07503901ae0af04f027010a07eee05f02bc15a0a604700bbfc1b40bf05b827010baa0c905b828013208500c4001fe0fd07b03981c80de05f02880fdae0d5050026412c08500c7e83b01b60cf0668230099820bc05b82bc14009902059305d02b814409e04e00bbc010a0700037802b8100071034014009e03e017809bf41aa0bc050027410b7e0b805b82c01520a004c823410a02800c5c02d81600ae054829011008501780a000fe20c906082a413208e0440214051ae0b8050026412808800c4001fe0fd078833c19a0b00384b015806c02680f006a02d014fe83c41aa0cd0428133f41d80d5068033410a04cd4042815000de20cd060826411c085ec06f83701b60d00668230099fa0f106082d4132040f807003501900b8050026412808802c0062900fd070835419a0ad03401600a004c02480225c0ae03681ac07c030017803a9006802c01400920430045040a0030010002c0117902800c004000b0047e83341820bc05682900596007f83b819e0c9063023810006102c014009c020f2077039019e0cd06302a412c088043813b5416e0a9050026410e018b803c0100071034014009e02ff005602000e206c034014007802d0120032580ac03580f006002d0120033541820b704c821c0310007f830416e0b004c8103c01500790348126b015006c034010407003501680a40180088003f41e20b005401e40d204c024cb815c071027810406e02f014e802e01600a205002641100860420062000fd078833416007903481275819c0a8024811c051c80b4054029414408401a8017fc1fa0fb07883a41920a2,0x18ff18b618601817177f175016fa162e15cb154e14c3147a13e3137f130112ab127c11e4118e114510ef1071101b0fc50f6f0f160ee70e6a0e210d970d0d0c9d0c470be30b7f0b360ae00ab10a680a0509bc0932089a083607df0795074b06f5065005c60570050c0482041e03d5037e034202b8024701e30166010200b900560000))))) else (if page < 46 then (if page < 42 then (if page < 40 then (0x3f41d80d5066832411804ca603300d805c0280134092005e004001f40c2058028013408202d0070022000ff07e83c41d60e80385680a4032011406802c014009e04d024802bf41c20d506483040c1fe0fd07083341820bd0500248114060fd07603041600ad0520214059c20d706082dc13208800c7083541700990428063fc1800b705802a411c071037813c081fe0fd07803841400600288126500c105b02c415006801c00d4052008ff07e83841ae0c104c82481140600205201fa0ec070834019a08503401600aa0500260124011d00d006702e016e0b0054828013c08c045022010c0280075201ac0d406703200d0058028012400b2c05c02c01580a905302200d804d01e00d406002dc0042010000949042011006a02d00a002000b2807802a01080700340104070035bc03e01c00d605b02000f20680300160083500840248027fc1fa0e106e8304160099049022810e04080034019c0c105f82dc1600a9050027813208502000a003000eab03580f205e02c015c08c037003fc02a010007903401600ae04101b80a400f0007e83e81d80d906a83140f96c08603c815c08c04101c00dc05e026007002000f2c05601b009a04101a80b4053fa0e106202b815a04c0177882c405c02cff07e83c41dc0d005681c3fc1fa0f107083601820a004902280c0040d606a03300ac049022c001fa0e106a8340132060fd07883541500600140063e01ea0eb06a02d00e99808402600134019c0cc05802b81580a205002281100860427c03841be0d906a0320130058ff07e83c41600a80380138098028a804200a0009a808402a001338198051024fe83c41c20d506082640c144098049022810c01800351022810c08402d00e803c01c8003fc1f40f6078837819e07eb805a028013809904b022010805501a8063f810807e0027802100e0004fd07883b81d80e105801c3f41e20bc05682a410a02cec05e02b41520850165801fa0ec066832410a07903081600a004c020f403601ae0d006783241880888003841bc0dc06b8340140099ddc57d05101840be04f02100e804401cf406e03541920990428153681a00ba058026411c08c042d2019c0c805402140d005802480a2900d4067032010a06802c0150093aa0c40520264118085,0x19b6196018fc1872181b178e174516c81665160f15c6154914e6146813eb1339127b11fd1158112910c510540fc90f9a0f100e440dd30d490ce50c410bdd0b870b580b020a780a2f09d809820939090a0873081007a007710742071306bd0667060405a0051604e704b80462040c03c3032b02c8026401e4018e012b00ba00490000) else (if page < 41 then (0x7e83c41900c1052023009002ce906a03301900c502a8137a01820a90520264110028a703380dc06102b814009e007ce057027811e085ff07e83ec1e20c905802880e1fa0ec068033419208503081740992c067033015806c02700f006a0299402b81580a803400e006a030014801f581a00c105c02d81600a504c821403000794035016c0a804281a00a8041014ca016c0ae05401a0070030014801ff41d80db06482a010a04c0145581ac07903081600ae04f01b801f5816c09e04b82140afc00ce04001b80c205e02c015c0a004f010003800fc0c0e406a033015408a0058003841a00990450218108060024006325836819005a024010bfc1e20e807082bc0e1d20d8054829c140099044021c031dc0eb05802bc15a0a604700bbc01c00ac04001b80c005002680f0060024bc03e00fa0790340160082035014ff83f41c00b004c8180080031014cd016807902a81040700350168017f41c20dd05a0254108035d405a027012a08401acb015807d02680d406002d0127402c015209904b82541100870147e83c41d00e105802b014009504702281100840387c03a01800b405802a414809804400e0051c0c0e406a0330193a01820b7054822010e02800c7f83f41dc0de06b82f816e07eb805802a414c08801a809400b7007802000e206c035814006002fa204302100b404101e80d403da7cbcc57d051016804401e00e53819c07203701980c805e028013c09a04601d007000b7c0b0057829811c071037813e000ff07e83d81c80de05f029c14407eff07e83d01d80d506082f413c09204501f2680fd06082f40e803801a8090029fe0fd078030414004001880a6000fd07d03d01d60dc06581f3c015008403c81a4009fe0f606082e016e0a604b00da500c805401e40d004802080d400b980ac0068017bc17e0ad055828811402de605b02b81500a705102100530007e83e81e80d506602b011a08a04201f3a01aa0cd0648264091fe0fd07883a01900b0038012005c02cff07883201820a9043812005dfe0f1064030410804801b80a404fa808403a01840b005502680d4048008002e40210090004fd07c01f80f205802480d40312c07e82b00fa05d01e00c005a02400650018008002080f0070009e807302c015c0a9052022010a028003f803800a2049,0x1a1719b4195e190818a4186818051795172416a6161c15ab153a14d71466141d1379132012a21256120d119d113a10b0103f0fcf0f5e0f080ebf0e5b0deb0d470cbd0c7e0c1b0bb80b550ae40a810a1b09690906088807fe078d072a06c6067d061a05a9057a052404c1043603ed0370030d029d021301e40181010300ac002f0000) else (0x3841be0d6064831413208502b8062000ff07d03d81e20be03f01bf841be0da06482c013e0990428063601a00c906202200ae047003f403841be0d806b034019209904402140ae04800c7c02000f207402c015c0700370100064028008f806b02a010007903b01d00d005e02c015c070030014801fa01ac0a904402140ac03601600a35015c054007801eac0d603f81d80b605802b815402dd00c105f82dc1520990440214050018d506482e01400990428062500a801c00c005202400b802000f0007f83c41d80d005781c2000f1076033c15e070ff07e83c41a00af03c81a4053c00d604001d80c205e02c015c0a0046010006400f4e06703000dc06102b8140080007be03f016808003f01d00d803c01c009002a000ff07d03b81bc0b703f7c038010007f03c81d00c205802b81400700208003681820bc05b82c0138099042fe83c41b40ce06482ec15a0a004f0214059fa0f1074038415a070e806c035c1a00c904401a408ffc0ef07001fc0f206102c013c082037bf03f810007f03c81b80bc04101bf6034019c0c905e02ec1600ad050027810a02ca703380fe071030814009e0460077e838417809d04c8217601920c606201e40e2069fd07083681820b8050027010a071018dc01e008003f81dc0e206802f8140061d00e106a83241100850245841e00c003f81e40ee07103401840a004101c00c3f41e20dc066832410a04c8003fc1fa0f207883981c80d005802880e1f00a804001fc0f206802c00e006e030014801fc01c007f03c81c40c205802780c0052020fd067030417a04e01668832418004e0207c03c010007f03c81d00e206802c013c070030b405401d00d004101c00d406002d01480500116007002000c205802a814009a020a003fc1800bf04001c40c204101c7e83c41780ad0520230059d00d706803241100850348116920d403a01700b005502200535c1aa0c105b8264110085ff07e830416e0ad04cd40214032009b004001fa0fa07a03b01c008003c81840b005502800830016c04000c805c00f920c105c02a414808803c81c40d3800bf05b02b815609e01f74035c19a0c90440214091d00b705682a41100850147403001700b7054822008002e0146b02d813c097042801fc010a07002d00e803c01cbe03f016807e03a01b00b803c01c009002b401820b805b02c014a0990440214030007d806b034019c0c9062022010c0480237002140c0006,0x1b821b121aae1a3e19db193718a017e21772173616c5164815f21581152a14e0147d13d9136812de128711f0117f10f510ac10490fcc0f5b0ec40e530e0a0db40d370cb90c630bbe0b680add0a4609bc0973093708a008090798072706d1066e060a05b4056b053c048a044103d1037b032502cf025f021601c0013600ac002f0000))) else (if page < 44 then (if page < 43 then (0x6602b013808d043f883b817c0af053023805d6007002000c205802800fc04001fa082b80dc03e01800bc05400ea603901a80cc06402100d805c027011001be01e008003e81e40e8071034015c0a003801800b7c019c08003881a00bc04f02300bff819c08003f81e40bc057028013c08c041017fc03c010007f03c81c40d0058028013c0700370186b02d816807903b80d2000ff07d03d81dc07e02080ff1282e80757a415c02efe07002b80fe07903701840ae03e01800bc04d7807c02000fe079034016006e029f405e02d41640a404c80d37715f42c00e005102000c205802b814008403d01d008804001efd07883a01a00cf05781c2b0150041018c001fa0fa07a02f00f806102eff03c01c007f03c81c40dc06803081600ae03eb805a8280132096044015402a005b805a82741320960440063c01680a803c81a4069fa0cd05a8274133fa0cd05b02d415203601670832416a09904b0062d815007902080e76c1a00cf06302bc11c07f03881bff81ac0b603c81dff81ac07903b80dee00f004001c40d004d016fc02a010007903b01a00b003801800a40480088003f41c20d00668324132060ce06601840a3800a803c80e406b4004001fc08203801b80d405a020ff078830415e08701b80a404ffe0fd078839c1920b005101c3c41de07f037c001fa0ec07303901b80bc056829014407c0167e83501820bd05a0254108035fd070837c19e0c105782801380870206802e01680b00538280132088043821006a018fe05f82d815c09d01f5501a807902e015408803500cf783a81cc0df06702b80ff4e087014809ff41c20d005b02640fc06002a00dbf41e00e105681c0092045002f4031816e0a904c822010e028e805c02bc1520a2049022810e028ff07903bc1c80cf0516ee2be82880f605a02100ac04401e00e6702b80c205f02b80bb801ac08003b01840bc05802b814008c0370100067e01e007f03c81d80e807103401600a002fd805f82e016e0b0054828013208804280a0031ac0bf05b025c10a057f006602000e206802e014009a044016f8038010007103401840b805802b814009e02ff806b02000f207603a01a00bc05802b811802dfa0f106082c015a0a404280b3bc1cc0df06b031c10c046,0x197f194318ed187c1818178e16ea167a15e3153f14f61492146d144813b1134012ea121c11c611971133109c102c0fd60f8d0f510efb0eb20e760e060dca0d8e0d370ca00c3c0c0d0bd10b600afd0a9a0a6b09d3097008f3085c081307af0759072a06ba065705f40584053b04bb047203ce034402ad026401e7015000b900560000) else (0x3601a00b7058028013208e04402140314409e04e021810800600257027813808704200b8009e00d405401e40d2054f006703300a39c0cc05a0144069b40ae04f0270124085017001bd81e60be05d82dc14c09601b6b82d41520a004c822010a018a703380f605e02d814009e0460075402100d004401c00d406002900a0030010005f005402000fe071034014007003001780a400f6c0a803b01a007c03801b80bc0520160047803801500790348183f81e00a803f01e40d36c0a204f027012408a04200d8009e00a804001c40d004d01c00c005a029002fe83cc1b60d806a82500a9fe0fd07a03b01b80c105e02781380920457f83f41e80dc06082f013c09c04902280f9e00cc038003400bfa0f106a030414808c02a00b2e0160078038010007103401840b8050027811c060020d106481c00c1c00c906281800a804ca003000f206102080dc05fe80bc05a82a413208501a7e82e016a0a404980d3fc1fa0f6070835c15e09c04c824811407eff06b82bc14009f04cff83781b40cf05d02dc14009c04c8217e01e008003f81e40e206802c015c09e0380186b833c1920c404c8123a01ae0c904c82140c2051b805b82bc1520a404400a2b405382500ce054022810c06e03401780a004f01c00c005200ab805b8280132094044015c02e007f806b02000f207603401780b005702300e002dd00b805b82d41600af054822010bd00c905a02640ac04e02400d26c0b603b00f8070037014806400ffa0f10540214082034018fe83b016a0b005682140594803401600aa04f0268124010007e807083401920b804c8214090018e106482e013209400c7f028811408603f001bf41f00c904c821c0f2058ff07e830416e0b50206082dc152099044021c0f2071034ea83241820b504c8062000ff06082f01700af0506082e413203401478030417209903c81a40696107801fc0e2068028010405f0007f83e81ec0f207883901bc0a203f7f83c41de0e405f02e016e0b5051025806d6007f038019c0a804001840b00280107a03b01d00e50620292000ff07d03b81ba0db05b81fbfc1fa0fa079834816e0b58003fc1e80f207883b01d00c405202880e0064ff06f02dc14009f04b023bc41a00af0500230110087,0x196a18ed1897184117f817c9178d172a16c7166415f3155c14c5143b13f213a9133912af125911cf1145110910a60ff40fc50f7c0f250ecf0e860dfc0db30d360c9f0c560c000baa0adc0a6c09d5096509020891083b07e50774070406bb0672061c05d30563051a04c30487043103cd034f02c5024701fe019a014400ac00560000)) else (if page < 45 then (0xf006602100e0049022f803300a2049bf03f810007f03d01d809e03ee0607d03901b40cc04dff07e83841ae0ba057826412408a0307203501980c80139602b00fa04d02080c005a0248003fc1fa0f207883401520a203867833415a0a9050022010ffa0f1076035419a0c405681339c1bc0d806b829c12c056f907882a414809904400a2d0158074036013408203801a80c005a02400a4001fa0f407603541820bc057828013809204501f0081680ac03e81d009a03801a80b405202400a78833415a0a00470222580ed05601f406a02d0148033fc1ae0c104f826410ffe0fd07883b01aa0bc04f027012408a03e7e83b01b40b005782b414209904902280592c054829410a07102680f006002dec06e03541a00cd042813354148099046021408bfa0ec06a83401900850260123a01c20d806483181100488003fc1c20df06d030415a0a004e024811404080030417c0bb05682800817007802000fa0710340134053680a803e81d00d003801a80b4052014002ff02d815c04101fff03841be0da06b033813c07f9603581980ac03e815807803501800a6d015007403400f007003501800a4028005d604e021c1080560024a015006802280e00600290040017c41b00c906002d01500a004c825010e04801c0062500e005a02a01440840340180082038a0813c09a0300178080018008f107283601920880428122520fc04001f40e806102680f005bba0d806b835419a0c405d027812809204501536c1b00d706a833418809402a5e41e008003e81c40d004d0187802b8062029fe07c03581820b904c81f40f206802b01040700290106c035c1aa0c906002a014009904281a008c04001c00c003000ea083381980a804280c005a02801000230016807d03c81040700350180090040014d604e02140ac006a082180ee04601b80cc01c008003d702a00dc06801f00e006002f014801e000e8070835c1a00c9050026410a0600240063f01d80c005a02c015a0a404e02300fa0410164a01ec0ee05d82dc15e0a804b01a007003601800a400ff80ce05701f001fc00ce042818001ff80ec06002d01600ad052027011804101a80b3b01780b4054821406802cfd06a830413a0990465c01e00c005602000e206802681035c1920b8054828013208401b00633015c0ac0170037a01b00d706803241600ae050026410a04800c7802a0100071034014009e03801800bc052007,0x1b601b171ae81a841a3819bb1980191c18ab185517f2179c174616af15fd1573152a14c6147d13f3136912f812a2125911f611a0110810b1104d0fc30f870f240ea60e1c0dd30d620cbe0c400bdc0b860b150a7e0a1b09b7098808d7080c078e070406c8065705da054204ab03f903bd038102ea0294024b01da016a012e00970000) else (0x3fc1fa0da06082e016a0b0050027012408afc06001f40f206c02e010406a0300107f83b819e0c606082e8142092045013b801a807d03c81840aa05002200800292803400e006e03501780b4052008b0038010007f03081700ae049ab03580ec06102b813c0920169402a00d003701a80b40520268c01840ae05501b80d4052019a403200d006102a8134092008b001fc0f206102e016009e020aa03500fa0790308154088014bf03f80fe07903701840ae03eff07e83c41dc0e805681c3fc1f20f10770340152070f906a82e01400990428062f016a0b2054826410a0348003e41ec0d505a82640f1fa0f907883b01920b00386c03541820b504c82200312a05501a807402e015808a480a403200d00580250024c816407201d00d8066022a203100c805402601140094606301980ac04e023801a880c403201300900450025481a407202d01580a60428b02580ac03600f006002f1404a015006801c00a80132418c0af053025810ffa0e106082f81700adf107703a01c20c10387502e815c0ab04500aad01580a80528210049c80ac0540294108024e405a02a014a0840127202d01580a504200939816c0ae053821804d8c0a604b0238110087d405a027013009500a6b0278130097043005b5816c09e04b821802dac0b604f026012e016e0060028413c09c04c668324148094042f5036819c0cb0257903681ac0d30297903681a80d30297d03cc1ae0d505b82d7f010a07c0037b03cc1b00d706a831812c056ec06a834019a0c905d027812408c0450214099e60dc06c035c1aa0b504a0152640f2059bc821809e0490130058010007b803c00f207103601a00a0041ff07e83841be0c105c02c014009e04e02481154409e04e0218108049004f083341820ad05002381117007801f40f207103401340537905402100f2068026812406a02900a0016e00f003e81e40e206802680c2c904a015008a04302100d003801b80d4060029fe07e03c0102079,0x165e15d4155714da145d13ec1388132412c0125c11f81194113010cc107610200fca0f740f1d0ec70e710e1a0dc30d6c0d150cbe0c670c100bb90b620b190ad00a870a3e09f509ac0963091a08d10888083f07f607ad0764071b06df06a30667062b05e205b3055004b90456043403d0036c02d5027f022901c5013a00d6003c0000)))) else (if page < 49 then (if page < 47 then (0x2500a803881240520260120022e00f004001c40dc05002480a63204601b80bc032007a8038815c092038014809802c00e003d401a009e04901c00dc06002900b001e320a803401180700290130058010007c804c01a00b005002480e004e02000c802000fd60d0067833418808c03681322810c0840050018009d00d706a83401920a20490228110048e8073832418e0b505802a414409204500a3f41f60e6072036c145da0ba05782b01560a204500bf581820bf05a82c015209904402140ae02800c7083341600ad04f822010f9009802c014009204602200e004001900a0022b404a015008a03400e006002f01680a40150007c83d01d00d806002d015009803c00e2b015006c034010406a02d01480300110007e83d01d80df06e027813809204501f3841b40b505802bc15a0a4050827012408a0167c836016e0a004c822010e018a603300fa05c028013408802d8003c41d00d005801f40da04dddc57d05101f40c205d02100e804401ef907b83a81c80d70517c83dc1d40e6072035c145c00b603f818008203fe405a02b01500a5014db02d015004101cf883000f2059ff07e83c41d00d006602c00b8050026811006002d0100038011fa0f106e82b414808c03e80b2e01600a9053022005a025002ea82ec1700b705a82b4148034c805102780b404801d0078039fe0fd07883841be0d5056827813809204501f2000e106c035c1aa0d005d027813809204501838181f40f207503501980c9c20d505a82b413ba78c22042cc056027011a084ce057027811e086f205d02d0166032f205d02d8166032a704380b804fc00ce0660147801080600027f03dc0f2077ed06601b405bba0cd03e8177a4192079034df810407f5a419804cb260a801456906a01538019c0c803081780b80580278134092046018008001c008f807803800fe07903b01c40d006102c01040780380185f82000fe07083701a00a004001fc0f206e02b80fbe018007d03c81a00b004101c00d4060019f804c02000f206802c015c06e02000c8023bc1d80e806783341920c40460220098048f007002000e206c03081600ae04f01780838013006102f01600aa04d01c00d4032008,0x18d2186e180a17c0174316c6164815b1154e1505148813fe13b5135212bb126511ce114110b610390fae0f170eb40e500dec0d6c0d230ccd0c840c3b0bff0bd00b050aa20a3f09dc097908e2084a07f107b507900754071806dc06a006710642061305e405b5058605570535051004eb04c60408035702b20228019e0114008a0000) else (if page < 48 then (0x2600300060025400a000c004cc03881700a004d02200c005a02000700235019804c024811400d0006a02b413207d03c81d40817007803500fa07902a014009202d80030416a0ad04c8103c41a00cf06302fc1740b604f027012408e045013807d6007002000c205802a814003b6007f038019c0ae04c01e40c2058017460130079030815405201900400173010c04c00374031c1700b0054821c05128054022810c08403400e006002f01680a4014008ff073030417e0a7043009a500c005401a008003801780a4009740ae056028813c09204500b80520250035680a482dc132097045011805e0290070028011fe0f106d03401820b8058028012408e0450220081da0da066032c0950007f83f41b40c105c02c013c0920450102000ff07d03d81d60cd065830413809204501fbf41f20f507503981c80a29b02d80fe07301f00e006e03501354026010a009ff078830416e0a90500102c00e003f81c40c20580278082900fc07883a415207c02c013c00f90084034018409204401a80c4048019002f8833415e0ad050022010f0007c83841be0d006082c01320920450180081b00b8050026411003700b801e000c105b82bc132040b003800fe079030816009e020f106782c015e0a004602235819005e02e81600ae055028012408c01600a8023c018007f03881a00a004101c00bc041b80bc05a82b414009d04cc001c20dc06482640e0060a404001e00e106c03301900a003801a00c00588c815409a0350148050010005b4e0ae04e80bb841aa0b805a826412c088b003800fa07103081600aa0208003c41d00cd05681c2500f906002e413206802000c2980cc06001f40e205c028011008000cbe03f010007f03e81d00e605c01e60026412e04000b801ff01d80c406002c015a0a404e026411008501e00b3500e806802e01600ae0550280134092014004001f841920b804c82140f20710348063e01e007d03c81c40d005702680e006a030c9063830008e040ab03580f207302c015c0aa04600b62106d030017405a02000eae00f004001c40d004f017de410804401680a4028005f1067833415a0a0044021ee00f003e81e40e206802800b6ac0d603b01780ae04902300dc033d80dd06d02c015a0a404f024811808a0167482a40f2069e806c03401920c6062028812408a,0x1a521a2319f4196a192118bd184c1802175116ed166f15fe15cf157914d4147e140d138312e912451209117e10e61090101f0ff00f9a0f360ec50e3b0de50d4d0cea0ca00c3c0be60b420ac50a6f0a180980091c08ea0894083007e6078207040693064a05a605020492040803cc035b030202ab025401fe019a0129009f00700000) else (0xad00d706782dc1520a20490228014006e806082d415a0a904400a2c915f41aa0c905c028010a018b0038010007f03081700ae055b0038010007f03081700b0057b2457d06a82e01440a0049022810a06102c8126c00e004001f40c20550248082680b403e815407803801a809000b6007002000fe06102a813c041e207902080e7841ae0b804c822010e0188003c41dc0d005801f40da02de106e035c19e0990307e83841ba0ac046821e920b805a828013209604402100aa0440120030010005b8050024c110018ff07d03c41c20cf05b81faa80d403e81e40b00550268110029ed0788336900c803401600a00490220017981ac0ce064031c091c80d40640314108005e006402a00a2028e006402b00a202ce006402d80a2036df06781840bf9e0cd058027413208e0445e02ac14807c035819008003c81d80d005e02c015c0aa04902352019007903881600a00490220022900c8063821c0d0058028012400b9008403401600aa05002480b4048014002dc027c132094044021c0310006d03041700b705a82c014009e04e0248115d80e106783341740b004e024811808a0440132000ff07083701a00b005702801180880430183f41e20e106682a011805502481140514806401600aa04d0248118011fa0da05e82d413c085e006601800a2049a403200d00580248118089e20cf0578280118088e606b032018e08602b8126e016c0a004f026412808804280637c17009f04c8250110018ef073835c17c0b805b825806d880b50568250110085ec06e03541a00a80428130051fa0f106e033418808c02664012000c004bf05c027c13209404400631017e0b805a82c0152099044021406c02800c628214092045c105f82d413208804281e40820390165381fe0f107782a00c2057014001fc41a00c405a02300c205d02a81300690007883b01a00cf06582c011e070c804301a00b004f024811804c016007001ff41e20e106f036c1400920450182920f803f81f40f206802b8156900c8063821c0d00580280124011b60b805b82d01520a20500210068018f107282e016e0a9051026412408a04400a3c41ce0b805b82a4110028d805f82e016e0b005482881400990490228050018,0x192c18ac185617f0178c1728168e162a15b91555152614d0146c142313da132812ec129612251202119e1155110c10d01094105810290fd30f070e960e250d9b0d450cad0c160b7e0b010a9d0a540a1809c10978092208b2085c07f907b0074d06f706c8067205db05ac052f04be044103d0034602d602720201018400fa00a40000))) else (if page < 51 then (if page < 50 then (0x3c41900a804c81e409e04902080c0052026004001ffc1fa0f907503a01c80d806a82880f10007f83c81e20ec0740390144070d0050026411608403c81a4092004a4032011606802c013c00f7007801e40e206e03401400834e084013801e900c804c81e40e20490230023fc1f20e8070836016e09903c5a02100680120025b021006c004f806002000fe07d03c81d00b004101b80d7c41ae0c906082b01520990428104059b00d7050026412808801b805c00f0007f83d81dc0de05f82ec0fde20e8068030416a0a9051028012408c04502200d2028f907083241820a904902280c0040ac04f02700580060025602100f204101c80b2c915f40f205902bd0018008002080ec0700300106ee05600b2e81694afa0a20110078039ec0be05c02dc16408701b7c02a010007903401600aa03501800a4048008e106a82140fa071036801b701b00d506202500fa07903af0835419208503c81c40d3e00e003f81e40e206102c013c052020ce04e021409c0068083f41820850037e83a018209c04281e407202800c001ae00fd067826412a08504001c40d006102e80c000d6c09c04280d800dfa0f807003341820bc04e021405202500c001bf419a0c105e027010a035014809400dae0cf06082dc13e01ef405e02e016a0ad04a02140690a079030816400dfa0f406082f01760b705a8214069d00c105a82a410a028f804281e000df00e8070035019a0c904c025410a058024560214058006fd06682f015a0a904280b3f41f20e106682640c10006803041700b004f8230110040fd06082f410a02c0037f83f41c20d8068030416009204501800814807c83c41d205802a81340920088c02600b005502080d4032008ac04e0214058006b404280d000d64c1680a201a6400a40120049402d81680ae05602a00d00380148023e41e20e106f0280132060ad20b6051027813a09201b004b500f206102cfc02d80fe079034016008203801b809802d2e05701fc0dc03701780a401da80c803e81d00d005802a81340920140045c02c01520a604400a004a0058083c41820790300138030005,0x17e6174216c5165415e4158d152914fa1496143313f713c8133e12c1125111ed113c10cc1083103a0ffb0f970f720f190ec30e2c0dd60d730d1d0ca00c640c270baa0b050ac90a3209b5096c090908cd085d081407e5075b072c06d6068d061c05d3054904d804740438040903d703a8032a02d4026e023f01b5015100c700640000) else (0x7f03f01f00f0070030417c0b80580280100040b803c0100071037014009a02dc105a82c015208b0167002100c205e02b81540a004d0120080028008002f0032010006102c015c09e0490220080011f80f107002b411604cfc07603801a008b0265602100d804401e00c005a02400a002000b0006082f81780b80204001fa0fa07a033417807c026f002100c205e02c01540a004d012008002800c00400169c0ce03701840ae04f024803b401820b004c822c0514806401600ae04f02481100117007801fc0e2068030814005f4806401a00c2057028012408c008d006082c01160098c02600b005501b8080032008002dc01e00ed03e81e40e206802800c35010807402e015c0aa0440120050018008002eb83541700b70500264128018e004001fc0c2058028013c06002f0100030011ee0ef07503901660a2f9064830413209400c4a015006801c80dc0600290120023f41e20c104580b3c41920c104c822e3009803c81600ae03700c8053f41f007e03c816009203500a80163009803c816008201900a00238019008003401840ae0500278124040008fd07c83c41920ad03853019806c02e014009a0150060017a4117fa0f1070830416a0a90207883401820a904c822ec205002680bc05a0200070023981ae0be05c02dc1640ae054028810c03601780a6900c803401840ae050024801ef80fc04001f40e805502680f005b7c07e03801a80d004582000fa07901e00b79819c0c8063821809e049b0038011607d03c81340417807c01f40f207103401600aa0378b03c81840b32907802000e206c03401400832806082a011606801c00c2900d5064031410806802c0140092008b003800fa071030815c0aa0209602b00fa06c02080c005a0290060016c00e004001840bc04900cc6013005801b808003201400452019006803081540a00490040017041160290138013a41ca0dc06683280996007002000c205c02801240330007e83e81f20e106a82b40f9fe0f907883601920b805b81e2c00e004001840ae0550278082500b4054022c0d00300148098011fa0e106082f816e0b50500102800c003f8184082038017d2013208903c814008c0298003e41ec0f306c02e016a078,0x1923188c182817df173b16b11668161f1595154b14e7143613d21389132512c11250121411a31132109b10380fa10f580f0f0e9e0e620e260dc20d520cee0c640c1b0baa0b950b3f0af60a9209ee098a0919088e083807e10770074106dd0686060805a4052604cf046b03fa03be0375031102ad024a01e60175011200bb00640000)) else (if page < 52 then (0x11806082c011608801380800331602ece06082c015208b040017806faa0b8050026411008401b805c00f48067032011608002f013404c016f9045f8832015009903c813c09204101800bc052008003ff83bc18208b02e015c0a0020a4035019008b027812401116078ff07c83d01e20e805b82d40f1700b40500270132096045822010805500c4c02100b005502200e004802000c8030010005a6033019407b03901b00cc06402e014009c04d0210088019c208b9682a007003501680a404c008a4814008202d00c80380180089602d41520a503e8134078030016cb81de0c105f81b806002f013003b3813008003701840bc05c02c014009e03800c802000f4e08c033813006e02f01600a004f01c0080032008003c6013009702c00e0040019004001e000f907983a016e0b503c4001a008b03e81b409b820bf01fc581c63009803c815c07002000c802000f0007e83e41d00d805a82640f16007002000fe06102e016009f1804c022c0f206101bf8021810007103701b00a0046018009802c00e004001f2013006102c015c09e04902200e006e0190044001fe0f9074035c15209903c7c83541a20b504c8063e41aa0b505002641100189403401820b0050026411607903400dc0600049402a011606801c00c004c008b4e08b030817c09e03af1070034419008b04001f40d005801046013005801a80800320160046402180d0058027812404c016007001f541a20b805b02d414008b0440063041600a904580d00597007801fc0fa071036013c061fe0f907a83c81e20ef06a828b8010007d030815c0a004d02080b405200e0047f83e41c20d706482800c1e00a803881b80d806802800c005202601200233a022e2c0fe07d03d81980c9160790380016a80d403e81e40b0055026805000ba00c904581f40c205db0814009e0410178080018008ff07b835c15c0a7043009bfc1fa0c105f02e016a040a603300fa071030813408800cbf03f810007f03e81e40cc064030815c08402f01100780380120055f81fc08003f81e80f207503701a40bdb141b4072033019009e04d025d802020f1070034018208b03c8083f41e20e80668304160070f107083701ae0c10500183fc1e20b0054829c14a0a004582200f2039,0x198d1929191418b1184117d017bb171716b4165d164815e5155b14c4140513f0138c132812b71246119510e31072101b0fd10faf0f9a0f290ec50e610e170d660ccf0c6b0c220bcc0b340ad00a840a0709a3092608b6086d080907a6070f06b90622060a05c10592052104d80474041e03c80364028b020d01a7013600e0008a0000) else (0x2900f106e035419a0ca046022c0fa06102e81600a004f026001ff418008ba003001171604e,0x126005a003800150000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<3332 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7543+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7543 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7543 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7543 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7543 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7543 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7543 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7543 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7543 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7543 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7543 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7543 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7543 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7543 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7543 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7543 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7543 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7543 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7543 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7543 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7543 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7543 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7543 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7543 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7543 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7543 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7543 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7543 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7543 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7543 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7543 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7543 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7543 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7543 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7543 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7543 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7543 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7543 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 7543 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 7543 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 7543 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 7543 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 7543 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 7543 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 7543 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val) < 7543 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 64, refAt (2880+i.val) < 7543 ∧ rawSeed (2880+i.val) = rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg46 : ∀ i : Fin 64, refAt (2944+i.val) < 7543 ∧ rawSeed (2944+i.val) = rootMask (refAt (2944+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg47 : ∀ i : Fin 64, refAt (3008+i.val) < 7543 ∧ rawSeed (3008+i.val) = rootMask (refAt (3008+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg48 : ∀ i : Fin 64, refAt (3072+i.val) < 7543 ∧ rawSeed (3072+i.val) = rootMask (refAt (3072+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg49 : ∀ i : Fin 64, refAt (3136+i.val) < 7543 ∧ rawSeed (3136+i.val) = rootMask (refAt (3136+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg50 : ∀ i : Fin 64, refAt (3200+i.val) < 7543 ∧ rawSeed (3200+i.val) = rootMask (refAt (3200+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg51 : ∀ i : Fin 64, refAt (3264+i.val) < 7543 ∧ rawSeed (3264+i.val) = rootMask (refAt (3264+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg52 : ∀ i : Fin 4, refAt (3328+i.val) < 7543 ∧ rawSeed (3328+i.val) = rootMask (refAt (3328+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 3332) : refAt (i) < 7543 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_26 : i < 1664
  · by_cases hp0_13 : i < 832
    · by_cases hp0_6 : i < 384
      · by_cases hp0_3 : i < 192
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hp1_2 : i < 128
            · have h := seedPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := seedPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hp3_4 : i < 256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hp4_5 : i < 320
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := seedPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hp6_9 : i < 576
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hp9_11 : i < 704
          · by_cases hp9_10 : i < 640
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := seedPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases hp11_12 : i < 768
            · have h := seedPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases hp13_19 : i < 1216
      · by_cases hp13_16 : i < 1024
        · by_cases hp13_14 : i < 896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hp14_15 : i < 960
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
      · by_cases hp19_22 : i < 1408
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases hp20_21 : i < 1344
            · have h := seedPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := seedPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases hp22_24 : i < 1536
          · by_cases hp22_23 : i < 1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases hp24_25 : i < 1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases hp26_39 : i < 2496
    · by_cases hp26_32 : i < 2048
      · by_cases hp26_29 : i < 1856
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hp27_28 : i < 1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases hp30_31 : i < 1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_35 : i < 2240
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
        · by_cases hp35_37 : i < 2368
          · by_cases hp35_36 : i < 2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
    · by_cases hp39_46 : i < 2944
      · by_cases hp39_42 : i < 2688
        · by_cases hp39_40 : i < 2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hp42_44 : i < 2816
          · by_cases hp42_43 : i < 2752
            · have h := seedPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases hp44_45 : i < 2880
            · have h := seedPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := seedPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
      · by_cases hp46_49 : i < 3136
        · by_cases hp46_47 : i < 3008
          · have h := seedPg46 ⟨i-2944,by omega⟩
            rw [show 2944+(i-2944)=i by omega] at h
            exact h
          · by_cases hp47_48 : i < 3072
            · have h := seedPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := seedPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
        · by_cases hp49_51 : i < 3264
          · by_cases hp49_50 : i < 3200
            · have h := seedPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := seedPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases hp51_52 : i < 3328
            · have h := seedPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := seedPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7543, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<3332) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7543, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<3332
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb790d0082ca411520b8f059182e5433da199b0afe822ec33c608d1000b82abc114a194b04608061c15620a7f054582f6c15c219fd0532864f4115a050d0a3d8124431e6002700f18393422ca0e75046c8343c08b20c9104658131433d10027859182ca411520b8f05ca8673433da199b0afe8235411760bdb0456864f416f219e304688005c155e08a502868124431e6147b05fa8231417de1a010ca582304030e123105558381c15620a7f05458235c07f60ae10cfe8299433de0d0f073d839141c8619f708b2866d411b207990989866041172112d0cd6822d2002f19e30468867b411ae03fb0ce68235411760bdb0d0082b84165208a905c782c8c172a199b0afe867f414ca19f50c93864f4173a01270c9580944052e0393015480a94027e0b7d05bc82fe417ea0bef0cd9823040c8a168d00c3847dc02de017301668095433de121108b2822b4115e08d90cbd81e64116a033b000b82294338a19b10078800ac0036001d045c80dd4000e08cd02a48428c09ea180303898139422ba0463061a84ad2002f08b5045680a7c339a08d5045d82f6c165208a905c782c8c172a19ed0ccd857f433fa0a650c9e8143428f604910232863cc33020e47073a8343c004e0019000b802a41172143506d3404fe33da19e3046b8049c325602a5045d86804165208a905c782c8c172a19cd0ccd857f411a21927046a804fc32960bc50460863e431ed013f845d8678c11a208d700938094434020ae1009f864f4339a08d505ed81e640dbe19f10466867b43256195f012a822bc18b606a9045484a840d7a0d87014b867f4165219c5045c81524036208b50cbd813b4097219350456406c6114a0b8f09188049c33da19e3046b864ac117619cd046a82f6c32be0b29045482c8c172a199b0afe867f414ca08d10d0082b8403620e57052e8381c027e07990ce8864f41fb60f7f01e38094407f61927007880cec33b203bf01dc82b2c336901b1846b8049c339a08d5045d804fc0f3219d10cf68678c32560bdb0caf80954052e03c704688094407f619fd055d82ae4115a19670cbd86714116a08b9019d8471c2429013f8093867b433c608d70c95822ec339a08d505ed8657c04aa02a9015380e4c052e08d1012880fec34020ae10594822a4171e0b2305ca8666c2bfa19fd0532867d4324e199f06f5837bc327a0b9d046c809b4061a013f053d82ae4115a19670cbd82294116a10fb007880cec202211610cd88232c339619d901ba828f4119a035100ed8662416020b03015e844fc0381013f8cfe8680411b2030d0cf18234404da19ed046b8049c325602a50154822ec15c20b29045482e3c16460b950ce68666c2bfa0a650c9382354246208bd045382e7417360e57052e8381c027e124f06f38282c1c1e0e0b0913848dc147a08a500ed8652c036e01a10460404fe171e12310093867b433c608d70c9582ca411520b2305ca86734333615fd0cfe8299411a21a0105708395c14ba0e0701fd82364061a03e7013683d1c04aa0299015480f1c04a208d5045d82f6c117a08a705ce82e6c07b203df009f80d44069a0e0b07078282c1bce0e030942837b41be20df306fe8283c0362167900ed80efc147e033b01b180d94335619b6812ac678c11a21a01057082ca411520b8f059182e54339a19ed0ccd857f433fa01378532864da024f19e30468867b411ae03fb0ce68235411760bdb0d0082b84165208a905c782c8c172a199b0afe867f414ca19270c9e848c4117a08a705ce82e6c118a197505fa822bc32be0ab7009b80a34078e03e7014c8395c14b60e07012a8652c114a0127046c809b4061a123707058383c14160de7092784944248203df046680ce406c6036504658426c324619d9030082d3c271d01278093822ec33c608d10cf68235c07f601370ce68235432ea08af046282fd432e602ed0c938680415c2028d01e383c14116a0297012a8652c338a08b9027681a9c17b6193d045481e640a9206df0cb7867c4254211c50466864bc077607390b4f4049e339a08d5045d80954329608a505c7848c433c61975045782f6c118a0bf50caf867f4156e0b29045482c8c172a19ed0ccd857f414ca08d10d0082b8411ae03fb0c93804dc051a0e57052d8381c32e602ed01e383c14116a02a9014b80a8c327a08a105ab861b4022a194500168416c325e03bb067d810cc147a001700998049c2d8e08d90cda839941efe15ec812ac678c11a219ed046b80fec026e19cd046a865d4115e08c505fa865cc05da19270d0082b84051a03c70782822d4054a029701f381a9c11760bdb0caf82ca411520b8f059182e54333615fd0c9e8230431ee02cd015e80acc115a1967028182294338a08b902c481e640a920255036f861b433aa158e82c4c678c11a219ed046b80fec340219fd046c809b4061a199d0cc58490204ab19e3046880a5c33da19cd046a822ec17b608c10d008649c054a0b29045482e3c16460b950ccd857f431ee02cd0cb386714117208a504568140c030e195f0cfe82994327a079902a485f340dbe0b750ac7867fc003a0e46809bc2314339a08d50cf182fd432e606a70cba822bc11ae02ed0cfe82adc11760bdb0caf81eec30b607d50468867b407f607f703f98680415c20b29045482e3c16460b950ccd857f414ca19f503f88649c0fbe07e503f5864f40fce0b5303dc82d540fa61231045182d44049a0257012a8665c0fb608cb03f0817141c0e07d1046081624030e07cd08fb865dc0f9e03c50152806ac0fba08cd089c8661c051e07f5046c81b7c1b0e0fdb0137866d41efe06bd095081ef40fd207e3003a8042c242607d70c9681c340bbe0093004a81f1c0bfa07ef084681f64339e0137009382b44159a19150c79828ec0c0a05e902f38440c0f9207c303e583fac0f7e07b7045681ed40f6207b303d781fb409ea07c103e281eb2117719e304688680415c20b29045482e3c16460b950ce6867b4333615fd0c938235416a20b55045d82ac408121a0300d780a8c236e1a05046b864ac1f0e025704628681c1195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa650cfa8649c17ea0bef046280944004e19150166863dc071201e30152806ac187211650674822d411b219b508e081e64262617f3045c84404115d00278ce68235417de) (ReplayFast.packedGroup 0 0x13c2aac1c0e0ab1054282a2c11ae03fb05ed82b8433fa))))
def a0 : List (Nat × Nat) := [(11,0x3f0116020), (19,0xafa0fc07883801a20c8060827013208b03c818409e049023008400e004), (155,0xb0814009a02f0168080010007), (1117,0x18008b)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x950080c2b3c29b500ab820581104150e026d03b781db409ca0bdf0055833a402120101009c84d2c024f0a010126827a202030aab055382ac4155e0a870542831441cd214890b648658c06a615c101ca802de1dca01008055c0c3415560aa7054382a1414e60a8b015480a740666116500488311c2b860139054d85222013b0017055783bcc08820a8b07d0811441a1e1861055884524144a127d022c82cd408320b33020e8105c165e15bb0a3d82f5c092e0c21002185e0c0e460a3b054382a1414e6009d005580fc404da030d005b825dc137a09c701a080934024e0173067481e9c23f2057104df8673c1e420ed080b9c0934061a026d01f8828f414360a1d055582a9c155e0a87053980f9c05560393015483d1c03e60edf00ed85b2415ea0c50809fc2abc1f420bd7077982ac4150a0a73054581b640dae18a302b884f3c339e0899004880a7419d1012784e380fc4143e0a21055382abc150e0a85034d8270c18fe0af90a8780f2406a6034d01a883afc18f616c8805bc0c3407e20aaf07d0851ec2f0607230779856ec17ae0ab1054382a141516061f07da81eac0ae219cf09a585594024100ab87d083bcc21e60a0704f782724049a061f074f83ed413f21507050140276002e0aaf07d083bcc15161861055884524144a127d0220811641666147b0bc1856ec14760bd7054383aa4339e009d04e483ed41406040509a540276002e0a85055783e8414760a8b07798110408a21861055884524144a127d022c81064166615bb05eb83aa4339e009d020b833641536147b0bc182cbc083a0a3d050f8288414360a1d055582a9c150e0a7301f8809b4061a009101f080784016e03270b7380f6407ae01db0b6482c6406a20b150628831ec15aa0acb019f802ac00820b09018f8048428fe09c28090c3e841de60e9f07da827ca013b098704bb80c340c3e0e9f0ab2825fa008717830391828ec17ae0ab1055782a1414e60a8b02d48464c0356001d002183aa4339e009101868025e281209868021c005c2f0605a908c9806ac078a0723051d82874155e0a8b07d08618414360e1f050f8288417ae0ab108a482aac154e0a8505398010c0ae2056f066c8673c15360091004b80c341bea10f30503827bc130e1195019d84714049a0a0f0a8a80ef2008700170bc1816a4232601ab015280e2403fa0723051d8286c143a0aaf054583e8430c20bd7055582a9c150a0a73053f8102c0cf207ab031281b540da2009d07728082c2d920043066c8673c0ab60a9b00488025c18a2030d003c801d4094e09528021c2ac41516004302bb40276130e097d01368449430260ce88021c28ec14360a1d05588452415560aa7055783b942e3e020b027285b2417be036100218027418a2010981238090c13d9009d800b82f7c150a0a730084802740a721729057f8304421e204a5003a802541e1a030b01af4010e03d20a21050d8287419d20263013683144140e09ef004e80cec03e61729058d8178c2d95001d800b816a42326032b015282874155e0a8b07d08618414360e1f050f8288417ae0ab108a482aac150e120f064885f341f960549031281a6c0f2210ef03878302c263604e5083b8280413d2098305ef8283c049a172906748027427150017845482e3c16460b2905ca864f4339a08d50cf18234433da199b0c93857f433ea19fd0d0082b8411760bdb000b81e84003a0b7d05bc82fe417de08c10b468061c00860aaf055882294266208b50a0480fc404da116500f1863dc33de02cd04568143433f604910687815c409b208b88021c6804165208a905c782c8c172a19cd0cf68666c2bfa08d5000e82fe4118201870b4682de416fa08bb000b8653417b6193d03d0844ec118a0a5f0cfe82adc33c608d1057082994324e0e5306e4863dc33de02cd04568010c117200550ce2839740a1a19f88021c673411aa001d05fc8230433da1a010cf182344324e0b29045482e3c16460b950ccd857f4117600170ca682f6c327a07a1089d8231414be19fd053285a34156e0ae106e4863dc059a08ad05f78061c1b7a1165046c847dc1cb60e5705bc82df40a92121907e58428c09ea0579045a846dc26ea012100218009e037a0080800ec22ec339a08d5000b8653417b6193d03d0844ec118a0a5f0cfe82adc33c608d10d0082b84165208a905c782c8c172a19ed0ccd857f414ca1927062c8657c0dba030f061281a94004e08a505578394c1b7a19c5045c8049c11b20f7f035e8152425361295000e81e1401fa026f0ceb4049e117619cd046a8005c329a0bdb0c9e81e84227608c5052f8657c165208a905c782c8c172a19ed0ccd857f433fa0a65055b8678c11a21a0105708009c114a0aaf072b8649c2f79001d845d8678c11a200270cf68673411aa0bdb0caf8005c329a193d03d0844ec118a0a5f0cfe82adc165208a905c782c8c172a199b0afe8299434020ae1045282abc1ca619c5045c822b409ea001d036e81a940d5a0571090b82dd41a3210a2800ec678c11a200270cf6822ec339a08d505ed8657c002e194d0c9e81e84227608c5052f867f4156e0b29045482e3c16460b950ccd857f414ca1a01057082294155e0e530ce2822e41cb20e57036e81a9418b2030f0c93861b4081219cb001686554051e08cd051d8007411b2026f03878676c304e13568013c22ec339a08d505ed8657c33fa00170ca682adc34020b29045482e3c16460b950cf68666c2bfa19e304688649c329619390cb382304322a02cd0c7f863dc266201a70c844005e339a08d5045d82f6c33c608d10d0082b84165208a905c782c8c172a19ed0ccd857f433fa0a650c93848c4117a08a7045082d5c173a0b9b046b80fec002e0a8b054282abc21560ab1055382aac114a0e0f0ca58282c11820de700c38009c191a19670c7c864543206180f01f180a94034e0e750cdc822e41b4e08d9013680c34249e0ce907a384944048e10908013c6804165208a905c782c8c172a19cd0cf68666c2bfa08d5045d8678c11a20017055782294329608c100c38009c2461) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x147b024b81c8c18421783002180274241e0c910be683f2c0a9207910205802ac0272014104c18280413d209c3019d8048404ca0ce9015580e4c02e701f300a1c08141dc90141855382ac4155e0a870542829cc060a134b098d8541c064e16c9004a8050c159e0140809cc286c143a0aab055382ac4150e0a85053980424024e030509a584c6c064e) (ReplayFast.packedGroup 0 0x10e14760a3d0220811441a1e0459059a810641666041d020b82cbc2b76))))
def a1 : List (Nat × Nat) := [(11,0x8b), (14,0xff07c03a41cc0d906a03041700b705a02a412c068030816009e04901b00bc042007), (19,0x2580ac02e813408a03c01800b404800c), (33,0x3041700b705802a414009904402140f206102c013c08003601780a004201800b8048014007), (75,0xfe07e83e016807e03c8160092018), (91,0x2f013807c02e010007903b01a00b004001c80d8050018), (128,0x2f80fc05a02000fc06c02b00f007002400a), (132,0xfc06a01840ba05b), (144,0x1920c105b82a41480990380158050018), (147,0x1f80f006a01c00c205d), (156,0x7e03c01a80be05702000fc068030817409e0360178098042007), (159,0xf1074830416e0ae054826411808504001c40dc06102f01700b004f01780a004c021), (161,0x2f00f804001e40d005802b814c06a017), (185,0x5e02a80f806a02000f207403401700b005702a80d402e014)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0507c7808840055036380878043406c30a0101afc5474129d0351854682b142305034d800b823e411f609b7048d8247420f20a0f09458387411a60fa905fb80cfe17da0bf304ef859fc32c9031f8152806bc020718d700ad805642af6155e804dc026c020600ae8187c005c09f212af079e834a424f9030d818683bb206170aad006b800c205db04f10bd540b4e0c0602bd838581ca205670a2309ec40a260d2a02d3049b40a160c4604ff039440a0613520ab108718635c208e027b855185222048f0c4904e940816002e08f9047d826dc1236091d083c8283c25160e1d04698160c0af615d7070c407a60206012500af4064e0d2219be8090c464c1385009185e2818841032044e8021c2a1414f20ec8800ec005c00860aaf077982a2c1f421861055884524144a127d050e8286c1c3e0a1f051082f5c154e0a850539829fc14f20091090785f341f9607910205800740242178309108428c0922148f023581204032601e904e1841dc13e60a0104a78061c141e0e4b091685d3c013901e9851282a1c150a0a73053f80c14058209bf04e38250c031e02e30ce14064e155e0fa10bc18428c16620b37051282a1c14e60a7f054584d640326026500c7802741c8a0127068480b0417d60b8100edc17440b5d0193855783e84150e0a850a788279413ee09f304bf8046c05c60cfb018280f2406390121800b82a2c15620fcb020581e4417ae121d0be682abc1f42186108a48289424fa012109ac8064c144a0a870539829fc024e131b07278063c03a709e5009cc093413ed0121851282a1c14e60a7f00a0826fc03a609c2800ec005c15160ab1004883f2c0816079105eb848740a9217cd002182abc1de60fa10c3084524144a127d0543829cc24ca0e9f021f84d040e1e15ef000e82ccc1b3e01270a3d80b142636134b00a0804e4072a097701ea83b9201230017002182abc1de60a8b07d086184156211490512849f417ae0a870542829cc02421265074f810fc2682001d059a82ccc165e02850add851ec2f06014104e4826f4061a024d01278092c138e09b907548673c012203270c10831fa02430017002182abc1de60a8b07d086184156211490512849f417ae01db0102804840d1e14eb0754815dc225602468090c29cc0282012104df8272404f601e88123c005c1f420ef305eb8428c16660da10598811ac166e148f051282a1414e60a7f053c82a2c26b20bf909a184f840ba205d502d78061c2d26086504488392c0dc6088f00408254c29e20f1104a840816002e01db002182abc1de60a8b07d086184156211490512849f4143e0a21050d8287417ae0aab055382a1414e60a7f053c839c4244214eb08518523c1d52057102bb82ccc166e046b05988102c0f4e0da1010282fe4268613e102e8817541a9205af03718061c057a02b304328223c1c760e4b00408254c29e2198d04a840816144a0a1f05108286c143a0aab055382a1414e60a7f053c8081413f209c905038254c030a0265004e845b4057a02b308e28392c048e034f091684c5c1a49020585128287c14420a1b050e82abc1f420aab0553829cc14fe026d0186807a429e209bf04bf827dc02360187015e80acc06760fe3071d838e407be0f470920849cc069a024706924076e002e0aaf077982a2c1f421861055884524144a127d05eb8076c2f0614eb085183aa40ae20b330b408113c0cf2072103d54076e00860a7300ed80504139209bf0136807a203b70017002182abc1de60a8b07d086184156211490512849f417ae1359012a808140d2202890142809ec03b601e904f9827940156024d0bdf847840a7e09f6812ac3e8417ae0ef30a758428c1d520571059985a0432a215a503d540816002e001d021b810fc00860aaf077982a2c1f421861055884524144a127d05eb829cc2f06020500a084d640b52068f03488169c089e18010aff8064c16660ea902b8856ec2d0207ab044685caa040b00170bc182abc15160fa10c3082ac422920a25093e8048426b2068f03488064c040a024381f88101414050205800b82abc15161861055884524144a127d0543829cc14fe01db0136807a413e6131b01998393c19d201950ad28187c17ee0f2e80f4c289414e60a7f00c780d4c1fbd01db851282a1c14e60a7f04fc8280c03a7018f00d8c393c2635019385128287c14420bd7055882a1c14e60a7f05458483c19220fcb03c88102c013a09f304fb827942636033908e280f24072a0e4f01de833ec06ee0193058c80f3405b202dd009fc1c4c1b6d0121851282ac414e60a7f0545826fc04ca018f07288083406a609c9090783f2c0816009c800ec005c00860aaf077982a2c1f421861055884524144a127d05eb8114408b20419059982cbc2b76147b024b81c8c0906001d009f8048407e210f304c38280c2812068f04e440486002e0a8b055783bcc1f4204510c3082ac422920a25093e81164165e0b330add851ec17ae04970241804fc2f060723020c8343c150a0a7300d8802740242014104e4825dc137a09c3013680c3406820ce901e380e4c053a02a507728024423ae19cf0754815dc2f9201bd88e280ef203630017055782a2c1f421861055884524144a127d022c810641a1e0a730140847e423de014104e4825dc137a09bf01a980d04031e150480a0c2894335d013f8bc181c8c17ae0aaf077982ac4150e0a8b0202804fc269600ab0ce7819e40ae1013f800b80c14155e0ef3054583e8430c20ab108a48289424fa0bd7053981a3c027e06d9036b809b43146057109e78272403a6180e8055c2a1c1516134b0ce783aa432fd001d800b82abc1f420ef305eb82a2c30c20ab108a48289424fa045905998125c0906147b0bc18308408a207230add810641a1e0043050d8287415560aa7054382a1414e6120f0be683f2c0a92001d0205802740156030509a584c6c0666032706748025404c6026d0080402ae024209c2804ec289414e60a7f01328063c1c8e0ce88021c005c155e0ef3054583e8430c20ab108a48289424fa0a1b050e82f5c0085) (ReplayFast.packedGroup 4 0x17086841fce002e110683f8c005c216d07ef800b842ba0fdb0017085441fae002e12ac83f4c005c255507e7800b84aa20fcb0017084941f8e002e108e83f0c005c254d07df800b83eea0fbb0017083341f6e002e0fd883ecc005c207d07d7800b84a8a0fab0017082241f4e002e0ff083e8c005c1fb907cf800b840220f9b0017080d41f2e002e0fd283e4c005c1e3507c7800b8410a0f8b001707f941f0e002e0fd083e0c005c1f9107bf800b8412a0f7b001707e741eee002e0fec83dcc005c1fe907b7800b83efa0f6b0017082041ece002e129c83d8c005c205507af800b841420f5b001707b341eae002e0fa283d3c005c1ea90799800b83e0a0edf0017094b41db6002e0f58839cc005c25250713800b84a420e1b001707a941b8e002e0f94836cc005c251d06d7800b84a320dab001707d241b46002e0f9e835ec005c1ebd06a7800b83ea20d2b001707c9419e6002e0f8e8322c005c1db50601800b83c720bfb00170766417a6002e128882f3c005c1a0105e3800b83a220bab00170767416a6002e0ee882c4c005c1d890577800b835720ae30017066c4156e002e1286829fc005c1d6d0539800b83aea09f30017070d413d6002e0e188278c005c1c2d04ed800b8387a098b00170b7d41196002e0d548231c005c250103e7800b8346a07c70017093f40f86002e0d1681efc005c193103d7800b8360a07ab0017064a40f36002e16fe81e2c005c2d7d03b9800b849f206ef001705d040d96002e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13e085a8c005c313d0b4f800b84f921653001709d042c8e002e142a858cc005c282d0b15800b851721613001709f942c06002e1442857ac005c27ed0ad1800b84f42159f00170ad142b2e002e13a2855bc005c27790a5b800b84ec2140f00170976427de002e12e884a8c005c24d508d9800b8496211af0017091c42356002e12288468c005c249908cd800b8499a11970017092a42316002e124a8460c005c244108bd800b84922117700170a8c422e6002e11a2845ac005c232108af800b83b2a115b001708b8422a6002e11b48453c005c22e508a5800b845fa11470017095c42286002e12b2844cc005c25610891800b843c2111f0017087e42236002e10d68432c005c221107f7800b84aba0feb) (ReplayFast.packedGroup 0 0x2d4e002e))))
def a2 : List (Nat × Nat) := [(14,0x1820b705482640f206102c013c06c02f0140098042007), (33,0x9602b00fa07101e00b4048021), (72,0xf9070830417009904a02200c2041), (77,0x13405a01d008203b01c00dc06a014), (78,0x38010006102e01600ae04f013008402c007), (85,0x7f03e01e00e006082e01600ae04001c40d004f02000bc04c021), (129,0xddc57d0b005001c00c005102000c205802b814008404101c00c0044020), (144,0xa403c0190070034016009e007), (156,0x1f80d603081740ac055), (159,0x7f82dc0fc07703901a80cc06402b010806c022), (160,0xc8034016009e049013005801c007), (201,0x8003fc1f20d706482a4132078), (216,0x1e008604001c40d0050027811805e02600b0038010007), (222,0x17c07e030417a08003e81e80e805c), (233,0x1f80d606a01840ba056), (237,0xe8068033c1920c4047822009e048), (244,0x140060010407603801b80d4060020), (258,0x1e00d506483140e000d), (289,0xfe07802040f2061), (291,0x7803b01b80c906202300e004c), (298,0x1fc0f007403241820b7054828013208503c8100050018), (317,0x7802140e005f02d00fc07401c), (320,0xa003c018008504001e40e006102f816807001c), (322,0x8003e41ec0f406482dc132078), (324,0x1f20f007481c00d2049), (345,0x5240880350168050010005), (350,0x8003e41e80d806b82e016e078), (361,0x8003e41e80d706a82e016e078), (374,0x3841aa0b705a826412c088), (389,0x8c016008203700c8058028008), (390,0xa703380fe057028013c08c02f), (391,0xd806a82dc1520a20500264124018), (399,0x6ee2be85241c00c005102000c205802b814008404101c00c0044020), (415,0x5201e00e1068832010807002c015c092008), (422,0x14807803841a208403801600ae049), (424,0x7803a01700a604401c0082031), (431,0x7e83c01c20700248114058005), (432,0x7803840f80700248114058005), (433,0xf007081c009204502080f406a005), (434,0x1648afa56808c02600c205701c008002800a), (443,0xda05d0278138092), (476,0x51024810c084), (482,0xea05d02b815602a), (486,0x1fe0fd06d03041700b50580280138092), (490,0xfb06f82fc138092), (491,0x1fe0fd06d03041700b00500270124040), (495,0x1fe0da06082fc138092), (496,0xda06082e8142092), (497,0x548288124089), (499,0x1b40c105e82d413c092), (561,0x7402e01600a90530290144092), (562,0x8003fc1ec0ee06082f81740b805802480fc040), (610,0xff077033c18c0c105d028412404e), (630,0x2be024802400a), (632,0x2b40218014006), (634,0x2b40210014004), (636,0xb24086042002800c004), (668,0x3841ba0d506082fc15e092), (671,0x19e0cb06082fc15e0ac04e024811a084), (685,0x648288124089), (696,0x1b40c105f82dc138092), (699,0x1b40c105f82bc138092), (708,0x3841be0d706082f416a092), (724,0x3681820b805b82d41600a004f0270124040), (746,0x4001fa0df06d03041700b00500270124040), (753,0x1fa0e106e82e813c092), (755,0x1fa0da06082f413c092), (756,0xda06082c0138092047021810802e), (766,0x6d03381820bf04e024811e086), (768,0x1c20d8068030417a0b9056824811e060), (802,0xce05f829c11e086), (828,0x2b40064014009), (842,0x2b400a4014009), (851,0x2b40124014009), (862,0x2b4002800c004), (872,0x3fc1fa0e106f8374174092), (874,0xff07e83841be0d006082f4124060), (875,0x7e83b81d40e106f037419e0cc05d024809c04a), (876,0x1d40da066032c0b604d), (881,0x10006d03041780af0500270124040), (902,0x10006e83681820b80578280124040), (905,0x1b40ce066032c09e04d), (924,0x377028813c09c049021809e042011004801e00a), (950,0x2000e106c035c1a00bd05d0280124060), (951,0x1d40da067032c0b604f), (972,0x3a81740af05602ac14402f), (979,0x2e815c0ac055828805e02d), (981,0x2000fd070837c19e0c105c02c0124040), (982,0x10007e83841ba0c105b82d4124040), (983,0x5680a082b015006c01e00e006002f01680a404800a), (984,0xad0119063821809e037018809803200a), (985,0x1740b6051027812408602b80d8032017), (986,0xad012805402940d003801b80c005200a), (987,0x2000da06082e01600a004f0254124040), (988,0x5680a782a008803801b80c005202400a0030014008), (989,0x10006d030416e0b50580280124040), (990,0x2000da06082f416a0b0050025c124040), (991,0x1980bd056023410800c), (992,0x7f83f41ec0e106f03741820b005002480fc040), (993,0x4001c20d806803041700b005002480c0040), (994,0x4001fa0e106c035c1aa0c105c02480c0040), (995,0x2000e106f03601aa0d005d0278124060), (996,0x1c20df06782e8138092), (997,0x1f20e106c03401820a905002480c0040), (998,0xad017905782a414e05702300dc06200a), (999,0xad011804c016007003701a80c403200a), (1000,0xad014806401a00b0055027812404200a), (1001,0x15a02900c803401600ae0550280124014008), (1002,0x2000ff07083601a00ba04f024811a060), (1003,0xad00e606c03581aa0d006703241100570278120014004), (1004,0x1fe0fd07d8278138092), (1005,0xad012805401a007002f01680a404200a), (1006,0xcc05e829411a00c), (1007,0x10006f83741820b80580280124040), (1008,0xe806c035c1aa0c90510284124048), (1009,0x56806b833c18c0b70548220014006), (1010,0x2b4035c19e0b70548220014006), (1011,0xd706a832415e0ad0548288132092), (1012,0xe805c02c015e0ad0548288124028), (1013,0x1f20b005782b41520a204c82480d2028), (1014,0xec06803341880c105d028412404c), (1015,0x2000ff07b03b817c0ab04f027012407e), (1016,0xda05d0284132092), (1017,0x6802a412408604201fc0e206f), (1018,0x3d81bc0d806b835418c0ba04e0264124056), (1019,0x510264124089), (1074,0x7c036017009204302100e2069), (1094,0x3841b00d706a83401740af04e024811e060), (1095,0x1de0ba05702b01560a2), (1096,0x1d40ae055828807602f), (1100,0x74035c1aa0cd0648288124087), (1104,0x1648afa0d706a82881400990490104072029), (1105,0x1b00d7064831015a0a20490234110048), (1106,0x2b4031816e0af04c8220014006), (1107,0x2000fd07a03b01b80da05a827812407c), (1108,0x6ee2be836814409e04e02480b402200f007002400a), (1110,0xad00c9063813c08e00a), (1111,0x19c0bf057023c10c00e), (1114,0x1de0ba05702ac14402a), (1116,0xef05f82ac14402a), (1117,0x7402e015e0a9051024810e028), (1118,0x7402e016a0b0054828810a028), (1120,0x1d00b805b82d41600a90510248110028), (1122,0x1aa0cd05a82a4144085), (1125,0xd706a83041700b705a8288132092), (1126,0xcc0490218098006), (1128,0x6803041600a204c824811c08c), (1130,0x14409302d00e803c01c), (1131,0x4041ec0da06082e016e0b50508258124036), (1132,0xd706a83041700b50510264124087), (1192,0xe806b83541a00cf0648288124085), (1275,0xcc05e82b011a084), (1283,0x1d40ce066032c09e04d), (1325,0x34019c0cc05802b81580a2050022010c084), (1371,0x1fe0fd07883841b00c105002480c0040), (1381,0x1440980490218030006), (1383,0xfe05102180fc006), (1384,0x1fe0fd07083741820b004c824810e040), (1402,0xad014806401a00b0050027813409200a), (1408,0x7e83c41d00e105802b01400950470220108070), (1412,0xff07e838419a0c105e8280124060), (1418,0x10007083401320860420180090018), (1420,0x2000fd07d03d01aa0cc056023410807c), (1425,0x1fe0fd07a03b01aa0c105e827812407c), (1428,0x28810c08402d00e803c01c), (1447,0xff07e83841ae0c104c82480c0040), (1448,0x1fe0fd07083601a00c105802480c0040), (1449,0x1d00d006702e016e0b0054828013c08c044021805000e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a30ad080734331e09ac80dbc269c043e026504d4845dc22d613db0533806dc158e01bb022783bbc0832041d04d1825cc049603410bcd406ee155e0c37015284de4034501b788b58299c144a13db04d480bfc135e08e908a4824a4091e049109f581fa41666098904a08113c1db215408076c2fdc134e021f05f58268404ca05a502d18169c1fa60bf104cf82fe413520b7f054782df422ee114904748156c1fb600ed04948123c092201b708b584f6c144a0a67023082ccc1282044f052f82b0c155e001b040583972036f092904d0823a422920a23052c80ee411760b3f04ac827b408a20aaf08cd403b6151e0bf904d482fc4133e05a502d18169c1fa60beb04d082fdc134e021f07ed8099422ee02c70076805c414b201a300e680a94331e09ad00db8268c049611ad0674825cc080a04110ce4406de17e2099f00b88296417f209a905fb8269c039a198f04d680a940b4a05a708bb8452411d2055b0377806dc103a191b020881c92036f0a2305be8113c337a042308d5825ca01db0bf904d480b1c158e0a8f05f88267c0b4a05a302d383f4c17d609a105fb8269c043e0fdb013282dcc16fa117708a4823a40ab6116b09ed83f7c036e15a900768268c101e0d2880dbc268422d60a6709ed8267c134e021f07ed8099422ee01cd00f180a9429ba01d900db820241b9201bb014942026134e099f053c82abc2dc209a30125833a4062601c080dbc45dc02de01b704d183f741b9100ed8533826a4058e0ac704d3845dc229208e902ad8068c2b5209a306948594c155e081d04048365c01da097306608104426f2191a87efc268422d60a6709ed845dc03be01a700ec8068c2b5201b704d18336c1fbb0aaf069443f6e22ee04ff028a8146413120929056380b1c2f4a01a700d1805c422d60fd9801085dda1fa7114904748156c2f2a0d6302d980614295d0fd1880880df41e850fcf8760858521f97072902f7c112c0bdd045b88a481fdc0f6e045a84cec45ac030e099c82fcc17e42cd6174a87e4c1a4c29450fbf85f881adc28e50f738a5e826720aa704fb02a98154412520f7304ac40d2600560031027f8525a0687034301a4826ac0de609ac8741c5c741d0506a985fa82fe416f218250354849d21f7706f10cf541b1e0aa206c703c343bbe1a5209028331c175c1dde0663067443ea612520ab9062b85f821f4b011b0b188450a1f470703039684034334d0fa180398445c24e10f9f83c483e6e140a0bff85ff80dda14830a470520845aa138f09bd047680ce4178609c68105c06940712020a87cac0c84072a020b80168082c06e101e780f385a821d0301850112829ac1d02177b00d28394c0d7a0a2d0cb24225e112e05ac87c9c3e6c138e105504c543e3e148e0a4105268293c2ffa11af0c0f4281631c6078084ccc035c21320998847ec1004080e0a05047e8178a11ff08ff07c1c129408ef0477025140c5e2e860401056485bf40676031701b7427b615920abd04ac4275613da09e10b0982754138e0175010e865941ed30a5906e443d9e16420f5500d783d7c137209bb04ae83d9614b2163487afc2c841eaa022507acc06840c130171096c4181e0c12060708e143d56148e0a4f0a0543d4e167e0b4302fc43d1e178e138c85e1c2ef4178607d8877dc437413950eb582a8850ea1a9f09d3081e8311c060609cb0478c2fb41df508ef82ad83ad2086709cd0478810cc000215dd04bc8147e0a3e03768219c10cc206d08c38616850920af7057b01fc8101c080a09d504cf84fd42b9d04478803823bc11e208c30276838141fee044706a78273c31b2002c8685c24b4232e0979046185c540d2a052f029282514223e099e8664c2b9c15de09d2844ac0ed41992101e8449c2cac06ee07f1021a8342a0be70895080b817cc11260c05860285a8a1e8b06ef084f43646155a0d90879ec2a2c155a13408797c003c1446010f0b10829e421b50f1d82858145413060039049b43c6e000211308788c58a4158a0a548786c432413850f0586c9824da1d3b0aeb05578062c29bd0e75882684c421c5f0e7509ce40bae05d60e9c852ac3da41351000b852a8002c1c5d0ef38072836a21a570b7705bd813fc1a550eed835380634305a01a1051283ba602ea06bc8101c0824040603750772c0e3c03e50edf85308295c17020bcb0c6a41036081a0e7304d443b6e138602cd0090424162d2a0241048242ea6175216ae8767c15441ae5054f82a7857c209cf04e70c688014c09e10ecd8ca7801921d970ab10764c100c30e50a0182718265a0f2b050703ca813a60e021900812bc095c19e20a00825bc138409d204b1025b830ac32a50ec5888e8270a136f0451022982efc197502cf816684c44059e151a848ec2f5c1a46091b8ba383d1211f30bc509a84234e0532093704ff85a5411f208fb04db8246c123a1079050784a2c1c3a08d3054682f3c17a6096904a7841bc1b6e0a650988813c42b4209c2875fc0a6420de006d053283aee006a06bc875bc1e2c0e0616dc813bc0a3404ee02928744c5a54047e090486b7c35bc13850e6985e480f7c1ccb063303404396e2b9a09a8826ec037c00ae04dd08ea4137e09be0e5985d785aaa0df7026707b240d16068a06fb04c14005e002e18de8728c005c31c10e4f800b85fc21c9b00170bee4392e002e17568722c005c2f090cd7800b8335a1c8700170bed438ee002e176a871cc005c2ecd0e1f800b85f521c3700170c3f43866002e183c870bc005c30190df3800b85f7a1bdf00170be1437ae002e176c86dec005c2f010db7800b85d7a1b3f00170bac4360e002e187486aec005c2edd0d55800b860fa1a3700170beb43466002e1800868bc005c30090d01800b85f9219f700170b4c43366002e164c864cc005c2cb50c95800b85cda191b00170b47431fe002e1664863dc005c2cb10c51800b85a0a189300170b3b430d6002e17348605c005c2c5d0ba1800b847a2173b00170adc42e6e002e15da85cac005c2bc10b8f800b8576216eb00170ae342d5e002e141a85aac005c22ad) (ReplayFast.packedGroup 4 0x5a707e98087c01c600ed04818268404ca1135068a834f409f605170383826241a7e00e1810985e1a00371177054782db416fe0bf902d08169417d60bf702d18169c1fa609a7010f8038c01da108104818268404ca0bf104cf826a4003603f3020280ffc082209af04d6806ec0526024b04d1844d41a2a0d3d0383813ac1312001f007085e1c0426002c80ddc45dc054a02ad00d1805bc02e209a308b5834541a7a070707944006e17ee00e308408240c134e021f05f58268404ca05a502d18169c1fa60bf104cf82fe413520a8f08bb8452411d2055b0c8d80a5c054a033300d18550402de017104a08268c22d613db07818006c036f19b104b9403b62102090304d38268404ca09a904d5843d42986170708bc830dc2ae60989017f80a6412b209af09f5815441252142f0563803f41ff100e385fb8269c043e0beb04d0809940b4a05a302d383f4c17e2099f05fc826a40b420a8f08bb8452411d2055b0076826ac21ea14c30404845ac27b60a6700dc8068c2b5209a3007182b1c15860929080a8250201c70a8f05f882fe4135205a502d18169c1fa60bf704d38087c01da05a104d58530c101213db05f58268422d6099f08bb8099421ea0a6700dc856a41346041b00d18452411d2055b05be82db416fe11790ab982564036e01bb09ac8115c1312179f01ab8038c2b6a0cf90b1280e54202a160880dcc078c054a032b00ec833a4051e01b906c0420261356099f08bb823a422920a2300b8829640772))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9a88275c19fc0cde067a81ffc4374134101bb8cc78267a01db0bd5063e4038e14ae0a5f09ed815fc133d001b88bb8452411d2055b054782db416fe0bf902d3816840b4a0beb05fb8168c13520fd304d08269c04ca021f00718240c01da001b0163824a40376191b01548342412b201d904c483e3401a6051704b9822ec117a0ca480ecc24a409f6148c80ddc2fe41352001b0163824a405821177054782db416fe05a102d282fac17ee05a302d383f4c134e021f0071803b4120609a1013282fc4133e03f301ff81044135e09ad0829825cc037609a30b808034c0a2e0d9504c4406ee17f209a905fb8269c07fe09ad01f9826bc0822001b0163824a405821177054782db416fe05a102d282fac0b46) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e5019b8085c03e5067f851282a1414e60e4907d54169e14460a85053c838c41d9905a5851182a1414f200d18068857aa0b4715a104d541686133e02590bd14154628b2) (ReplayFast.packedGroup 0 0x7961a96))))))
def a3 : List (Nat × Nat) := [(5,0xb082100aa0440120074010005), (11,0x7c83841920c105482480c0040), (13,0x1a20c9060015c092040), (104,0x5402100d004401b80d406002900a0030010005), (112,0x11906b01d80bc057024811806e019), (113,0x1920c5060010005a00d), (118,0x4001fa0f1074034015a070), (219,0x2300c005a02600b0040010006402c008), (220,0x5241e00e006702000e206803081780b0050027813408c00e), (221,0x14c06603000fa071030811008000c), (236,0x7c83a01800b7044010005c028), (242,0x6b03500fe07302f01700b005702a811806a014), (243,0x1e40da06b83501a6057), (257,0xf806a02000f207402f81700b005702a80e002e014), (261,0x14907c035c13008003c81a00b005701c0080032008), (299,0xf006e81c00c205d), (315,0xb003800fe06102e01600a0020), (359,0xf006302dc13208804381e40d2049), (373,0x17c07e03b410007d03a015409a03c), (395,0x17807e03e01e20c003e81e40e205c02080e006a020), (417,0xf506001d40aa040), (418,0x1ea0f006a81e40ea070), (420,0x8c03e41800b902c010007002000c8050010007), (511,0x3fc1c20c606002bc09c040), (518,0x10107802040f2070), (537,0x7e83cc1b00cc05e8278138054026006402a005), (547,0x2300cc05b826012e08703c8130070008), (557,0x8003681b00c105c02c014009e04c8258124040), (571,0x7602d41600ad055029411802c), (603,0x7202f81700b705802bc14c0a204b023806c02e), (622,0x13605f829c0f205701f00dc05e019), (623,0x1ac0bf04c025c06e016), (627,0xad00f605f02e016e0b201b00a404e00a), (628,0x8003fc1f20f306c02e016a078), (629,0x3fc1c20dc06c0340140060), (655,0x3f41b40bd05a8278138092), (679,0x7b03cc1760b7057829812c036), (680,0x3fc1d00e106002bc0e0040), (681,0x4b81fe0f906002fc1720b70370100060007), (701,0x6a832418a08103c81c40a804c), (720,0x2980cc06001f40e2055028011008000c), (721,0x7e83e01920c004c821c0b0040), (722,0x15006802200dc06a0290108050010005), (723,0x15006802200dc0520240108050010005), (759,0xf406e03601aa0c405c82640a8019), (761,0x3e41b80d806b03541960c906202500f2049), (764,0x3e41d40e406f03601ae0c6053828812c056), (771,0x3a41cc0e407083641ae0a8), (772,0x1a80cc043812408a005), (817,0xb003b81ae0d0067831811c08003081700b004e), (831,0x15006802300d40520260108058010007), (852,0xf107683501a20b5056825010a044), (867,0x8003fc1f40f605b82bc0fc06f), (893,0x15606b01fc0c205802b811806e016), (970,0x3fc1f20f306c030416a078), (1097,0xf906d03241740b804e0264128087), (1098,0x10007e83e81e00d506602f00da03d), (1099,0x1e20e806c035c1a00c906302200e2057), (1121,0x4001fa0f4075837019607c), (1129,0x2c20fd07c03c01820b105402640e005002680e0040008), (1143,0x6b832416e0a6051024811c087), (1144,0x3b81c20d7067823810e04e), (1148,0x1820bc05b82bc132040), (1150,0x7c03841ba0ba04f02040e2041), (1151,0x7602d41600aa04c0230058018), (1154,0xf006c81e40e0059), (1165,0x1c80d506482d01620ac054026410a029), (1166,0x1c80d506483041680b1056026410a070), (1228,0x1f00c005b0104072019), (1230,0x1900c0027811c080004), (1243,0x1b00d405c02d01320960440210030014), (1251,0xff07d83841a80c805081e40ea048), (1258,0x1f80d406703301900ae03e015c0a00300100064010005), (1270,0x6002b80e2031), (1280,0x7b03c01700b205302580e0036), (1282,0x4001fe0f6077037817607e), (1312,0x600100032009), (1322,0x3e41e00e105b82bc0e0040), (1450,0x1fa0da05e82b413c092), (1451,0x1de0bf05682ac14402d), (1466,0x1fe0fd07b03841ae0af04e026412407e), (1479,0x1fe0fd07a03701820bc04f027012407c), (1482,0x5b028813c09c049021006c004), (1485,0x1fe0fd07a03b01b80c105e0278138092), (1486,0x15a029c12806702a010c06e03401780a004f01c00c005200a), (1488,0x1fe0df06782e8138092), (1492,0x1ac0a104c025c10c016), (1505,0x1fe0fd07d8384142092), (1535,0x1f60dd05d0278138092), (1538,0xf206b034c196052), (1541,0x3741b00d706a83341880ba04f0250124054), (1562,0x4001c20d806b83541a00ba04f0270124060), (1572,0xff07e83841ae0ba0578264124060), (1576,0x16482500a804302100d003801b80d4060029), (1597,0x1fa0ec06d02c015e0ad050826412402c), (1599,0x10007e83d01d80d506082f015e0a004e02480f8040), (1606,0x3fc1fa0e106f83041700b00500278138092), (1610,0x3fc1fa0f1070837c1aa0ad04f027012407c), (1612,0x1fe0fd07883b01aa0bc04f027012407c), (1636,0x7803300c2051), (1643,0x1b40c105e82b413c092), (1644,0x4001fe0e106f83681820ad0500270124040), (1661,0x3b01aa0d0066832417409e049023010a04c), (1664,0x9402a010c08403400e006002f01680a4014008), (1669,0x2500fd06602f41500790340130060005), (1675,0x1e20e505c02dc1520a204c8248110028), (1676,0x6c02fc1700b705802a41440a004c8248050018), (1677,0x2000ff07e83681820b80580278124040), (1685,0x3e41ae0b70588264030017), (1703,0xb803c01c20d7066023810e08003f81bc0d004c), (1706,0x4001b40c105c02dc16a0b00500278138092), (1710,0x86042002800c004), (1719,0x7803841b00c606202200e0048), (1729,0x1648afa0d505c028814009204281840b2049), (1736,0x2800c904c820009204101e00e0060019), (1743,0x2000fd07a03b01be0dc04f027012407c), (1755,0xad012805401a007003001780b405200a), (1758,0x7403601a00c90630310144092), (1781,0xe806b83541a00c90510248110048), (1783,0x4001f20e106f83401820b004c82480c0040), (1785,0x1740ae056028813c09201700a404a006), (1803,0x7e83c41c20de06d8280124060), (1804,0x3b01c20cf06682e816009c049023011004c), (1805,0x56806b833c16e0a90510248014006), (1807,0x4001fe0fa07b03ac19a0cb060827012407e), (1815,0x2e01680a004e026411008402a80d4030017), (1820,0x3b41740af05602ac14402f), (1821,0x1d00e7064831c16a0b00548288124028), (1825,0x7f83c41b40d006082e01600a00490238110040), (1826,0x1d80dd06d02c015a0a404f024811802c), (1829,0x3841b40b505802bc15a0a4050827012402c), (1830,0x15a02920b704c825c08c02f0148038014008), (1831,0xf1068033c18c0bf05d02d813c09c049023809c03e), (1832,0xf107403401820b5054828814009204602200d2028), (1836,0x1ac0bf05b026012e016), (1837,0xa003c0180079038018406e02f), (1842,0x8003841bc0d806a834014009d), (1844,0x4001fe0e106f03681b00d5068030417e092), (1850,0x7802e01600a404401e40d2049), (1856,0x15a019009802b814009e04902080dc06002f0100064014008), (1857,0xa603b419805c028013408802d), (1860,0xf003c81c00b2049), (1870,0x3801ac08003b01840bc05802b8124032007), (1882,0x7f83f41dc0de06b82dc15e07e), (1883,0x7f83f41f20d706a82d4132078), (1885,0xad002d0148094014006), (1887,0xad0161054014009a03801800bc05a0290130080014008), (1890,0x3c01d00d706782640e0048), (1892,0xb003800fa06102a8124082020), (1893,0x5801c007d0308154092041), (1894,0x9402a00d003701800a4048008), (1895,0x3fc19e0b705802bc14c02e), (1901,0x14807803200f207002c013c052007), (1903,0x377034015e0a0047022001a005), (1906,0xbc83500e805c02c01540a4014), (1908,0xad00550248114014006), (1910,0x2b405201cc0d6064031c0b005702a814009200a), (1911,0xd806a83001700a00440214080018), (1913,0xa0030010004101a80b4052020), (1917,0x3fc1c20cc06302bc09c04c), (1922,0x7803a01700b705782200e0028), (1926,0xf007403601a0088038012008a005), (1928,0x3e41e00e105b81c0062029), (1933,0xd806a828013209604400d402a005), (1934,0x3e41e00b904c81c004a005), (1943,0xc005a01f40f205502201040700350180090010005), (1950,0x35c17009904a0220082021), (1954,0x2f00fd07a83541000790340160082035), (1955,0x4001c20de06e035c1a0099), (1961,0x3d81bc0d806b829c10e056), (1962,0x640210032009), (1964,0x5201a80cc064021c0b00500248118010005), (1967,0x5201a80cc064021c0ae0500248118032005), (1970,0xa0813c09a0300178080010005), (1971,0x2820d406703301900ae043815c0a00460180080032005), (1972,0xa4814009a0300100038010005), (1977,0x7403841aa0c00440214090040), (1985,0x3b016a0b005682a811802c), (1991,0x1e20d80630220032009), (1993,0x5001f80ee064030017c0b605802a811c04802080c0040019), (1994,0x17107c035c13008003c81a00b005701c0080032008), (1997,0x4001fe0fb07b03b81bc0dd04f027012407e), (1999,0x2000ff07b03b81bc0dd04f027012407e), (2000,0x8c82a00d005002780e006002f0148080010005), (2001,0x4001fe0f907883bc1d00d806b8354144078), (2002,0xfc05402000fa074030813407003501680a404c008), (2004,0x94030015006802000e006a02f), (2013,0x7f83f41f20f107402dc16a078), (2015,0x7e83341920ad04281840ba04c), (2020,0x7c835c1a00c904402140d2045), (2021,0x8003e41ec0f406e03601aa0c404c81e00a8019), (2023,0x12807b03b81760b705782a012c06801c00c0052007), (2024,0x3e015007d03c81a00c205801a80b4052019), (2028,0x15006802b813c09203801b80c0052007)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x101a81e7c102412b2040504b482f6c07f6096d01f8825bc08160235090a8255c0a060901055780f3a0a070bc506bd40f3e12b201a504708237c14120e1d045881a5400fa10050c8c8140c0d7a01ed80008255200fb023f007e8069411c208df05048387411620695048482f5c152609670557800ac20860b7d05e082eec00fa0e73020280fc407f6196f04b4825bc07be121503ec859c412ae0c0f0802834fc0d7a04f104b28000c1a3e0963097f84bba00fb0bd7082182eec17820b7d007e8238411be0a09070e822c40d2a023f00d282a4c12ce0aaf0015800b415d602a5027682424120e095b0c8d80a3415e20aa1067882a7c24860e0f05058384c141a0de90942837b41be20dfd05cf807b40f3e08470cb78673c00fa0b8f037781bc420b9007d84b382bac054a08e1046f828241c3a090901f1822c412de17ed02ab8374c12ca10a1070d8334c14760a35051e801f4157e162909ca843a200fb02cd01958069c11c208df05048387411620695003783724079e09690696801f4107e044989c9824ea079f08e1046f828241c3a08b1034a8210c229a00ed08fe8581203db0967057580a94155e023f0146833c4323600fd04708237c14120e1d045881a54034a002b001680b3406560389048480f8c2216036f010480ebc03da096504b18196c0df20b8f04b785fb42e3e0e9b01e78255c214204490669842340862059708ae816342ed20cc503d0825a42c52031a8821c2a4c12ce0aeb007e80b34065602a501c4815bc19220c6f03cf839cc12de09690b148442c208314bf0c8d440fe101a194485e4c1e8c17920bf3031a84774206f13af033e440ae01e20679055682a543396101b800081af2202f0bf708a5440560c16050d021e815bc209207c50a96431c612b205250638440461446037d049183fcc25be168700bb84f0c12750c718638840360a06056e8804c03f406fa037b000f86524005a0a2f0803c2a1400c90fff806f80df406f61005054283b021ec70abf07b143fe6124608e1046f828241c3a08b1049d843b41ec7085907b181af21fef193b04ac43fd60d7a04f502338500a04e7027303268646a1fe70d8f049143fc61b52095887f6c5dcc033a0067051e846921fd70dc9072983f8e219601a087efc288c14ae00350cf342066103211ce87eec1a54034a01a707ebc00ac1e2b002d0708c019c1ab700650517828ec0d790a95807382ab400550a93863682562044b022507d742a461ab609688277c117c09de173a8504c2424120e095b050482a4c2f5a0e0d07088378c152a0a91070a834241c16134f070782e7c14160dfd0709838261be2172e8549c28242f5a090904838256c15320a9309a783824173212fc8785c2d0c167a0c928708c28242f5a090704848559c1c22095b07048383c14160e130506837a42ad2116909424312e2cea0c4a817dc2a0c15020a71017d84cac06390e8b8146825321cbb08f70a4084182195f134d09cc426be119209eb04f285c440cf2107c84c4c08bc32b908e985718531a027708e907cf826ba00ab0055009d8359a0e7f073d039f8171a0eaf075303ab816fa00a7004b00278014c12b20caf04c44191e0b7e0fad032343926306e0e0180b78092c29410dff815280aa414ce018708fb806d6036a0f0a86cdc299400960e4685c9c299c1ffd090382338118a08a70453048142e4617220b930bc84362e023e193086b0c0bac1b1509a582278240a134307f704d0811441682144505bf836f213430b7b05be816ce2fce05b28407c0b1c0d2612568246c203c091a05aa84b9c03bc0676081d81fc80b0c06f103738b4a82074059a0372837ac2f641b3606338abf82e020be305150bd280b34125104c98474825cc0dea04c902f88131c0c4e06330337c2f7c06ed01f98329819bc1d16127a80fac195c1e2a09ae80f8c07d403f201f084c2c29d414e6132104d041b16179606c50a2a425d62d3609a484a0c28cc145e090d88dd8066a12170ac7020282bbc01fa0d61061b422ce04de066b04d0421661492003507664121e090e16c480dfc0c64037e15d2828cc288c22d60a430590839241cba0a5f04a0811c608c204710036400a600520519022741e360e060c4303c5812640e5a135f03a8c14d40d7310c70327c1d44094105c5842c855f20b6b020d07eb809a6042600308130c2fdc0c9e06530a414081e0c46069102d54032e1562105904bd8625c121a0925006582bbc130614b9035584cec19e2097d0674861e404d6098703c681b041f16068b073884c04130a13cb0a6c825c201970925056282394121a18950471838741166069505588416412f6057f05ad8625c16420bf102768242c12ea019f014780a34130e02610134809ac19e20fbf09bd81714127a06b5035c816d41fb60dfd0b5384e041be2041704be837b42fde128506608381c1bd20de30700837fc14160e0f070582e5c17720d090ae18041412e21745002780084024a016100b3805b4018e00cb01038587415a60a6f85378020a1fb71747049243f4e1f66157487d5c3ecc1f1b0da507c343a3e0e6e0e8e8794c22cc11ca08e302768242c121a09750701855a4250a0e0106f68282c28650f0385b582dec088704430ac143b6614be19df0c1b438160dda17d286d1c4a940e620da306f0c1bb40e7a18fa86cac1c140d82066b03c484a941f16073d06d1436060c46190c86a5c092c1a2b105f0c094321e0c3210e085dfc2efc082e045880cfc2ac407ee0c8680c0c25dc031608e30508863b4121a189504598239409da0e0500cf806743266018104c084fb412f90d0985cb84bc2198318d306f04329607e20d568523c0b3415d60a470c8b806942fd50023800c8008c1c0a0bc709aa42a5e152e18b6863ec29ec14ee00650934828ae145606bc8627c265412ce09ad8277856ca13570a79053b826a633960e0484d3c210c209d072f817f854c4233d061d830e81cba134713f90c7e4267e178e061f02ad8313c2a96080b820c82026087603b880e3c000427fa01c70015417ee0bbe1697010bc19c40bf5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x389041981fe428a2045904b68200c079d00a3807782bac046a02cd00d380a94071201af04708237c14120e1d045881a5412b20ac505588411c31ae01590b8b8029401460a9d01b780de400de11a1041e8030c236e028f057882a8c07a614868296c255401de02cd00d3806bc11c208df0504838741162069507f9800c40a5a0959055883fc20a5b08e1046f828241c3a08b1034a8255401de01a7016683fcc006200330484824040fee023500d680e24178a0bd7028680f3c12da0c39019d8046c106607fb01bc802c4268200bf04b28255c06a6121d04b740f3e1202050d05eb82f140062023501c480db412ae03cf04b785024106603f183c884c4a079f0901028682f14006208e1048481fdc15d60235015280e2411be0a09070e822c40d2a03cf041e820e40ff60459022784d040876061904b2813c412c616f50133828fc2f7103cf807782404046a02cd069b8329412c6096502118655a06db08e10484824040fee02cd046f828241c3a08b1002781af4001e10d504b18186406cf15630a04400c607f6096d01f8825bc080a0969020482564046a02cd00d68069c11c208df05048387411620695048480f8c079e05250296814a412aa093b0077800cc228e0031048085024178a050d06d380db406ce083903468255c285200b107bf81fec017a096109a08419412c9003184aa82564035a01a504708237c14120e1d045881a54155e040b06d38255c009e06bd0000840040061040b8cd8800ac1476) (ReplayFast.packedGroup 2 0x2dc2f5c178a00ef0470824240fee01ad046f828241c3a08b1002d8017c014a036d03fd81164089e08050390818640e46052d01e78140c12c60d11049d825b4238a107b0230813d206db00a3048081434178a08e1048481fdc046a02cd01c4834dc1872096304b68343c079e036d02208255a014b0901028682f1411c2090903fb808d4059a))))
def a4 : List (Nat × Nat) := [(17,0x5922be83841ae0d504280dc02e007), (20,0x7c836014009904a02200b2039), (24,0x14905702a4102079030812405c029), (41,0xff07b030017009602000a404e007), (42,0x9702fc15c07102780dc05e007), (45,0x14906082e01680ae0548264100079030812406a02e014809c030015), (62,0x2920fd06082f01700ae05482600f204902000b8052019), (81,0x5241800ae04001e40c204901a80b8052015), (101,0xb003f41c00cd06482d015009904282000c205802b8130082034), (157,0x2000f607703781ba0c004f02700fc040), (192,0x5201900b805a01a00ae05001a0060010007), (207,0xb003800fe06102c015c0a0041), (218,0x29c0ce03f81b40a004f026811808a00e), (223,0x5c02c00f007002000e2068030814009e04d02380c004000d), (227,0x19809803601700b005002681240700350100064010005), (246,0x1680ae017006402a005), (248,0xaa03500fa05802a8148088014), (250,0xe106f83000be040), (252,0x3fc1f20e6070837c1b80d606382800c0046), (259,0x7c83401920c40548264110048), (267,0xe106e83601ae0d206302580c2056), (274,0xa403200d00570280124032007), (304,0x1fe0e106f83601920c40440218090046), (308,0xab816007002000c8058028008), (313,0x16006f835c19e08003f8184092019), (381,0x2e012e07802b810007103580f805e009), (435,0xbc03f41f008003c81a00b004901b80d4052018), (441,0x2f00c904c81e40ec07402480e0052019), (504,0x3fc1fa0c105b82c0132040), (517,0x15a023009802c00e006a0270100064014008), (545,0x3fc1bc0d705b828013e08e), (548,0x3b01780ae054821405c02c), (553,0x6c030017009604a0220080018), (568,0x128056829410a03801800a404c008), (579,0x1920c605b82bc12c087), (582,0x1b00d006483101520a504c8220052019), (612,0xf907083601aa0d206002e014809e04a0150080034), (631,0x3541760b705a82b4152034), (641,0x4001820bc05802a4132040), (652,0x1800a5042814009a04602000e0060029013008002c00e), (662,0x14905a02b80f206102480b805a029013806002c015), (729,0x3a01b00d006483101700b0054822010e028), (730,0x1ac0ce03b01b80bc05802b813c08c03800c8058028008), (738,0xff07883b817c0af05302380fe071), (760,0x12807c830017209903c8124080030), (765,0x7983841b00d706a831816a09604a01840ac054), (782,0x8003e41ec0f407403841920b8), (793,0xd006602c01580a004e0238110087), (803,0x3f01d80e006a034019a0c404e02300b804c), (807,0xfd07a83741780b0056829011802c), (823,0x1b40bd0598278138092), (860,0x7e83d41780b0056829014009d04c823010a02c), (866,0x3ac15e0ad05302380de02e), (890,0x3f41e80f106803301700b50548280138094047022010e034), (919,0x3c41d00cd05681fc0de04f), (927,0x7e83ec1ea0d0066832818808c), (936,0x3f41ea0b0056829014009d04c823010a02c), (939,0x7e83d41a00cd06202300fa04c), (966,0x7f83f41f20ee07403901b00d705802bc15a0a4050027813208c04281f80f002c), (1028,0x16e0a204c825c124084), (1029,0x2dc16a0a204c825c12a092), (1031,0x1f20d5068032413208804281c40d2029), (1036,0x8003841aa0cd0608264082019), (1038,0x17803e81e40ec0740388160070029), (1068,0x9402a00d003701800b4052005), (1113,0x1fe0df06001840be040), (1140,0xa703380fe071030813c08c00e), (1153,0xe805c02d41600a90530288124085), (1157,0x38015007903881a00c205e0148090032008), (1158,0x6402600d005802801240880380100064028008), (1184,0x6402600d005802801240700250100064010005), (1209,0xbc01f40f2076038816006a029), (1210,0xf607983601aa0c606002580ac040), (1218,0x16007f83b81920c6060023810006102c013808000f), (1220,0x11804c01540920370100064010005), (1231,0x70832416e0b50510264124018), (1232,0xe806c03241880b80548288132095049021c050018), (1233,0x8003fc1fa0f907883a01c80d806a82880f0070), (1234,0x6c03001700a004a0220080018), (1235,0x2f00f105481fc0f20760388160070029), (1236,0xb2457d08c02600f205701c0080010007), (1237,0x5922be846013007902b80e001a007), (1238,0x7402dc16a0b005782a4110085), (1239,0x11807c03581a809802a010406e019), (1284,0x164c15c02e), (1301,0x5680128034014006), (1315,0xc804c01e40c205502480a4032005), (1335,0x9602b00d803c01800b405400f), (1352,0x3e41d80e105702a40e002e), (1354,0x8c02600b004101a8064028008), (1355,0xd7067830416e09f), (1480,0xc420c004e816808003a), (1481,0xb0821809e0490130058010007), (1503,0x2e013a09904b022010a018), (1508,0x1fa0f8070835019a0c806082600c0058), (1573,0x7203501980c8042011002800c004), (1575,0x1d00e005a82c0152088042818006c02e), (1592,0x8003f416a0ae054828008002e), (1598,0x56809402a00d003801780a401a00a), (1603,0x7c835417009904b022010a018), (1618,0x17807c01fc0f2068030815c092038), (1623,0x7801c000c004), (1632,0xba057d051008803c01c), (1668,0x62304f816808403a), (1674,0xf106202d011806102e8154098034), (1701,0x78831016808c03081740aa034), (1709,0x2b404a015006801c00c005202700b8054014008), (1712,0xbe03f01800b405802b414809c04602000fa07402a813407802c), (1728,0x7f83e41e20c905c02dc132078), (1733,0x17c07e02f410007d03a015409a02d), (1738,0x10007f83f41f20f106782e016e0a203f01e00e005f), (1741,0xb0821808c02f0148058010007), (1745,0x4001fe0fd07d83e41e20b805b82880f0070), (1776,0x4001fe0fd07d83e41ea0f207883a0144070), (1791,0x58419c0c803f81b40b00500278134092007), (1792,0x14906a01d00c205802a8134092014), (1794,0x1fa0f907a83a81cc0a2), (1796,0x1b18c22042), (1800,0x15a02500a803400e006002900b8054014008), (1828,0x35019007403081600aa04d0248118028008), (1838,0x380144060021008800c004), (1861,0x16007002b010005c02c0140058020), (1863,0x8003fc1fa0f906f02ec16e07e), (1900,0x6401600aa050026812408c041016806401c008), (1921,0x1fe0de06b82dc16209f), (1925,0x7703781a00ae053821c09c02e), (1930,0x15a025011805402600d005801c00c005202000c8054014008), (1940,0x31182e816805a01d00d003c01c), (1969,0x56809402a00d003701680a403200a), (1990,0xf807002000fa07903a01a00c205802a8140070020), (2005,0x1f00e006a02d010007d03c81a00c205802a8140070020), (2025,0x1f00f006a02d010007d03c81c40d005702800e006002d), (2027,0xad012808c02a013006802c00e00600290100064014008), (2029,0x1c80b405602a014a034), (2030,0x2b405241500980340160070030014808003200a), (2031,0x2600b005502200e005a0290100064010005), (2033,0x14808c032013005802801240880380100064010007), (2037,0x19009802c014009204401c00c00400190070030010007), (2038,0x5201900a804c01a00b005002480e00600290100064010007), (2040,0x14006002b810003801a80b805a020), (2041,0x12805702a00d003801a80b805a008), (2042,0x15a01d00e605a82c015c0a904400a0014004), (2043,0x7e83c41c20b505702a408002e), (2044,0x9402b81580a803400dc05c019), (2047,0x5e415009803c81a00b00370148064010007), (2051,0x9402a00d00380148090042008), (2052,0xbc82a013007903401600ae0370148064010005), (2054,0x8003041780b505802a4140040), (2056,0x2f20fd07082b815007903401240700350170050010005), (2058,0x10007e83841ae0c105a02c01520a004c82481100870420180080035), (2059,0x4001c20dc06a8324140060), (2061,0xad003500c8054014006), (2069,0xad011804c01e40b005702080d403200a), (2075,0x8003e01c20dc06c83501a00c805002600c0058), (2079,0x2300c105481e40b00410148064028008), (2080,0x2e0160078038010007f03b81c40d00610280124060019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d30560810a417f2095d00b88165424be0485024485c9412460957001a801b400e6060282cac2574116208e1046f828241c3a0a110278824040cf2059b02cf825942ec219c100008255c085704f304aa410a62e2e093b0560822c411c208df050483874142204f1051182404047a0679001b80fdc12de040304b68103c12d20415020482ac40dbe16e305bb82dac12460155001a825541f76095702ac8180c175e007300d2801b41fc216b302cd8165412ca095d01e7c05c432c9024584b48242412c20c8105f781b0419260f8b02cc84afa000b040304b680fdc12de0737022e8240401f6023d04588238411be0a09070e819e4081e0969020a82ac40ce607750b7283e2c127606ab035781d0c0e82095f05738001412c2065f05d08613417de12bd04b285b8c16f60b71049183b8402aa09550795810a4085604f504b1800d432f100058201825b4081e0969020a80fdc12de077507c581aac12be0ae70b72858140e8207430357824ec0ce60735039b81174120200fb011e822c411c208df0504838740cf20ab1013780f3c1246024500aa82e84257a095505bd82dc41e560ee1027a80014085200350cb58258a079f095f0573824ec1582045d0480803ec116208e1046f828241c3a06790201825b4082a04090558813ec1a72095704aa80f3c0c060dad011a800fc04a70a67035e4091604de095f05738581412760ac1033982404047a08b104708237c14120e1d033c80fdc12de040304b68103c12d204090558813b41212090704ad8248c02aa095507dd8255c079e0603014b808d405260a6705348094c04960245035e8330412c6003506f1834f401020e150336804141a1106038480808f4116208e1046f828241c3a06790558800b400560dcd000c825940d7a0603032ac000c12c503cf857382404047a08b104708237c14120e1d033c82ac4010e029b06e680a4c0543096501258180c12c501558560819e4278a00330043802240297040b0036400de07ee096f0201825b4081e0969020a81024156208e1046f828241c3a08b1048482f6c02aa014b001b84a940ee607750a3a84af423fa16e507c58257412c2153b04af824ec0d5e073d0353836740e56072d04ab814440a1e0507011c8240412460955035884f141a7a008706e682592006f014b0484823840812040f020180fdc082a096904b6825bc079e0bdb0558800dc257a11fd04b0854ec12be026f0150817fc0e56072d02888143c0ac6050704808248c0ece076904aa833c40d5e06ad049d84f14047a029b0149417fe27f20779037c40a8612d211fd04af84af42a7613f9048481bbc0dda06e707028258c25421533012585b941f16095d0b0281abc0452016f00e08053e054e0292801bc052c121208e102048103c080603f7020a825a412da096f01e782f6c156208df0504838741162068b034181a1c12ba06a70575800dc0dde06e704b1852dc04520bef05fa8258412be026f01258371c3139003784708237c14120e1d04588103c12d2068b04ae81a9c0d1a092307388052c02aa014f01fb825bc0806096d020a80a840bfe06ab035781ab40d961605049d81e1c261e126302ae8157c0a860bb704aa800dc0ece04c7030cc2ff4174a037682ffc103c0806041501fb825bc02aa014b0150825a40d16095d05758238411be0a09070e822c40d4e068d0738824240812096d01e782f6c15620dbf03b581da412c20cf102948158c0a4a026f049d81ca412aa0ff3011c80a64052502a184b481a2c12ba0aeb04708237c14120e1d045881a9c0d1a0923034381a0c1ce20bdb04b6824240e0a12990380817fc0d3a14b704b2836fc0ed20bf5010f825840a52052504af82bd402af01a70c484052e07ee096f0201825b4081e0969020a81024121206b3030c8052c0da606cf03c181e240aba11ec80a5c238411be0a09070e822c4081e0969048481024080603f7020a825b412de06b3030c82fe412ba06a705fa8257c17de0961054780f3c02aa015700a582ac427f2073306ce8255c0caa0707094c81c0c0d4a0965097981dac043e0265067880a4c2e1e02a10152842940f0301a103b8c05c40d790733837681b9c253215908359c0fdc12de040304b68103c12d20415048484a940e62072106f081aca0e430733095281dc40df312990366c1a941f1506b38204824240806096d01fb825bc081e096909528367412ae08e1046f828241c3a08b105ed851d412ba06a708fe8257c257a153b04b081cc42592041501e7805541562072b0396814440a1e056302af8141c04720901049181e040d9a0761067881ac41a7a09650132833941b9906b184aa8240411c208df0504838741162095d03538258c21ca016f087585d842f5e067180c381af2079f0bdb05fd80f3c0c32065b895281cc42591061985ed81864259207010373819560e56055f03c24186617b606830343852dc0e0206e703c481e140d96055d03b440f3e17f60bdb03388192c0caa05e701e781d9c0eca06e70220c1a74253e12c881e7c4a940eea16c081b6c462412450235849d85814035b0ac107294029e005a002b051e8406a014b08e10484824040fee033b019c8255412c600a3830985b6200fb023b0b4a8240200bf096d035881acc18aa095e802dc2554014600ef011a80b34071201a504708237c14120e1d045881a54121203e305eb8017c00b60aaf000084174081606bd027a820441026080d05e281434009e0c3904ab825b424ca0ea904b2815242106096e802fc255401460bd70077808d4059a01a701c48238411be0a09070e822c40d2a1147049d8017c06de0c390053825b400de05290562858a40f4213950281813d400020900802fc2384121203e304aa8028c01de0aeb011a80b34054a08df050483874116208330287820f40ff6005f05578000420ba0813027a81184248a095f0676825b40a52007c802fc143c17ae08e1048480f8c054a0389048082f141eda044f09a0825b40e42061904b280cec12c60379089980d5c12de131304ab4016e12aa00a304808143400b5) (ReplayFast.packedGroup 3 0xb2b093b0491805ec1f760957024483f7c12c60611030a80a820913017100bc825740c2a096280bdc24ec12460035052c8288c116208e1046f828241c3a0901033c825542d7a00010ac5805ec2171048584af8296408ba0901007d808f4116208e1046f828241c3a06790558819dc17f2095d00b880a8412ae04f3027d825541246000108dc40a8612ba095f057382404047a08b104708237c14120e1d033c82ac40c0619c10150846f208530ae70207810540806096d01fb825bc0e62000504588238411be0a09070e8284409e20245039b81174120200fb011e819e412d20ab1048481abc0d4a06ad095f84a841276))
def a5 : List (Nat × Nat) := [(2,0x7d83e41ec0e806f83641720ae040818408202e), (27,0x3e41820ae040818408202e), (45,0x5241680ae05482000f206102480b8052015), (47,0x5f01f80f107682b815a08003a018407802e), (62,0xae03c81840b202e), (81,0x3841aa0c105a8264110018), (82,0x70830415c07d03c81d405c018), (83,0x15a023009802c011c0700350100064014008), (165,0x15a025011805402600b003801a80c00520240100064014008), (167,0xa683800c205e02e01600a0020), (170,0x15a01580a804c01b00b004d02080e006a02d014808003200a), (171,0x2920b605a02b81580a803400e0052008), (189,0x3d01d80e807282d015c0ac05402600b004d01c00b8040005), (214,0x8c814008202d0100038018008), (282,0x2320cc05702b00a0041017008001c008), (290,0x4001fe0fd07903a01bc0ae04381c009c02e), (297,0x568027803c014004), (336,0x3e41c00d9066032015c098030813c08804101c00dc05c00c), (438,0x12805702a00d004101c00d405c005), (487,0x14806401600ae04f0268124010005), (532,0x1f60f907b03b41d00d905c82b8102061026810405c005), (533,0x1f20b905b82b806802e), (544,0x1fe0fd07c83c81e20ed06802c0144070), (578,0x7c83c41b20d106602e415c061027810405c005), (580,0x3e41b20ae026811405c005), (714,0x3fc1fa0f907a03c41d80e807283641980ae05602a0130078030816009e04d02080e005c02000c8030010005), (767,0x2000ff07e83e41ee0f1074037c144070), (769,0x2300f906c82b813006102080e006e02e), (780,0x1be0dd05d027812a092), (810,0x1a80ae017006402a005), (813,0xff07e83ec1f20f106802c0144070), (824,0xad004f024811c014004), (870,0x4001fa0f107703a01ca070), (912,0x10007f83f41f60f907b83c4144070), (921,0x4001fe0fd07d03e41ea0f1075037814407e), (952,0xad004d0248114014006), (960,0x15a02900c802c014009a0490230028010006)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117034a80354006a015f0301801b4018206230b7982572000b003701fb825bc0806096d0207825a4082a040905588238411be0a09070e822c41212090704ad81cac0e5a045d0480819e4047a00fb00028006412be06ab089d832e42f4e0f8b03b581da4151a13c105ec8258c0d820cf1033a81904022e092304b0800fc1f7604bd00168255c0d7a0603052b83f7c006a00730043805f402fe006d003284c5c2b0a0cab058782bfc1cd9003f85708248c116208e1046f828241c3a0901033c825bc12aa051b029e845ec1d1e029706e5400b6116208e1046f828241c3a0a11027a80fdc12de040f04b4810540806096d04af81aac1f1606c104b08299c144a113b05ec8248c16ee045d0480803ec0cf2040907dd812fc097a09570929840bc0c0500198002810540812072b039681174120200fb011e822c411c208df0504838740cf203f704b78100c12da040f04b482ac4003206ab089d832e432da0f8b03b582ddc151a0b7109e082f6412c606c102de8297c12460961001681af409ea0a67083684394001204bd0839400b6116208e1046f828241c3a0901033c812241fbd00198573810540812072b039681174120200fb011e822c411c208df0504838740cf203f704b78100c12da040f04b482ac400b20c0f0016813ec17b20d3904ab84af412aa060304b0800640d7a0a23052c81224090a00010076842e4007e093a800cc069412d20bd904708242407c608b1046f828241c3a067905088289414ce0019027a808d408c219410a018257415ea00630816400b600b20c0f057380014082a0409039581cb408ba0901007d808f4116208e1046f828241c3a0679001b80fdc12de040304b68103c12d20ab1049182b14005a12bd04b08044c0d7a04f505128299c085606ad0a68865040ed6076904ae864b419e2053502978061c2e1e051b0132809bc12ca078509ad8133c1fdd01138207825a407ee096f0201825b4257a0961049181174120200fb011e822c411c208df0504838740cf20415020482ac414b204890242803b418b6093b035783f7c02aa096304aa818440c2a19d301508255a005b0923002c8303c15ce0005020a810240e56072d022e8240401f6023d04588238411be0a09070e819e407ee096f0201825b4081e096905588242416ee0b6b09e082f5414be002d035e813c414460489001a842e41fbe000104b1825540c220d3d030a8674c12ca095d04ab85064003e060301508069412c201a10360806340f0e0105826f85aca00b30ae70002810540812072b039681174120200fb011e822c411c208df0504838740cf203f704b78100c12da040f04b482ac400b2092305628041416ee0b6b09e082f5414be002d035e813c414460489001a842e41fbe000104b1825540c220d3d030a83eec12ca095d04ab8007c0c0602a100398069412c202450036806840cd20fe100c685aac2d65002d849182b1408ba0901007d808f4116208e1046f828241c3a067901fb825bc0806096d0207825a4082a0ab10508810ac09ea0a67051a828dc12c2002d0360801cc052e078908a1819cc309a065d033482554052618350aac4041612460ac50002810540812072b039681174120200fb011e822c411c208df0504838740cf203f704b78100c12da040f04b482ac4121212bd09648258417f2048504ae81af409ea0a6700c3810ac0d5a16e503b484a840a5e046f0ac586064279210e50bb04016615ce0415020481cac0e5a045d0480803ec047a08b104708237c14120e1d033c80fdc12de040304b68103c12d20ab10484813ec17b2167104ab84af417f2060304b082574034a0485057a81af409ea0a6708fb808d416061819023081ab42b090005820a810240e56072d022e8240401f6023d04588238411be0a09070e819e4006e03f704b78100c12da040f04b482ac40e6a07310002805ec0d7a04f505128077415ce0429008282de416fe0bf905f78257412c2018705338044c09f60957030180064034a0235071e8067408c20063002c84312022708e1046f828241c3a08b100bd81af4081e0969020a810240e56072d0201825b407ee096f039a81cc4000a0037022e82404047a04f500ee82ac401f60ae702148041417de0961053382fe412ba018705bf819e4121209230562810ac0d5a16e50950811bc2b16181902c683fac2ec210e5052f856aa020b0ae7022e8240401f6023d04588238411be0a09070e819e407ee096f0201825b4082a040f04b484fe4006e0409055882424120e095b007684b242ce2093b054682dac1246042b0533828e414c60a35051b82584005a06c100b1801cc019a177507c58434c0bae05d908a1801b4160a12bf0b8b8165c2fb206d904aa82bec02be096500d983eec0226010504ab856bc06ba0d248215c248c2c0a093b022e8240401f6023d04588238411be0a09070e819e415620235066d800b40c060a3b04ab8450c0855042984588238411be0a09070e824040cf20969048482fd40d56113b0b3883e2c151a13c1049181b0425420a5f04b08162c14ce158b07298336c08ea14e70016407760e620901007d822c411c208df0504838740cf2096904848257c26760bf50355844ec12c6167107c581b0c0d8212a104b08162c15c2158b0970811cc0fb20955028d83c0c3136096500ee851e202f70415020481cac0e5a000501fb825bc0806096d039881cd408ba0901007d808f4116208e1046f828241c3a06790207825a427f20ab104848284409e20245021482b8417ea06ab089d85e9c2ce20f8b054682dc427820923036084a8414ae017b02ca8258c00060fdf00bf800ac20da05bf02e180a5c19e206750b528073e039e029282cac18e40b0b058502df405ee12460901011e822c411c208df0504838740cf2048900bd83f7c1f76096304ab834f40c2a09650ce0825720853040f020a8100c12da03f704b781cc40812072b039680014116208e1046f828241c3a0a1102788091408ba0901007d808f40cf2096905588242412be0a59021483e2c254204850076859c40b29) (ReplayFast.packedGroup 2 0x16c1a9c32c9001984708237c14120e1d045880fdc12de040f04b4810540806096d09fc82424000a1299035283e2c0d8206c303818259412c20ae1039081dac19e20223013282ac40cea02930154851e40d7a02ad014c80a5c0546076903828255c0e020707001b82fd422761671054684f041246))
def a6 : List (Nat × Nat) := [(2,0xf907b03d01d00ae040818408202e), (12,0x1f20f4074036419a0ae040818408202e), (22,0x5680a403200b0057027812408800a), (130,0x1ac0c605f829813008e044021c06e016), (231,0x2c00e003081700b0050027812c04000f), (706,0x7603941b80d5068033411804c), (714,0x7e83b01ca0d5068033411804c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9690201825b407ee096f0002839c40d16068d04ae8248c158a001903538016401ee0ff309e0810541b7e036d035e8289418820a3f04b0805f400ca003b049d813d416b214a500888036c0e0a0aeb048484a94006e04090558803040eaa018d00ce808e4046e0729027f82402031b01af00f18057c1e9a17170a7e405f615d606a70145809fc272e019d03618078c173900f78207825a40806096d0002839c40d1a08e1046f828241c3a08b10345825740d4e0059000c8248c158a0687048480fdc12de12a5001b810541562016500d3805f401ee017f03b581d940dce011109508057c0e2e156a80bfc238411be0a09070e822c412ba06a7031a818c412be16ed04b1405f6034e01650207825a40806096d0002839c40d1a08e1046f828241c3a08b10345825740d4e0059000c8248c158a0aeb034381a0c121203f704b784a94006e04150558809f4033a011300bd8199c0f120785035d85c5c1c0a015f008881da202f7096f04b284bcc04d6139e8089c257415d608e1046f828241c3a08b1048484a640e0606bb04b284bcc3266026501358063417de04f1007dc32040bad00f7814c80594081e09690201825b4000a0e7103468238411be0a09070e822c40d16095d035380164007e0019049182b1415d6090901fb825bc254a0037020a82ac405260229010f8258c12ca101f00888057c2e2e07030201810541212096d01fb825bc081e0969000284a941ce2068d04708237c14120e1d045881a2c12ba06a7002c8407c0dde06870060818ac0c7a078703c284a840cca05df01bb82f7c1fc900db849182b1411c208df0504838741162146901b681af20183040f04b48100c12da0005073881a3411c208df0504838741162068b04ae81a9c00b2003f000c82bac0d0e090901fb825bc254a0037020a82ac40ed600c103778259412c6021906e381f4a007f00190207825a4000a068b04ae82bac11c208df050483874116206a7034681a1c1212040304b680fdc12de12a50738800dc082a0409055880a1c04f20cf10141800fc01aa0955002c81dac0eca06e7038b84a840f1207870b8b82edc01af0bdd02ac403560d0e12a506a083a4c0d3a06cb094c81e240f0e171705db81562007f08e1046f828241c3a08b10345825740d4e068d034381a0c1212096d04b784a941ce20705001f8030412aa06f106a081b2c257e07890ac3813cc0bea07288060c248c158a096f04b6823841212005903b581d940dce0111095081e240f0e0665032c85c5c16aa015f0966824ea007f096f038281a3412460ac504708237c14120e1d045881a2c12ba06a703438242412da12a5073882594007e0955002c81dac0eca06ef03738044412c612a103e981e1c010f01af0031c5c5c02bd0059849181aac0d5e06ad0b0285d6c1275003f838281a1c0d0612a50378835041d260767035581abc0d3a06cb095f834840f1207870ac382e84176e0c01033640066081e0969000281a2c12ba0aeb04708237c14120e1d045881a9c0d1a092304848100c12da03f704b784a941ce20415020482ac401ca00f3006a803dc12aa090104ab81bc40e0a07290b6e808e40c42060f04b1825940fa602a5000c80a4c19e2024b03b581aac12bd001984b7825a412120d950a8940016006e03f704b78100c12da040f04b481054156208e1048484fe4000a06ef037881bb40dce0e0504b182554253212a10b7283e2c127606ab039e82b04021a095f03c382b9c04961717000c8057c01d600e700678039412020957049181fdc3005001984b481aac12be06af049d8059c0396133d07418248c02de108704ae4001607ee096f0201825b4082a040f04b484fe4006e040905588238411be0a09070e822c412120005038381c142532070303908255c15f206a504b283e2c0ed60769036181b0419e20ba704b082b8404ca001903928036c007e19c9028a8255421ce011100318257c22760cb90bd3818d427820963029e8086415320be101498016405520a570a3c81af200c708e1046f828241c3a08b1020a810240032072501fb825bc000a0707038181c1412ae040304b682424081e0969039084fe4253206a503b5833c41f1606c104b08036c007e0515049181a5421ce19c904b28099415c206c303b4800dc1562006304ae84bcc043e008708b180a4c2e1e02a5053381e02010f096504ae8087c25e608e1046f828241c3a08b1049181a5412aa011104b08099415c20ba70678825a40d4a0af9055884f0417aa0a5f0019814f422ce0a9905cb82e7c17c20a67002c81af42be6029300b885af40c6a06310042c49dc2b150063820a8100c12da09090207825a407ee096f000281c8427f21299035281da408120019038381c0c0e0a095703b5833c41f1606c104b081c9401b6003f0ce4825540222051508738248c11c207f704b28099415c20ba7036182be4006e0ab105fc85b6c32820b7b09e0814f414be0033054c82e5c173e0be1003180164010e05ab010f80214052500878678825940afa058104b18192404320084802cc248c12aa003304708237c14120e1d045881a5412ca095705588241c05460299014d80ab400b1008584708237c14120e1d04588248c0d2a095504b28258404ca0ae1067882be41212063104b185bbc010a12f300b78459c14ce06bd0af985034235a000f019b8068c1cc207b9015b850c2010b07f70b1980ee4289616388031c248c12aa003304708237c14120e1d045881a5412ca095705588241c02c6007300438084c00b3121f0c488450c262e0085006082c3c2dae16f3016b80b52007f0965013282b84156208e1046f828241c3a08b10484824040cf20221069f8007c22aa0213014b8083412ba029300c88156c2c9d001981fb825bc000a070304b28103c12d204150201825b427f20909094c81a941f1606c104b08099415c2072103b5833c40d86070504ab82ac411c208df05048387411620223033a80a4c052e02a90152851e40d7a001904af81224005a062304808035c0c05002d84708237c14120e1d0458800b412b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x171703b4803060a66015e801dc0064081e0969000281a3412460ac503458257415d608e1046f828241c3a08b10353824240806096d01fb825bc254a0e71001b8105415620059007b831041fe6006501b68036c127613c1001d81af409ea070505ac836fc147e14a504b0804440182027d013780674010e07848060c22c411c208df050483874081e) (ReplayFast.packedGroup 0 0x6dc242407ee096f0952800dc082a0ab101378099412ca070303c481e140d96))))
def a7 : List (Nat × Nat) := [(2,0x3e41d00ae040818408202e), (12,0x3e415c081030810407202e), (22,0xa4032015c05802b813c08802e), (29,0x3e415c081030810406a02e), (31,0x3e415c081030817408202e), (44,0x1fa0f107682b815006802080d405c008), (49,0xa0030017e04101e00e0060020), (66,0x1e80ec07403941a80cc0640290108044), (67,0xa4830017e04101e00e0060020), (96,0x2800fd06002f416a04101f00e0060020), (106,0x4001fe0fd07c83c41d20dc06002d816a0ae05101f80f8041), (107,0x30017e0bd05b02b813c03e), (109,0x14007e83e41e80f107482d415c08103e01840be04f02080e006002e), (125,0x7703781a00cf063021c09c02e), (137,0x14807f83e41ee0f1072032015c068030817c08e02e), (189,0x8003e81ec0f106b02b80fc06102f812408e02e), (191,0x14807e83841ba0c805701a00c202e), (198,0x5242000ff07d03d81e20ce06001f80bc0500278104078038018009c040007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4100c28625c002a034b0b5884ed40a220009038281c1c0e32040f0558809e42a2204508116c4cdc31860b210bf482cd4165e0b2502e1835f416fa1003031680f5c312e051100efc00542d610009899b83024181a0b27059082b3c252a18c305928288c0b6e0c29070f80f7c0e0607830670819b42ffe0bbb00048486c2d61007f859080b942fd20b2f059a811bc05c6169d05928288c164e0b7f07d6816fc0b8612e1099c8190c0c6a05b90616830a4318a14810571801fc062a031302028103c082203f30c56845ac07920acf05e782f5c1c3e027d0bfe81c1414d6027900ea8012403be16f107ab808e4312d007f8c6282b8c2902133705bf82c8405ca17e9017185a74166a0b2d0511801fc179e18c305ed82f5c04fa17fd0182829ac05be03c9067480754045a022901978607c2f1e02cb02d540f2616420b250593809b404de0acf019ac0f7c0f0502df8c62829ac060a0ae3051180aa4066601d50bc785df404ca02cb0c0f852442c3d007f8c6282b8c29021337017185a741446116b055880c0c05460297015480ccc05be010d003f8625c085e04190bff808ac082a03c9013680cd2082b0a230bff80a5c332a002b013e803cc179a136081e4c2b8c14e2149b00ea82f34060a027c819ac2c84164e0acf051185ffc22d6026501378587c066a077f03c484d6c294e078b04cc40cd6144617ff08b582ac40e1e0703013c862b4323215cd0a4d82f3404f902df8511845ac156218c5057182ccc165a0b21059383a4402b2015d016f809e42e2e136105e682f6409fa027d0182829ac2f1e0dab00ea83e14159e026501378124c2c3e10d302418664a06071481099b82c84164e186f0c8580a44051a0acf0b0f809bc311618ad017ec1e2c1a2502df8511845ac1de601590c4b803cc047304190bff4075e2af2015c804ac29ac15620133088280a740125005d819380cbc07920b35059085fa40d4203ef05ad82ccc027a046f057e8288c3152005d05bf82f4c17960bd102df8170c22d6027d0bfe82e940b720c31009980c04318a114f06b382b8c14d60ab500268075c012601d5056d8294c04da14810317818d40c6e13370b4e80b7402320c4b019a85e8200bb18a9019380ccc065e0b35059085fa40d4203ef05ad82ccc027a046f05968288c094a04a1061881264093a0ba302e1809f4318a0bf305f880c0414d614810c0f802540126026d0474865a400ba01330c8d826742c3e02790bff810541d42149f0b4e808e423961336809ec2a34157a0ac3009e809f2019b0b35059085fa40d4203ef059982d6c1d66027d006682a341586013d8c548034e093204a48066c2cd4164217e9035080fbc1d66027d05ad811bc15fa0b3305118311c063618c50463826cc12260303017e82e9417460425020b8109c26f605bf06be8625c2ffe13370c0f82db416fe0bf306188293c219a148102598129c091618a9013c80b7c01a610eb009e8312c00e600cd0be8811f407ed03ef859085fa416b603ef01f985a742902047585f983c8a08df0be90bb8411760dde06390215c230c1af9042985768354c06560f18820ac2cbc166618a90204c6284193d040385eb802a42852010d02814100615d20f3281fbc3d0c2ff903bf819c80fec049a12fa81aec2d1c06b9036d8c0f8358c0b560b3901aec2d2c1ab903378b4a808c42ffd02d7853d829dc156a0ab300364048e078203bf00918529205ab02a300d782c842fd2153b04e585bac049a09cd02c18163c23ee09b8815bc0cf40672033b04e683cc412f1023b811d808ac13d502a184e2826f42a4a09768149c1e5c29c9028b8257830a40b9a147705cc85a92050f14630141c2e5c2e4d027f88d78454413fd027d859082c9411be08b105048387409e10279859082c94164e08b70473862f409e20b8b0c46401ee158a007b08d0409ae044a024581c483bf2047b12030491408d6067618e88111c2cac12ca165d0665808860bba05e6810fc25ac042716950ad04078e178a05e709b180dda03bb0401078040746021a00e507734072e14b2017908d6406ce12aa08e1046f828241c3a08b10480843940cf20a9480d2c2f4c094d018d829b814a402b1017f88db8259a0227045f001e8365a01b7045f03da40356058e06a706cb801ee00ce003f8519800ee147e06bc801bc1bc40ec20f6f000cc14cc02b1000585588238411be0a09070e822c41212040902078100c07ee041504b4825b412de00370002839c4254a068b034381a3412ba0923035382bac158a0019001f800ec12aa06f1006d80354054a01a706208019402fe011301498068c12760035035e851a4146e185f06e48258400f6018c80d1c1ab40323052f03b4405fe12da06f104918238411be0a09070e822c412120705094c851a40d3a06bd03b4800d402f7052f049d4035601b6040304b6800ec12aa06f1001f80064081e0969000281a3412460ac503458257415d6090901fb825bc254a0e71001b8105408120ab104708237c14120e1d0458805ec17de06c109df824ec0322070503818255c01aa096500bf8087c32660293035e80a6410b1019184ae82bac11c208df050483874116206a70491825bc0226078900cd8197c0ca609650149864cc0532163b035e405ee12da06f104ae82bac11c208df050483874116206a704b0803dc0e06011308c982bd40d7a095f0c8b832e412c50113811c808dc0e52050b0480403de12ba0aeb04708237c14120e1d045881a9c12ca12f30cb04036e0806096d001d825540de2040f04b4800140d1a0923056281a2c12ba0aeb04708237c14120e1d045881a9c0d0e090901fb825bc254a0e71020a82ac404fa00f700ce8044c02f6066703c481b040d96096103b48464c01b601d1029781af41b8a017d852b824ea01ef00190207825a4000a068d049182b141212040304b680fdc12de12a507388105411c208df050483874116201af00d38036c12c20bef03608613429b213bf04ab851a412760859035e4036e0806096d001d825540de200190207825a4000a068d049182b1401b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb2f059a85a74164217e9023a852041446041b09ff810c4085a045d0bff8607c312e18ad0557808dc149e00f1020283374186d00098c6282c842fd205b70618830a405be05b9057182cbc166a169d023a8520416660b2d05928288c266e000901f780bfc03aa03e501c6807840552186f054582abc156217ff020c8625c0822057102bb8673c07be0279013e8359c1e6e1887002b862b4218a13608208c630c14460ea9067081434315a17fd0b4a80c4e05860d36816fc2c9414da0a6b013e808e60aee04b28004c4cdc18520c2d059085fa40b6e169d0c618631415c60b2f059a811d429020b2d05928288c164e0acf070f80f7c25c607830b0f819b404320bbb05da82ec417020bf102dd8607c0856) (ReplayFast.packedGroup 2 0x7e0f0e12e3033682ec40e0e07050b0f85bcc04f21943000f829442ffe13610288851ec06b3071d022840b7e29020a230c0f808a431860b210bf482cbc166a046f0c6282b8c18120c0d059282c9c315a04050160833a41afe02a5015680ccc063600cd018382b3c252a03df03c384b8c2c3e018501ac8612203c3))))
def a8 : List (Nat × Nat) := [(2,0x1f20ae040818408202e), (4,0x3b01d60d4067032c1820b004e025410a07c0388178098006), (12,0x2800fd06002f416a08002080e0060020), (15,0x15608003fc1f40f907703801be0da06703201820be052028013808804282000fc06803081780a004f024808000c004), (27,0x14008003f41f20ec06e02d410007c02080e0060020), (29,0x568023809c014004), (31,0xad0047022809c04a00a), (46,0x2e20eb04a82140fe0710368130058006), (61,0x56809402a00f2068024811c08a04101c00a4014008), (63,0x1d80eb058825410a07103680c005a006), (74,0x7002b810007f03701840b804f02080c005e02a), (102,0xb803c01d609504281fc0e206d0340140098006), (105,0x7603ac1600af056829011802c), (106,0x15a02500a8038812408e04501c00c005200a), (109,0x15a02500b505682940d003801b80c005200a), (123,0xa4035819c0c805701a00c202e), (137,0x12805a82b414a07102480e0052005), (145,0xbe03c415a0a404602000fa07a03a01b00b802c), (158,0x7603ac14808c04281c4062006), (189,0x1fa0bd05a82b805c02c), (190,0xae05600b801a005), (191,0x16007002b80f205c02c014008202e), (198,0x14007e82f415a08002080e0060020), (200,0x8003f41f40f407602d415a07c), (209,0x8003f41f40f407882d415a07c), (210,0x3b01820bc05682a814808c), (217,0x8c03501680ae04c016008202e), (229,0x5240aa04d01a80a4010005), (232,0x9a02d00e804101a80b4052014), (235,0x6002b810006e02080f807803001780a804000e), (238,0xb803c00fa071034014008202d), (239,0x35016809c04c02540aa035), (240,0x8003b01d60d504a82140f807102f0140098006), (241,0x1fa0dc06d030417409e04c8248118085), (265,0x1fa0f8064826410e079), (271,0x3f41f00c9057026410e02e), (272,0x7e835c1aa0d306082f413c092), (273,0xff07e83601aa0c606082f415c09904b021c0ac02e), (278,0x1fe0fd07c83b01a80ca06082c01380950428130080006), (282,0x1f00c004001fc0fa07902c010406e035), (284,0x1dc0da06082c015e0aa04e024811c02e), (285,0xf806a01840b2019), (286,0x9402b815006802080dc05c007), (290,0xa483e0100079034015c06e019), (309,0x3e019008003c81a00ae05002480dc032007), (316,0x5b021406c006), (318,0x57021405c006), (319,0xd8068032418c0a904401e00e0048), (321,0xf205b02cc13e032), (323,0x79035816c0b304b82140ae032), (325,0x1de0cb053823c10a04a), (329,0x3fc1e20ec070834015e070), (336,0x15407c03501900b402e0120088019), (347,0xdc06c033019208503e81e40ea04c), (362,0xa083381980c504281fc0fa0790308160098020), (363,0x2500a801c00a404600d), (367,0x3f41f00f007583801b40c8060827012a08503881b40bc05c02a8130060006), (382,0x7f83f41f40f907703781ae07e), (385,0x2c00fd07d03b81c00d404e021410005c028013c040006), (393,0x17807c02000f207102c015406a029), (410,0x2000ff07d03b81bc0da060827012407e), (411,0x7902c815400c004), (428,0xf907b83a41700a004c8258110018), (430,0xc9044802800c004), (438,0x7403601a00c4024002800c004), (479,0xf807002a00fa07903401840b005501c00a4048008), (484,0x4001f40ee06d0304138085030817c09e006), (507,0x9402a00d0035016806400c004), (512,0x53019807102e013408802d), (513,0x13408003f41820b405482640e803801a80b4048014), (516,0x1fa0eb06082c015a0a40460214058006), (532,0x3c019007f03881a00b0055026812405a008), (533,0x2000fd07a03b01d60dc06683100f804c), (558,0x2000fd07c83b01d60d506683100f804c), (567,0x3ac19e0cd06202300da04c), (570,0x3f41d80e1066831011804c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaad0203810b4266e0337059a82c84094a04a10ad5830c40a62169d00ac80b8402c603870bf48037c0b860bf10c0f403c617a60f068066c62b4001218a9059a82cbc16660b2105118625c019a0117020d85ffc01e2116b05e984fc4060e04a50b4e830c4093203f901708633404fa17e90a408170c08de063b0577862cc155e0bf105fa863140412028c8078c045c001218970066862b431520b35059782ccc16420a230203803c417a613f10183812942d3a0c31024c80b84319a027d0bf4852040b86046f031d82bbc31660bf105fa80b243189020981188607a01e318ad02038288c083617ff02188625c31520c09060682cd4165a020905bf82f5417a217fd0be780b0c0d3200f1011f8607c048205aa8078c2ab401e2194500b1801cc06f60dba8104c288c083617ff0556862b4080e18970078810c4019a18a9059782ccc094a0d4702508583c18620c2b024c830bc031a027d00b180a8c0652038701138651404120a83031f818c4236e14808113c288c083617ff059a82cb4316602410ba18089c047e14810b0f8607c31920eab0bc78631204130a230bff82ab4315a04070c4b803c416660b2d059082c94164e1945075882a0c149e0a4d0be78607c2882068f016285c242f1e037107598427c0ed618c5056782e840f1e0d650a4081644051e02090b0f40c1e31520b35059782ccc16420bd309f8812942d3a0c31017080b961afa17e8808bc0024312e00cd0c56862a4166a0b2f059982cb416420a23099b80054066e16b1008b845ac17a613f1025285a74186203f9017085fa40b860d7d023782fcc17e20bf50b8d863142902181f0160835fc1f220c390a3d84d82022f18ad051180cdc001200cd0c5482cd4165e0b3305908101c022e0bd309f8812942d3a0c31024c80b8404fa17e902e1835f408de0a8f05f982fc417ea171b0c62852040593181f08db808c6060a02c1063a4045e022e01110c56803a4080e0341051180cdc019a18a9060682cd4165e0b33059682c84046204a506a385e74185604990617809f40592016301c38037c06de181f016185c6426c2148f024a809e400af00570b5a40b2604fa18ad007482cbc165a0b2105928288c164e0159068e82a2c15620aad0099804ac29020acf0a04809e40f1e181f0a6c82fdc0da2183a8118c62b401d2040701a08288c066e0bd505e582f4404fa17fd0161834dc070e039500ac83474280a0a87068280786011e18f4808bc62b4144603370066862a4165e0b33059082c94164e04a109c98453c16fe0b6b05e982f54179617fd0a9c830c41856049b08b5809f405860407074a80e542f1e18c502ec848cc0f920ba10b0f85204159e0ab1084240336315a18a9059782ccc14460ba3020b8109c094213930bff84cdc17a617fd0be7808c422d602c3020383a5a00130c09060882cd4164202e3017285a742fd2000905d282e8c084a042706be8625c266e0c2d03b281d8c0dfe007f81a581bf200130b2f059a80b9405c6169d059085fa408ea1481003f811bc144618c505718002422d6040f05588033418620c2d061480784315a18b3016480b04022e189701378058c054603870be58037c2812133700038293c08361944808bc62cc1446116b055885a74085e04190bff8293c01f2194500b180a5c06f60159096d833d4022e07628164c2cbc166a0b210bf4811d4290218ad0c598288c22d60ab1020782b8c164e181f09ff84dec27220643015180a5c0666026f0c4b810bc083217ff0c558651401f202c50be7831e402b60eb10347852ec018a178f0567809e42402027c8137c03a41b5101e1859782cd4164217e9023a852041446116b05588103c15c60b33059680784303e13ff09bd84cdc0c860303015180a5c0666026f0c4b80b241b520ef30349803ac05fb048f09b0409be15620a230217810642ffe022b0137803cc19d5026f859982cb426c20509011bc1a44091d01e18a408288c22d60ab1020782ccc165a01e10114809bc05460297019980b24312e042f020c85ffc149e19190015809e401e60501011b40b261446116b059982cb4021a0da9074883bcc01d60279011bc4d84091e15bb034685e3c04f902298511808a4046e1337020d85ffa04df0ae30a4082c84164e17cb014784164159e026f017e8587a03c30a2308b582ac4081e0b33059680b1c0592136102478145c0a1205150c4b85ffc1b52023700038293c22b500cd859782cd405ca02e30b4e82c842fd204750a408288c0012116b05588103c08de18c50571801fc16660b2d02e1835f417e2063903218607c266e0229014680a8c052e0393006f80334058e02c909b08123c0a2e050906d48625a019b0a230004845ac165e0b35017280b8c2d3a0b210bf4811d42902040f02e182fc4303e0d7d031c84cdc04520ab10321811bc318a0ae3014680a5c072600df019980a8c17ea02df060483034164a0b27006680c6c2f1e0acf0183809f4252a078b07ae8127c06ee0555097181e1c2c3e07050ca1809e4149e0e910bff8043408321896806fc288c315a02c1074a8625c085e04190bff8293c32890009859080b942fd20b2f059a811bc318a02e30b4e80b7c08ea1481060483034164a0a2305938630c001202650136809bc2c3e0acf094a807840e2207030387862b404f204050c5980f240d760c2902e1835f417e206430c0f80b041afe069b01b88037c01ba18c0816fc18b4045b05b706be407861c3e078506be8007e0c5a03de8004c0b8c2d3a18c3059080b942fd20b2f059a811bc318a0ae3023a8520400fe0b2700f084cdc001205c306be82fc417ea0643031680b7c003e040f01f9808b4159d001f817280b8c2d3a0b2f059a82c842fd2047502378631415c618c300f084cdc00fe000902e182fc417ea0d7d0321818b405be148105118607c04520b7d060483034164a0b27067480ab406660311017f82b3c252a022d055880f7c003d0311859982cb40636177d016484d840a1e048e800fc2c84164e0acf05118607c318a0ae30a4082ccc165a031101838007c0f05) (ReplayFast.packedGroup 2 0x79303c5852042f52169c8039c002431520afd059782ccc144618ad0066810bc0832042d0bff84cdc066e00f108b58101c155a00f9006f82f5417960bd1013e85ff42f9e02c30ca283a5c02c60073019080dec02b60065003383af406de0b0b0b6a8023c05ee031b057480bba01bf0a230066810642ffe18ad059982cbc001218a90078845ac01f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x148102d583aac3346110f0c6282b3c15c617b68047c288c2ffe0aad0c5482c84164e002b00b180a5c02b2015b06dc814c42e2e012b05678453c04f20c2b061781c140f0e) (ReplayFast.packedGroup 0 0x66c607c2c3e))))
def a9 : List (Nat × Nat) := [(4,0xec075825410a07103680c005a006), (15,0x7f83f41ba0cd06082fc138092), (43,0x39816c0ae053821806e02f), (57,0xf807603ac12a08503881b4060006), (63,0x7c03d41e40e406a02d00aa035), (71,0x7c83b01d60c005a829013008504001c40b005502080e006002f0160050010006), (102,0x1f20f006c03401880c0051028013808804302140e206002b0120082038017808000c004), (120,0x3b01820b5056829011802c), (240,0x2e00f003c81c40d005002080fc05e027), (275,0xb8035418009c04a8214100079038816405e006), (276,0x12a0850308164092006), (278,0x3b01d60dc06d833418804c), (283,0x7c83241700b00548290110028), (311,0xa0030010007902080d405a020), (367,0x3f41d80eb06d833418804c), (370,0x3b01b80ca0620218098006), (382,0x7402e01600a40440214050006), (387,0x1d80eb06e030412a08503881b4058006), (392,0x2e00f9078030416009504282000e206e0280124060006)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f0ad5814dc0f3a078b0c4b85204159e00070180804cc1b5601d700678058c14e218c5008b82a52013f002b036d82db416fa0009003980094165e0b330c5481294185e006b000a8288c2ffe0aad024c809f409420ba3024e830ac18620b35059682c842d3a02e10b0b804642fd2042d06be811bc2e3610df099b83544318a148103d482ff4060a0095006781c542e2e077e8015c002400e60025059782ccc315204a50617801ac002a0a230bff82ab40932027d025082e8c093a0c2b059a82c8403f6009f0a40800ac2d3a02e1008c85fa4019e046f0c62400ae04fa01fb051185ffc155a0b2f0c5482ccc09420ba30ad5814dc312e00cd00038039c02c600cf0c6282fac303e0a4f0114800aa019f030505358075a013f027d059082c9417e60bed04668631405c20305053585a740a6e01d6800ac2cbc31520b33025082e8c081e04130178852042d3a190f0ad584cdc2d6200150c4b401ae001218a9059782ccc004a04a5024c809f409420ba3024e830bc18560c31003983024181a0b2d059082c9414460b27020d81064266e18970b078044400d60b7d05478027c02da0bf705f982fec0c420bed0c0f82334318a016f0182829ac03f6009300b48026403560327007580c54080e03f505678033c2ffa06970528863bc1cfe02788067c09f403f60621028a8082402be00e500674082616420b2705678288c303e0a7f05568066c08a2021b0b0f847e425c604390a494033e0a2a0b21059382b3c019e00e7013c854341d1900eb818282ccc165a0d1d0bc785df401d6110f017e407ee16420b270b8b804cc0256022f0567405b6266e0b35059085204081e0ab1006680a8c02da024b067880b9202db148105478288c0606028d0c628045e04520beb0c0f4033616420b2706d5805741d220acf0b8b808ba013f0a8f013e82c84164a0a2305938104c0f3a078b0a4082b3c156203010099836ac03ae02a305358631417d60be90c0f82334045214a88035c2cbc001218a9059980094094204190c4b804441746160f020d84cdc094a0499013e81274185e0c2b06188351c00e60c11059a82cb416420a2305938045c011e02e1006682ba426c21669028a8123c221e069100358607c019e00e700b7809e402da0ab101148092c013e01fb03ce81e2c051a159305674027e0a2a041d020c8106c165e0b2d05cc82ee4086e13870626831a41766071d065681394013e172880fdc2ac408361337020e809f416420b25059380ddc03f6028d065680a8c0de60dab03b585624159d01fb859782cb4164a0bc703108178c170201d5834081f2428ed016d859285204178e062103ce8319c0cf6043702f14033616420b2f059a8023c083218a9059981284174618970b078106c266e0d47059682c94144602310072801ac0f3606e503458607c312600cd0a4082f1c1f2e062905c08623c02b70bb5072240336156216ed0050c06bc0319008f82e185fa200d7027d059082c94164e0233056781e2c0412015b019485e3c318a0ba103c1853640bb217170024c2d940ab1002580128106c009100258004801cc16fe006b00478045c144618a905e885ff4312e00e505e5809f417aa0b35059782cb4164217ff000382ab42d6200250b4e80b84021e18cd0bf4805642902046f0b2a818ec054603290577863140bca19110bc78607c05960c768012c002400e60b7f00358023c312e0a230bff8001c2d620aad0c5482f442f9e01170bfe803941796027d05ea82dec16420025005080b84005f13390bf440096312e0a230bff8001c2d6206ef055685f3c2ffa00e5060483034166a0b2500c68148402c601650194800ac005e061b011380334004a161f075680ddc088a016d0bae8443c0d2e0f570bc7809e4318a070b0330844f202db0b2d059082c9414460b2703ce81e2c29020acf05778658c045202cb06f58607a014306ef013e862a4166a0b3305908288c164e114f061781274203e076303ce81e2c0bca1481056782bbc320a0233099380b1c0596036c8035c62a4166a0b2f059982c84164a0b2705d282e8c229e0c3106178171c119a02e10b4e81d8c0dfe00f28024c002400e60b7f00478045c312e0a230c5482f442ffa0bcb013e82f54166a0b2f059982cb416420b2505938105c0462004901708043c2fd205c30237816fc2e3605b90618830a4318a114f057180c1414d6178f03af80cbc064e005d029d8191c03aa130b056782e5c0f260657013c81c141f3d0049851182cb4166a007305bf8002431520bd10bfe808c4082e008f0c4b84cdc002a0117007282f2c04fa0bd505b582cbc1642169d010e8044400920133068e80ca41d660c470574863142ee217e88024c148414460b2d059a85ff404620417099b8005401ca0c09060682c84164a0b27056784a540f160209057782ac4031a016500b6807ec054603290bc784d94318a18bf05d081e0c0f1214d90b8b81c0c0e0e02790b0f80124043200c7003580324052a00a107bb408762d3a0a23059682cd404620417013e862a418120c0d059982c84164e114f0618830ac185e049d024d808cc159e078b0a97808740ed102338180804cc04660a7305438323c01250233809980c041b7217b700b4829d401250231816380b2c303e062302d540876266e0b21059382b3c04120aef05588093c043a015b015180c0c052218c503358176202b70ab1059082c9c159e015b0a53804ac045f07870115c1c1404f1021d859082c9c159e0b2502f181b440f0607890a6c82ebc294e0703038d809e418d20163067f8587a0413148103108463a022f18970c5483024181a0b33059082c9c081e0413017880fd42902169d056784a54321e1337000a803cc2d62062108c78148401f3049b08a7403ce18120c0d05d282e8c2a5d008f85118002431520bd10bfe82f2c04fa0bd505bf82dec00e60c09060682ccc16420b27021781064085a04250bff85f3c266e00f300668023c082602f101fa85a74159e052f006fc1bc4258d00cd855682cd4165a0b21051182c9c045e021d0115808cc0199) (ReplayFast.packedGroup 3 0x9603f617e90047811bc17e20bf5054786314303e0305053580c44002b032700494001e00e600090c5482cd4165e0b33059082c941446002502528351c09420c31061581264185e049d05d1809f400d617ff0556800540056008f057480b842d3a15ab029b8625c000e00e70b58806340dde02a30066807ec0ed6190f0067818ac0c7e14810c6280ddc05220b650c2681762019b0a230bff82ab404fa0b2f059682c84164e079d03c582b3c0602013300eb8033c14da18c505c081764013f0bab0b54400ae00120073001282cbc166618a90252830bc00d60015051185ffc155a0499013e812841746049d059082c9c0056))
def a10 : List (Nat × Nat) := [(3,0x1d80eb060025410a0710368104060006), (10,0xb882b80dc03e01800bc05400e), (18,0x2000fa07c83b81d80eb06503101820b0057027012a08c0430214100071036813008203001780a800c004), (23,0x7e83b01aa0d00430214098006), (36,0x67830017e0ba05b02b811e03e), (71,0x7603401940c40460218098006), (79,0x1c00df0600284138098), (80,0x14907e82f415a08002080e0060020), (103,0x6002b8100071027810407c03c01800bc054020), (111,0x4001fe0fd07c83b01cc0e405e02d414407c), (121,0x4001fa0ec07582b41480a204e82540f802c), (124,0x3b01d60bc05d82b414802c), (173,0x3b01be0dd06d02c015a0a4049023c11802c), (234,0x10007083701b00d005d02b814009e04e024811e085), (277,0x1fe0f907b821406c006), (281,0x78030015c08003f81c40d004101c00c005e02a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18eb01948636c2042032080a3c053401ea1225006c803a40a26186d00a98206c07fa169505e280aec12e209830c4b8051c26820e9f09f78527c0ffe097704c083ecc12fa0a45016080b2c310a093d04bc805460a5218a680a3c03a4057618970c368260c01b2097100a6805442d2a097f00a3825dc05820aed07d780cac03ba195b049e80bce0a52160c815dc053417ae00f50912839f401b200e90289861b41036088705e2814942bde031101638264a029b02b1007a8489410360bc50289861841cfa014d0074861b402a603fd0b4a85524126e092509d585ff408321341049980d3c133e159b049a824c4049a0339011380f1c06660347015d80b8c05e6039d01e040aee01d200f5049281494056213ab09128144c178a09210c0b82f4c0576024a81a3c03d430da09370577803a4124a015300a880ff40596034681a7c03a401ea09250c36824dc02a2092b016082bb41f5e032b00ee80d1e32b609210197c2f4c2b5502b1807a8489410360bc50289861841cfa186d044385a54144603b9010980ac42a920937049584f4c2622043b098a82bb408b2093103ff80ce402ea184700fe80cac03de03b30b4840ac6110e00f5073e8489410360bc5028986184144603b901098036401d2186d00a880ff42d2a0bd701588636c068e097104c18601c065e043b098a850f408fe159d051482964145a045907c88125c12f212b7082b81adc2cde0d7d01a5c21bc2d490347881085534192e099704c5859f4131a178305258311402e2034181958611a065f0bd70443803d41cfa1225040d82f140a261861051180ee4042600d90074861b42d2a097104c1825dc08761315023f82bb41496045904be8620c0ffe0175071a8611a05630bd70443803d41cfa1225040d82f140a261861051180ee40426014d006c803a430da03fd04268295c0562097104c1825dc08fe02e30ace82bb42e7a13188194c03a401ea13ab015880c8611c618ec818ac2bb4149603148158c21340a4a00f509128206c178a05130c30839f4029a00d90074861b4110e03fd0b4a82f5c0622099701588264c05c602c701dc863ac04260a5704c58292c05820aed078084c640656031585198611a062312250c30823042f060303024b8305c08ce03b9021d8084c08b2069b025d80c1e183e04e28181c618408fe03b9020c85b7c05fb04d5022c40bce10fe00f509128206c178a05130c30839f401b202f304c9824cc05ef0bd7046040bce0582087f007a8489410360bc50289861841cfa00d900748221c05e60bd70163823040772021304c540bce15de186d00a880ccc07fa02e3018e82204055a029b043e80b0406d2087f0292803d4244a081b05e28144c30c20e7d00a6803a402a608870b4a855242e2608ab046d824ac1c3a0213027880ee40832045906d0856dc05e611df049180c042e0615e30497815240f0e14d905f58135c10f60cf3010682cdc247d02f38426814940e9a074f03a583d3c098e18b101bb820a41b5e146680a3c2f140a26081b007a839f4244a186104438084c077214e90074861b402a603fd0b4a80b1c1306097d00a381e8c0ace074d03c882604323e160d04c382bbc0596033301718366410fe02c986c982552028f00e905e28144c103600f5073e8489430c20887010980ee429d2097d0c368260c028e014d00a98054407fa1695016481d7c0a52075d049e80bbc10fa17a9016580a6c292a16570178c4dec12f102ef8743826020597087d0bd482bbc23cd02c984c182f5c244a169505e28462c0af211df04c38543429d60955030f85e0c0602155704c040b1e17ae122505e2814942b961765015dc1d2c0af102b1806c803a412e200f504938489410360bc50289861841cfa015309a0857bc0ffe041f01dc863ac2c0e09910c358262c132a184f015d40a5e15fe081b044385a5424ba037501b78491c069e0b1b044282c7410fe02b1014b80b0c059a02cb01638243c1336099701648262a0597091504fc827cc137e02c985ed82fe4259102c7827b839bc178a043f074f827241386054903c882f6c09ca0e85090c814742e510297840d82f14244a029704998249c0556043f074f84fbc09ee0d0f0495824d4058b0ecb049840ac61036169505e282f5c106a050d05a68123c2232186101588264c268207ff059980ee431d616070c3584b5c131609950c2782644156202bb80ba85be20563050d05a6820d417ae048f04148206c178a1861088c8124408fe08c101dc853ac16660469023084d041b42094b04bf827e4022a07910742850b4016205e70325821ec053e0ce904f840a5e10360bc50912824cc124e043f027b8343c08b2093103ff807ca052b073b03a4815e2052303bb01de82c1c2e65028f849782fac0b26024f85b18176a049704190c5a409062e62023f81bb808c60c4e118c8117c04a4073203da8113c5ea41269021d82f5817b40e49021b8289813dc0a22021989bf80dd202bb01290083c041c02b90209815d80ac4287d01fb82d5824aa03570b37059a83ce2032b018700ca805b60b5a092a80b4c309c0e7a0c3307d34058e240e0727060c85d3202b30c270ce983e9c0e7a12bf0086c1c240e5500e78490824b414be09290455819e4021a00e70960805642c4604f480afc2ef40ca20680809ec663c125901198261813040941011780b1806bc02230fb10ca2403ae012609288072c170c246a18548066c043c068e10d88049c141c0a4610248039c2ba4158617fa8035c1064178a0511002ec478c1b81002b857480c1414d600150cbe4001e165e0b330004804f4000d0009817981a840d460cc68003c2cd4165e0b3305908288c164e00090c54801cc000e116b05e984fc4060e04a50b4e82e9418620499024e80bc405c2027d0bf48023c08de171b05f982fc417ea0a8f0c6285204303e0305053580c4406660327002e8644401260acf0bff80096339e11cc8003c01cc001218a9059a82cbc16660b2105118001c17a613f10183812940942169d05d2830c4185604990617812740ace02f101708009404f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x186101dc8084c12ee0a4b01fe85a5402a60d0f096b82cfc12fe0491024b8620c19860c170b5b80e240562019b00ce805c4030a09790b37825ea05630aed05758260c274a098080a9c238c31da0887028682d34106a0bd7061d8206c178a186101dc8084c12ee0a4b006c80ff42d2a0fb304be80dbc02ea038900cd8354c151e0aed057582b7c12f2098304c0825ec0d561881089d81a240c6a13970c2a8053622360d7c80a3c238c31da0887028682d34106a0bd7061d8206c178a186101dc8084c12ee0a4b006c80ff42d2a143d023f810ec262a17830c41811641f66097d01b781ffc02ea00f581c4838b401d30a7d00cd4036610360bc5007a8144c01d200d9073e8489430c202b100a68051c0772) (ReplayFast.packedGroup 2 0x51e110e050d05a6820d417ae0c3b040d82f1430c203b9010985a5411c609770c768292c028e087f01608413409220983041482cfc0f42113b06878116412f20fb304be81ffc14b20171012c846fa028f014704b88238c31da0887028682d34106a0bd7061d8206c178a))))
def a11 : List (Nat × Nat) := [(3,0x1d609504281c40da006), (4,0x7683ac0e206d), (18,0x3fc1f20c1058026408003f), (21,0x3c015c080038813c09a03e01800bc05a02a), (46,0x8003f01820b805a02c01580a004e01f408002d), (53,0x10007e03e41820b0056027013209504281f408002d), (57,0xcc038817009a044016808001c008), (73,0x3e41c20c105a82c015a040), (102,0x7e035010007d03601700b0055022010406a014), (108,0x3f418209903e81e4082039), (114,0x1d80e406803341940c80460210098005), (115,0x56806703301800ac05402000d803501800a0040019), (116,0xa403200d0058024811001a008), (117,0x7c838416a0b005682a0080028), (122,0x5e419008403401600920440120050010005), (131,0x14006002000fa04101f00ec060020), (134,0x8003e41e80e807382e016e078), (136,0x14808c032013007903401600a00490208064010005), (139,0xa0832013007903401600a00490208064010005), (140,0x7a83b01720b505802b411802c), (158,0x14c06602a00fa071030811005000c), (163,0x1fa0c105a02a413208403e81e4082034), (166,0x8003bc1d80e106e034019e0cd06202800c004c), (168,0x3f419a0c105682a410a02c), (172,0x10007f03ec1f20f107683a01700b705a82880f4078), (174,0x14006002000fe07d02080ec060020), (175,0x4001c20dc06c035c1a009f), (177,0x2000f907683a81d00d806b82e0144078), (180,0xfe07d83d41da07a), (182,0x7403601a00c60540220090028), (202,0xe806c0340150088027811c050007), (213,0x3d018a0bc05b82d410a034), (253,0x7403601a00c40540220090028), (260,0xe0607203881a80d2049), (268,0x5e01f00d605b02a010007903a0160070028), (269,0x5e01ac0c105c82a013208003c81d00b0028), (270,0x8003e41d00d505c02540f0055), (275,0x16007002a00fa07102c0154050020), (279,0x17e07f02000fe07d03b017808203b), (280,0x4001fe0e106d83601aa060), (287,0x2000ff07083601aa0ba04f0270124060), (288,0x4001fe0e106c03541740b50568278124060), (293,0x7a02f01700b5056826410a034), (295,0x3781a00cf065031810e04e), (327,0x3781940c9054021c09c028), (328,0x1c0c2f80fc04001f40f407903501980b803c), (330,0x7e83ec1820be05c02c014007d), (331,0xbc03f418209904001f40f20740398170082038), (344,0x7e83541820b404c8144092034), (354,0x160070035015007d0308124082028), (355,0xfd06b03041700b5054826410a07d02b80d0050018), (356,0xe805c02dc1680a904400d005c028), (357,0xfd078030410007d03881a00c205802a810405a020), (375,0x8003701920b405002640c0034), (376,0x3b01b80c905a0214098034), (377,0xfd07603041680ad054821406802c), (379,0x1d00c105c02dc16a0a90510248110028), (382,0xb805b82cc14e0a004c8250110018), (385,0x5e02e016e0b5054829c1440a004c8220068018), (387,0x74839c1700b7059029812c036), (394,0xa403200f207102c012404a005), (400,0x5a0210068004), (407,0x3f41d80c105a82b410a02c), (416,0x17106401e40e20580280124088008), (421,0x7e83a81b40ce06583040fa041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94903d084c1c1582167304e640326008a0525044381434169a083505eb830ec10360bc50c3080ee4042600d901fe85a54019201af01c480a940352036f019c80ec4075a03af01f7805ac028a0405096582b04109a0a5700408416c310609e7023f861ac13220cc304f240516008a0b4d040d85a54014611b7021340326008a0b4d006c8206c110e03fd0b4a80d1c076203b700a280dbc072600c90051847ec084d00c9844380ff42d2a00d901a380ec406de038f01db80ed4022a0045029281434169a083505eb830ec10360bc50c3080ee404260a2502028032415d60ae50212825142ff209d1063985b0c03de0421087f4109601920ae5057582a3c2d2a0bd7028682d34106a0c3b040d82f1430c203b904438084c008a052501a380454076a03b7020280ff401b203b101b780e4c071e03eb01d280514144a154f0217860c403de0421022c84d04265e0807021d841c40f460635086f819f425ce12f5043d8194c07b609528064c5a5417ae050d05a6820d41876081b05e286184077208870109801140a4a0347008a80ed4076e040501fe803640762036f01c980e2c070a038f01f580514144a042502168553c085e019b00f78289c084200c90c208117c31b9042f8434805d4028e087d03d182fcc0c6a0f9902bc819f4176e18dc8216c289425aa17f90c2c4109610e20d5300b7847aa080b1711096582324129206a7022f832f4139a03f38572805c414b20d0281a3c1434169a083505eb830ec10360bc50c3080ee401b2088701fe80d1c07de03f302138279c0f46186b04f28101415da0ae5056f805ac13d209cd04ec80e1c0d560d5706df827ba080b034701f780fcc084e0b4d0286820d417ae0c3b040d82f1430c203b904f3861ac13ca0045029281e8c0af208c90b8881a9c2596085f02128221c042600d901fe85a54033613df0516805c414660b6305f683ee4139a10df05ae861941292067d06e783f9c10f6040502b8815dc1aae035304c88258c07d6037f01ca83c4c010218690bfa4109e008a085f029281434169a083505eb830ec10360bc50c3080ee401b2088701fe85a540dee0d0f00518107c11b2131504038132c13e20995042d80d5c21760cc28212c2d340a1a0abb05608108c0dee00a3020f8457c1299042384b1825240827047b063940fce068e03ef00228221c0a1a0b4d041a82f5c1876081b05e28618407720213006c80ff42d2a087d055882bac0822034f082d8602415760ac1020981014193a03f304f28258c082b043d09624104e0a4a050d05a682f5c18760bc50c3080ee40f22159902bc8258c127612e506394104607fa02a301c38103e236e040781d780dba07e70045042f814940a1a0b4d041a82f5c1876081b05e286184077200d9044380ff42d2a06f706878107c11b2131504038132c1326154501f941016008a085f029281434169a083505eb830ec10360bc50c3080ee401b2088701fe85a5413de06f706878107c11b2131504038132c2a8a099b01f9c216c26d103ef802281434169a083505eb830ec10360bc50c3080ee4193607a303c880fbc15d6081b028682d34106a0bd7061d82f1430c203b900228326c0f46079101f781e8401b2088701fe85a5407e60393019980dbc075a0d7704f48280c11b203f58652827ca07e7081b028682d34106a0bd7061d82f1430c203b900228326c0f46079101f781e8401b2088701fe85a54236e03af01d980dbc072a0d7704f48280c11b2019f04f940fbe13ce09fd098a85d22068f0045044381434169a083505eb830ec10360bc50c3080ee4042600d901fe85a540672036f01c980d1c193607a103d183b2c028e09fb01f2c292c077b017501ccc2bb4308d0347844380ff42d2a00d9019c80dbc0726038501bf80fac070e08770022814940a1a0b4d041a82f5c1876081b05e28618407720213051280d3c1aa6016b00cd821a402ea17f900a3803242a9e087d03d1861ac17e6063507cc820a40af2163d033e821ec176e18dd064682b042736016101a980f6c14f203a10040405ae150e0a8900b0403260a1a004505a68206c106a0bd7061d82f1430c203b9024b82cfc2aa6048f0a2b82d0c08f6047f041580ce410be0525006c8221c07fa16950c7584ecc028e087d03d18182c17e6063502bc858f40cfa0357043d82edc019215fb06468216c27360fc507898155c2ac20b9f060a81bac263e164280a3c3b2c2e410045844381434169a083505eb830ec10360bc50c3080ee4042600d901fe85a54028e010f019d805ac06de038701c180e24072603950022850241112034701cc820a4092e047f023d82cfc2a521645022c82a3c069e144900cd814ac2a4e0a3302bc84ea40f4207a309cc83acc07770ecb04b340e662d2a00d9044381434169a083505eb830ec10360bc50c3080ee404260147019d805ac07fa036f01c180e24072600450a0480d1c070e010f005481ffc08b2134109978201c08761071059f81244092e0c170b5b8437c2d86171701a780da42766038d883d8273206d30ae506a983ec42595034f853f82a0402c10347808781434169a083505eb830ec10360bc50c3080ee41a1e12d7098a8201c20e20b3f02488125c10520c17005485adc08460529097c8113c0c26032907d8858f4033e17208194c2a3c15d60ae50188c32c413a10045844380ff42d2a00d900a380cec02d6036f01c980e0c071e010f028682d34106a0bd7061d8206c178a186101dc8084c28160045068784b5c167e09bf02488125c28720c17005484b0c21aa061304e082ac420b20ced04dd859bc137100458087826f4001e144d0c388250c008a0a3302948617405770cbd04dc405ae028e033b00878221c0a1a0b4d041a82f5c1876081b05e28618407720213006c80ff42d2a087f0247812441176143d041482cfc1a1e04590a2481ffc20ae00a900b580e0c06ea02bb04c58257423e60357055d804ac139209bf082d81e441d3209c0815dc14ac0676050d05eb8206c110e169505e2850240582088908f98265c2c8a152700a9c1e840af1) (ReplayFast.packedGroup 2 0x1150560804ac02ce105b04f3407fe178a081b028682d34106a0bd7061d86184077200c9043f81244167e045903ff8343c167a104d04148011430fa02c10b4a80ce4068e0b0100d780fbc15ca016f00f7807fc055617530202c3b2c129903ef851284b542ff2141d0525846fa068f139904a78292c02ea0a5708df406be0f42130680a2c0b0413d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb3f0687811640ffe014500ff80edc07660259012680d1c26ee139904a78292c07df01750cb840d1e05820b0100d782742028b02c1043f827a41292099104b1805141602) (ReplayFast.packedGroup 0 0x19303b9006c8032410fe02c1082681244118208bb0c3e820a4167a))))
def a12 : List (Nat × Nat) := [(34,0xfd06082d015209904201f40f2041), (100,0x1fa0c105c02d41600a9051028013209204402100fa0790248104050018), (163,0xb0038010807d02a8124082004), (169,0x7e83c41820be05e02e01600a0), (181,0x50010005102080f8078038), (215,0x7e83c419a0c105801e40d2049), (349,0xfd06402f01600ad052013009002c), (392,0xe006802b41520a004702200c004c), (404,0x7002b41520a004702200a2049), (423,0x50010004101f00f0070009), (436,0x2900d4064021c0d0058026812402a008), (454,0x4d01a80cc05a01e409803c01c00d4048005), (460,0xa403200f207102c0124088008), (477,0xb0038015c07d02a812408202e), (478,0x14806401e40e205802a8124010005), (498,0xa403200f207102c0154092005), (503,0x5602100d805502480f006002d0120050010005), (505,0x1980c803601a00b80580268124010005), (506,0x5e01f00f006b01fc0f20700340184092038), (514,0xb0038015807d02a812408202c), (515,0x2f00fd07c02000fa07903401740b0038), (519,0x2f016007e83e01c008003e81e40d006102c0140082038), (520,0xa083f41f00e003e81e40d006102c0140082038), (521,0x5c02d415e0ad054822010e028), (522,0x35c18c0af0548264110087), (529,0x1a80b805a82a411008702a00b8058028), (534,0x2900d4066032010e06802c0140098049), (535,0x2c00fd06683041780b8058028013808403e81540980490228104058006)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x917004181164089e1341040383b7413e2012904388096414be02e9009a82a3c17f215d105f5841d41e9209dd04148595c057202af00c78514c078601c9005a808542f2602f9017f80f04038a00b106c282b5404bb0af701cd404d617ae0135044181a3c0db9013584f88245c136a0bc5002281434103614e904f382b0401b2088704fd85e5c15d202e3052f8096410e20ac1008a8011416420b4d0286820d417ae03fd0b4a82f1410fe02b90157852541a92049105988595c10d60c2305c080f0c039202150bc9849e40b9205d10cf280f020253137b04e84020e169a03fd0599800741f6a048f01c380dfc072a1783004140236001a004505a68206c178a050d0c30820d417ae0c3b006c80ff404ba041d01c380dfc072a0129059982cbc166a0fb5024785e0c010607a3030f82fdc23de0cfd02bc834640b620b810403817dc20e1008385608045413f602e30622835dc241609d1053e82a3c15c6016b078b8020c13ba0b6700468259a0253025d020e80e54070a0387002282d340a1a083505eb8206c178a045909a08569413e2042504fe8109c025207a106d9813640af10129812e81074070e038501ca8206c0a1a15a505e282f5c008a0b4d022c84d0413e2042504fe8109c100e169501c8853a413ce03530a76823dc30c208cf0276837dc122e09b5041a80c2406fe0ac1008a830ec01b2088701fe827ec05c6043100b0804cc0252013504b384aec216208290796410c605c60a87002183d2408d614948213c206c0a1a15a505a682f14268209f101a98011429020459040382b04022a083505eb8036407fa136f0a858265426861181009783dec201609fb05438259c105602e3018e834cc0961042583c883a142a160578820ec2f14008a050d040d853a4169a083505eb80364110e03fd0b4a80074268215a504f880c2406ea035701a980f66132a118b04fe40976178a004502868206c29d20ac1008a82d34106a0bd7006c8221c07fa1695043e82ac404ba057903d081d340f22074f01cb80e4c053603cb000e84d0207970bc5002281434103614e9056080454169a083505eb80364110e03fd0b4a80c2406de0375043f8123c10520daf09be84dec1fd10397867684dec068f09cd0664840c20613050d019c80cec1f6602c704f240976178a004502868206c29d20b4d041a82f5c01b2088701fe85a542e2e105b01c380074089e181d076e860ac10c614eb0c0d85e0c00eb0fb301b740076169a1695020c82ccc1f66048f0bc180dba001b0ac1008a8011416420b4d0286820d417ae00d9040d8221c07fa169505e2801d412ee000d09a082ccc165e041b020b82cd41f6e049704de85e0c10560c21074a80e1c07260395000e8097410fa0ab10bd48416c138619cf00a940976178a186104e081e8c0c1613ef02bc83f3404b705770b5a400761582169505e281d7c0ace001d04e08660c1d32186704e182724137601978171866a2003b075903ae8159c0ebe074901fe821f415621499067682a3c1911000d8022801d412ee033b05118607c169a081b05e28143430c2083505eb830ec01b2088701fe85a54137e000d01b780dd410fe088501ab80d4c091e049104c58272408d20b330415853ac08f2048103c884a541d0a07870a168368412ba052b028e8220410f60ba1064682994137609c1000e8010615c214608006c26fc008a007504bb80cec11d60b4d040d82f140a1a1861045f813b41446181f0560804541642083505eb830ec01b203fd0b4a80e1c079603eb01c780dfc071603930064826f402ce09c103d18096c10e21447012c80ba414be046b00208339c078213dd07db8212415ae082b061085e0c28fa019702bc814ac0a3a075f012e805840262030900068397a0613091104d8837e4250a0e0306f38282c1c1e09c104de8381c1c1a0de306f28353425060dfb06f8846cc1c160dfd01cb83b4c1392041d083a8350a0263012d00988262c2b76095c812ec244413620df909428380c1bce0a0b070782a1c154a0aa900e2846c423660af70a2d4065e15ae0b1701c3822fc11d6091104d882b04022a03fd0b8b85f8c02c20f7d04e482a941a4e035301cb8065c1cce0e63018485b5a04b709c103d18011400ea0977056080454169a081b05e28143430c2083505eb830ec01b203fd04dc82d6c17e606350468819f4176a087b00ff815e4298a17170646805841efa09c9055280d4c045e03db0124c0e5c2e7101ff83ae84ccc0bcd0167843e82ac4049a17a90c85833b430f209c304dd826e41392014583d084cfa019309bf05118607c103613ed020d84dac13820ab1082c833b4137609b905f484914247a16510a3681d740e9a14d4803ac2d340a1a0835040d82f1410be15ef0163826fa008b0b4d040d82f140a1a1861041a82f5c187600d9044380ff40772021300228217c0192140b00a285e0c00ea09bd037b8343c0146041f046c84c54167e09c108af826fc1316188304a1833e414ae0166803ac05142f060887028682d34106a0bd7061d8206c178a186101dc8084c0192140b00228149401b203fd0b4a80ce410ee036f01c7801d4109a045f0639832f4167e09b90aaa8666200eb088701fe85a5401b201450bc180ce406de037f01c780e1c10ee050d05a6820d417ae0c3b040d82f1430c203b90109803242816004502928250c022a0ac1052b8059c14661883051785ba430ba047f023d807bc138209b904c58257404ba024901d98096c0f460bf30095819f40106057900b082edc00ea0aa50b9c4059e12860ac1008a80dfc07d603870292836bc010209b901d080b8c138607a105fa815e419361869082d8220413820635033e821ec0ef603d904e440516110e050d05a6820d417ae0c3b040d82f1430c203b901098032428160045006c8123c092208c1045d861f410520b3f04c58257412860d0f055d804ac022a0a5704de80ce4028a00810cee80b8c1372198504e14051607fa169500b380dfc20b6037504e080d5c30d609be8064c01140a1a0b4d041a82f5c1876081b05e2861840191) (ReplayFast.packedGroup 2 0x44f043f83b74091e08290598836bc048d01358558821f4178a004502868206c29d20ac1008a82d34106a0bd7006c8221c07fa1695044180b8c15de0397015180e4c05360333082d8007406ea031d09a08221407a2088103c380f2a01070bc5002281434103614e907d982b04022a0b4d041a82f5c01b2088701fe85a5405de0e870a408279c136a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x75f02b3814940eba0fb30041804d4038a068f0967407161562087d05e2801140a1a081b0a7482b04022a0b4d041a82f5c01b2088701fe85a54072e0393014d8007406de) (ReplayFast.packedGroup 0 0x107))))
def a13 : List (Nat × Nat) := [(6,0x3f41900c105602a413207d03c812008202d), (14,0x2f00f806a02e01600a904c825410a08003e81e4070028), (32,0x70033810006e03081780b0057027808001c007), (34,0x7e830415209904201f40f2041), (58,0x2f00f806a02d010007d03c81a00b0038), (65,0x3f41f40d4064830417c0bd05802b015209903e81e408202d), (70,0x3f41820bc05602a413207d03c812008202d), (100,0xb003f41ac0d506403041700b004c822010a08003e8160090041), (148,0x3b01c00dc06482140c004c), (152,0x1900b8054829011004802080fc05001f), (162,0x7f83f41e20cf0668304160070), (179,0x16007e83201820b004001f40c205802b8154090041), (203,0xb803c00fe07d038813c06002d), (255,0x7e837c1b80d0066830417a09e04902300fa04c), (292,0x1900a204f01fc0fa07b02400e803c01c), (301,0x1cc0da06082fc16c0a704e024810c026), (302,0xbd03e80fc07b03901a809603a), (388,0x7e83581a80c1054826410a07d03c81d4050018), (419,0x5801e00e006a033010007d0308160098020), (459,0x16007803b01c00dc06a032410a08003e81840b0020), (492,0x1fa0e006082f01700b005001f80c0036), (530,0x3fc1fa0d606082f01700b0050025c10a057)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b044380ff42d2a182f0227811d4086e095f0230c04cc02d5044f85e281d6c0eba0fe70a628535208630883041a83de417f6087d05eb821fc209a0c6b084b8458c16620c2503ad82e040cfa04af02e98548a003b038100ff80ae4026a0ac1008a82f140a1a0b4d002280714001a086d041a82f5c01b2081b044380ff42d2a001d04f8810c40676140901a98113c06ea104d098380dfc10520daf04e84113e2902036f080e80e1c15ca0adf00b58274413ba01330222c2d6c0873182f04b3410c613e2050d016382602003b0381015c804d41582011505e281434169a004500e28003410da0b2105eb803641036088701fe85a5415620aeb000e82cc416b6104d02088416c19360437067680e4c054a036f019d825fc32661896800ec2f140a1a0b4d002280714001a0aeb055880e0403fe02b9009a821b4106a0bd7006c8206c110e03fd0b4a8007410fe104d0983862bc1666132f0218825e4139e033b0a6b85022003b0bc5028682d34008a01c5000682bac1562038100ff80ae4026a0ac1008a821b41642083505eb803641036088701fe85a540822105b064d800740862133b021bc5fa412f209cf080e8502208630ab1056082f140a1a0b4d00e2821c419da0251015380a6c2ea6167302358594a003b0aeb05a685a54265e0fab000e84cdc203209e481c0c07fc05720bc5028682d34008a01c50006821b41642083505eb803641036088701fe85a5426820b3305978106c082e0b35000e8125c091e104d01c480e4c10560c2101c0810c415d603fd0558833b41f0e11b709c18097c139a0be909b8410c616420bc504f385204148a119306a982774244609d10c1781aac0b7e0fad0b5a810760ebe14d481c0c20ac10360bc5043e84fbc17f619830b5a82e040ebe04ad07c0407fe0572013505e281434169a004500e28003410da083505eb803641036088701fe85a5403fe134105998106c003a0381082680e24072a087d0305847742cfa0f010bd8407fe026a0ac105e281434169a004500e28003410da083505eb803641036088701fe85a540862041d04038343c08b20451031280c2408320b33043e8413403fe1409017c8260c27d215748218c04d4178a050d05a680114038a000d006c8221c07fa169504f980b0415da0f0101ca80dbc0676033d04bf8109e0a4a15ca820ec04d4178a050d05a680114038a000d0436820d41036088701fe85a54083a140901638260c312e02c1057683fec1f5d041d809a82b04022a0bc5028682d34008a01c5000682c8410361861041a82f5c187600d9044380ff42d2a035300ff821fc0582104d0c5781244269a082905988260c10560a4500c580cec06ea037f0b49838fc1b5e09df05368274c07a30be90468407fe05720135008a82f140a1a0b4d002280714001a086d040d8618417ae00d9044380ff42d2a0d5701c380f44151e0aed057582b9415be167d0a00805ac13be0b5b031a819f4339e0f8900ff815e207a30d5701ca8407407970f0109a640be6178a050d05a680114038a000d041a8206c110e16950a0480b1c130d02b9809a82f140a1a0b4d002280714001a086d041a82f5c01b2081b044385a540f4207a30c6181e442802038109a080be4057202c101cdc4d9c2f1102b9815c827e205f3079103d08280c05f209f281c0c5004169a03fd05998106c003a104d01c980e541e0217f50765827ea05f307a103d1850043186086d041a8221c07fa101d043f80b04315e09fb04c182ac4067614d6815cc2b04022a03fd04f9827c405820aed0558810442e1a178906978085607a60c5e809ac2f140a1a0b4d002280714001a086d006c8206c110e03fd0b4a86354042a07a103d181e44129e0df70c288254c05820ab1009a832741a52060504a540856178a050d05a680114038a18d5050784654001a081b044385a54042a02b90a04837d4127a02d982928566205730bc5028682d34008a01c5041a80ae42162093f05eb8125c1056000d082686354315200d9040d8221c2d2a188901aa800842f82080706b48252c1a1e03930305825241d960df6815cc2f140a1a0b4d002280714001a18a90522821b417ae00d9040d8221c07fa1695023382cc41666093d022c84d040676140904038252c0316035301ba80e24072218f101068253c04ea17bb04a340856178a050d05a680114038a000d0c548291410da0b21041a803641036088701fe85a5412760a65010a8119c1666093d022c84d04021e033b0a048201c1296013300c580d4c06ea038701c4838fc02d618f104158407418d6094e810ac2f140a1a0b4d002280714127618a90006820d417ae081b082684d140572057909a38085205730abb05e281434169a004500e2862a4001a086d006c8206c110e03fd0b4a847140a4a093d019d8502406de013301c3805ac20b6101d04a684fbc1295021585eb820d4169a050d024b8123c178a004500e280034209a093b0c5484d14042a082b05328291410da081b0c3080364110e03fd0b4a815e4231604d902a38150412a60d0f022c82efc06ee094903ff80074067203810c42836c4128a02af89a98251a042b0c2105e281434169a004500e2862a4001a086d041a82f5c187600d9044380ff42d2a075b03a28304c0eba075309b181a6c0af2118b0a6a84afc25a604db02688254c15ca0fe5080e81784129501c5841a82f5c08c2084d05ac814a427260c43034f81d341092057908f88023617ca03c48006c01140a1a083505eb803641036088701fe82f14001a09430a748023415920883009a825340f4615a505fb854f42f32001d0b1582512026b0883056482524067218d5050780114169a050d041a82f5c01b2081b044380ff42d2a0bc5043e82ac4049a0aef0bd4840e407260333000e80dbc052e1341043f80ae4055e12f50248850fc08f202d90a1b824ea011b18a904a182c84169a050d05eb82f14129e134307da81a3c210e18e705fc829b416d20b370599816bc28da05cf0041c368416a5000d80228143417ae081b05e28003429d2008d03a4815740105) (ReplayFast.packedGroup 2 0xfe7043d804cc25e6020c8234c2f140a1a0b4d002280714001a02b900ff8007408620bfb01c0804d415820115043682c8417ae00d9040d8221c07fa1695041482cdc16620b3306d782e0408b20bad0c15811a42e5611df03ae811d4274e04368234c2f140a1a0b4d002280714001a02b900ff800740862087d01c0804d4022a086d059082f5c01b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd044385a54281200d901c08007427da030901fe80d4c06ea038701bf811a4092e039101f58222403fe0bfb043e80ae430c20da10858813640af2075f02f3819f42e16) (ReplayFast.packedGroup 0 0x83617ae0835042f80114038a))))
def a14 : List (Nat × Nat) := [(6,0xfd06082b015209903e81e4090041), (14,0x7e83801820a904c81f40f2041), (65,0x74034019c0b805b82c01520a004c825011808804300a003000e), (70,0xea05f82b815602a), (154,0x7e830415209903e81e408202c), (226,0x1fa0c105c02b41520a004402140fa041), (255,0x7e83c01820a904c81f40f2041), (262,0x1fa0c105c02dc1520a004c825c12808803e81e40dc05702080d4030016), (266,0x2e20e004001fc0ee06102c014007e020), (343,0xfd076036c19a0ac046013809802c), (348,0x8083f41820a904c81f40f2041), (364,0x8003fc1fa0c105c02d415e0a0), (380,0x3f81fa0d606082a413207e03e81e40ae041), (448,0x7e835c1820a904c81f40f2041), (461,0x7803200fa07903881a00b0057028012405a007), (485,0x170078021410007d034014005a006), (488,0xcf06683041600a204c824811c08c), (526,0x4001fa0dd06d030416e0b004e026410a07d), (531,0x7e83d01820b5054826410a034), (536,0x8003f41e20e106082e01520a004402140fe07d03c81a4092041), (539,0x7e83e01ac0cc06402d010c08003c81a00b00500260124070018), (540,0x78838019e0a004602200c002e), (546,0xf1070033c19a0a004402140c002e), (551,0x8003f41da0e1067830416e0b004c82140fa060), (560,0xa002000fe05102080f007002f), (564,0xa004b01fa0c105a02a414a09903f81f40f2041)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x330b39405be2ab60a43090183d6a0177004502b5813dc0a0a056905a482c84001a00d9044380ff42d2a0bc5049a827c41302148104ca82b1406760a4300278341410fe02cd0af280b0c24c2113b04e08279c13a2060d05fc811a4223a02590a67803b429460b350b0885c8c129a17530c7283902008b0b490006803641036088701fe85a54178a004509a081ffc08320b3305978106c082e0b3507d9802ec0636045103d0807cc0862016f0738832fa08a3031b05a48206c178a1341020d810641f66000d006c8221c07fa16950228824d42bca09c10a4080dbc1d3e037d0245c480c13290451818d82d2410360bc509a082cd41446000d006c8221c2d2a07a309f78182c08a211dd07a8857dc090204858c0f8270c1316092b0241c624c0586004f00e2412060c160bf7079a833f208f3181f09018262a06370b49040d82f142682041b020c83ecc082e0b21000680364110e03fd0b4a821b40636131101b780df407120395023c81e8c27de060b08ee83d441f9a17b109c285304188a098d076085fa208f3131101b780e24126a148104fd85004158a0a510682828fc2129031b85a48206c178a1341020d810641f660417059782ccc0ffe000d006c8221c07fa169500f9824d402de02cd065f407ce0f420bdb059082c94164e0bc50cc18182c17f6062903af83d4411a205fd02bc405be17b6093506fb82604228a10270c6a402ee1692081b05e2801142682041b020c83ecc166a0b2f059981ffc001a00d9044385a5410fa031b005d82f6c03e6016f049885754158a0a510166852ac12f9016f857582ac4026a16f900b784c3203e7004505a48206c178a134103ff8106408360b35005d80c6c1562087d07d982cbc16660a23000680364110e03fd0b4a810c41ce2036f01c780e0c07260ced023c83eac2dd2024d057082b6403e60ce9043a82bcc08fa010f0057802a4163e0b0d00f5c5b2c03d616cc823ec25dc2b7e097a8057c043c015d047984988575403a2097c8218c220c17b6113b0234810c41255046985fc840a208630ac50a3f825dc1372084d0174800cc2ccd00bb843e83ecc001a00d9040d8221c07fa16950218811a406de0375043f857e40176092b0235c0b0c138500bb8aa88043c15620b4901fe83a7c2b7a0f87015180a7c015e0381056480b0c02c200bb049340e06126e0381005d833ba08d30ab101fe85a5406fa0393023483e1c2f520ae104e1856fc13bd046985a4824c42bf209bd074f851aa0863087d044380ff410da13110a00804d406de09310464827a42e22133701be80e24158a0a43084a80354308d031b8558821f41692081b05e284d040836041907d982ccc001a00d9044380ff42d2a07a103a681d3c0862039301ca811a406361401009a846dc126209e901d982b140631031b81cb80c6c13790469898880c6c2bf1043183c881e84001a00d9040d8221c07fa169501b780dd410fe13110af180d54070202c3049383a7c1f6d038184e183a7c132d031b8bd480e5c13850045800680364110e03fd0b4a824cc158a004503d081e8c3186056102b681e4413e609f10521827e405860aef00e282ac4296615e904158276c12ca0b670258822040636039501998103a069703af08db40116001a0933006c8206c110e03fd0b4a82f14008a09bf0a74827940672034b01b7821fc058609f305ed82fe419ee06dd0ad38252c0eba09f1008a815e4061217170151833ba06970bc5040d80114137e14e904f28003412660ac5059280dfc0726030904f88569417ee11ef0a9e833f41d0e0419020b82ec40bc6097f0b0f8522c0a82010f0b6185902061303fd0b4a82f1410fa0ab107c385ea419da0a8f0570827cc139e09db05ed82d6c0afe0f17017cc1aac0573181102e140116001a0933056280364110e03fd0b4a82f1410da02cd05288011413e20ab1057581044026a09e509b58587c05720bdb017c84dcc06dd02f981fe80cec0762120904bf40ae612660a51016682b1407fa169504f980714147e18f10106c0e240656036f00ffc0eb4063101c5856280ff41a0a006701d686492026b03fd019c836941d9500458006824cc14a202cd043682b1401b2081b044380ff42d2a0bc5043e84fb413ca033901b780e24072a0d5304e782fcc0c6a067d0022827cc15da195b09f1401160c6a0bf305ad82f6c11061335035584e5c0b8205d30614800761806034a8006c03641036088701fe85a54178a0835028682d34008a01c50006804d4022a02b900ff80e04003a13ed01848083405f2085f0a04810c406de038701bf80e2408d2046b0099804bc12ca15bb04c9411ae13ca086d00b580d3c03360d53043484eec08cf0b5b020ec1aac08e902f985a68143417ae0bc504bf81494083204670679815e4058f04590c0e8134c3055020d80ff8007417f6087d01c08220c05720bc5028682d34008a01c50006821b410361861041a82f5c01b2088701fe85a54041a02c70c4b810740af2052b028e81d7c0eba067d036e81b540f921783017c825ec15be101c820ec2f140a1a0b4d002280714001a081b041a80e04041a02c70c4b82914003a13ed0184807fc17f60135008a821b417ae00d9044380ff42d2a1717020e821fc209a04378a75851b2083b036f01c380e2402d601808106c206c106a004501c081434003a13ed0184807fc17f60883015c804d4022a0bc505a680714001a086d059082f5c01b2088701fe85a5410be140901a980dd4070e03890218808340dc2075d0355815e42e2e016b01a783ebc086e0d53099b4083617ae083505a68143410be081b05e280114038a000d044385a54281200d901c08007427da030901fe80d4c06ea038701bf811a4092e082b00ff8220c1ef20bfb043e80ae416421861044080834165e041705c0812bc2d6a046b0b958174c0cfa0e17020e411ae178a0b9905da811ac29a9020d80ff8007417f6087d01c080ae4008a0b2105a68143417ae081b05e281164100e020d0b568542c305205790235c1d7c0cf9020d85e28206c0a1a0b4d022c8201c0419) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4850247c2fdc2c31048382b582f140c160f5108ee810c42bee04f7000680364110e03fd0b4a8120c126e092b04978249c159211c90ab7824e20907056b05e28182c1ea211dd0218857dc1f9a05630a62813dc0a0a056905118003401b2081b044380ff42d2a048309fa83ecc06de037d01bf807cc109a048e8241c607c1386048304c54123e298a0b2505fb833f41d0e14fb03ad81146299203768218c182c1f9a056b05e283d4423ba05630a62813dc0a0a056905928288c001a00d9044380ff42d2a088309d28660c23fe0bfb06ac83ecc0eb606e1043d819440dba088101bb839c406de03eb01be80dfc0636047900f98213429a5031b84938532c127101f38aad82c84164a016f0c4c82334312e) (ReplayFast.packedGroup 1 0x863056b05e28182c1ea211dd027b8288c001a00d9040d8221c2d2a04310afb8120c10fe))))
def a15 : List (Nat × Nat) := [(6,0x3f41820a904c81f40f2041), (14,0x7e83a81be0ce06583040fa041), (34,0xfd06082e013208503e81e40ac041), (87,0x13405a01f40e804101c00d4064014), (93,0x1fa0e0060826410a07d03c81800ac041), (154,0x3e01c007d03c81a00c205802a8124082038), (183,0x2500b605a02b015006802080e0052007), (226,0x3f41f00f005401f40f207103401600a004101c00a404c008), (245,0x6903100e406402d01580a604c0240114084004), (249,0x25812806602d81680ac054027010a07d0340104070029), (255,0x2e00fd07802000fa07503881a00a0030), (262,0x14907e83e01e008003e81e40e206802c0140070030), (348,0x8003c41d80d006783341880b004782300e004c), (355,0xbf05c02cc14009904a022010a018), (380,0x8003f41e20d006783341880b004782300e004c), (388,0x2c010007e83581920c104c82140fa07903081580aa041), (397,0x2fc0fe05b02a01000790370178082028), (421,0x2c00fd07001f40f207503081600a0041), (448,0xa003c01ae0c1054026411007903b81c00c204802080f0066018), (526,0x3f41e20e1066831011804c), (536,0x7e83841ae0c105c826410a07d03c8180090041), (539,0x3a01ac0d006082fc1700b0054829413208804280a0030007), (552,0x1d80da06803381920bc05802b414009e04e024810a02c), (563,0x3f41e20e1066831010a04c), (564,0x3c41d00d70648310110048), (565,0x1e00c803c81a4090029), (572,0x12806402d81500680240104052004), (574,0x35c1880b404c8138090034), (576,0x4001c20d7064831014009904b82200c0048), (581,0x12807002d81500680300104052007), (583,0x4001d00e106b83241400990428180090018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88103c340086008a000d09b0802ec1036012500c38008411060ac905a480364110e0bc5043e81e8c0c3e0bf70a9e85e641d86092d0bcb824920043087900068036407fa169505e2813dc0ad6021b049380e1407220393001084f3410f6012b043e83f020257093505588089a018f0bc5043e833f2004309270010821e426fe086b051f8063c018e100b0497805240256093901138066621ba092280c3c206c001a00bb0092822ac164a08db027684d842e260045043c82d2407fa169505e2824c40c2e187b09ac8160c0836045708c38086c26fe0807043a80e440422020f00cc832a429f10125845582c9411b604ed0b8982f140672033b04988565c30f500bb800684d84008a00d9044380ff42d2a092b05228062c01760883016082bb431e20389019580dbc075a0d76805dc00340176093503d184d84008a092b00c5829142d2a0937069184e9412620339006280e24306e092d098682d6c307218308062c348c001a093703d1821e401b2088701fe85a54178a021b01b780dd410fe035309bf8458c1272075d0742402ee001a13610022824ac03160a45043c803641036088701fe85a54178a087d055882bac01760ced015180e4c054a0faf084a84c441a4607a1006280cec076215970492856b4241100c5857585a54178a14d701ba824e42812137f090c824920177000d049582bac10fa136100228062c148a00d9040d8221c2d2a092d005d80a941f5e1095043f84c441a461984805dc24b415d60ab105a480ff42d2a0dd30765846dc2812093101d780ecc124a041b099d8161c304a1311049b8556c1e9100458006803641036088701fe85a54008a0505027b802ec10fa0ab1006282494124e010f019d80494125618530a048222423e60355009780e1c072610390697854dc19da158d08db824c4126e12d305f78097c304501258006801140a0a00c5049280cec126600bb0558821f4169200d9044380ff42d2a086d0092824b417e20b5b02bf852440eae15bf0b8c824bc06de0ae101c984b6c1f0e012d89c4824c2024b000d002281414018a0925019d8043c09ee09270499802ec1562087d02b58157c0ad200d9044380ff42d2a0ae70128833b4078e0393019980dbc23e6087f049c80494126e0ac9017080c740782088101ce84b8a024b060d04368206c178a088305fc8361c2c0500c5805d82ac410fa004502b5813dc0a0a056905a482c84164a0a23000680364103603fd0b4a8061c03e60431043f80b0c018a181f09a6856f429220bf90466833dc294617510128833b423b618a88062c124c0676010f021880b0c10fe1695040d80364001a00450282813dc017601f3056282ac410fa056b02b48221c07fa0a4300628262c1386004f089d826e419da02a301c980a6402c211f308a1804ac282609c88062c124c021e04310161821fc2d2a081b006c80034008a0505027b802ec03e601870558821f40ad6056905a480ff42922111d00628277c13960bf90ba8833b419ee029b0a3840316030e0b490218821fc2d2a081b006c80034008a0505027b802ec03e614910ade81834148602c30558821f4164203fd05e28299c018a09d304c68496c17f204690027827341f8e0b3507c3863941c8d00c585338061c2d2a081b006c80034008a0505027b802ec03e60431043f844742b7a060d050d82c94143a04ed05218287c14420493019d8043c05860ac50558821f40ad6056905a482c84164e088701fe82f1404a20ced09fd80a8c0726029f072b8058406ea0297053082974018a02ab05b682fe4132e0381083c847cc0256012d0092802c4141e11a704b484aec105215c5054d84fc42186075b00f140aae14860ac505588299c07fa087d06768395c14ba02a901558094414420a1b050e80b0c10fe0b250593837ac19ee14a30a67857e4132e01f70908804b4024a08750784403161486094f049f82fe4009e00c50a678391a092704310161821fc2d2a081b006c80034008a0505027b802ec03e60187043e815ac0ad203fd0aca825dc312e15b1089d82fe4187a06ad0ade8290c14ce097909fd824f208631695040d80364001a00450282813dc017601f300c382b1410fa0a23044380ff40696043107788625c009e0a43090183414053203af07d9846dc0b0604838570811f208630ac5005d82ac410fa0045027b8158c0a0a0569000680364110e03fd0b4a830e406fa03930676810c41486120300b78363c131a0f27065e410c607fa00bb043e82ac42d2a0887061c80e4c19da037d00068288c008a0505027b8206c01b201f301a582c842fd20bf105ad815fc0eae0431054183e1c25b613890a35410c6158a056302b4801941b1e0829065e862a2069703fd04bb811e40613037d061c407ce158a0ab1043e8221c07fa086d057582944059a041100f983bc4312e004f0901834140532034a80f9c0b3414a20ac501fe8043c06761409061c805841a0a0389009780674147e027880c3c02ec15620045006c8206c110e1695077c8061c137e14090166822242c4d0187840d801141df2033b077b802ec0ad6056302b48003401b2088701fe85a54178a018701b780df40726120301848587c269209e480c3c043c158a0ab1043e80ff410fe02c304f9844ec17f209cf067b833b405361640805dc01140ad6056302b48003401b2081b044380ff42d2a00bb0a628061c1df20ef704998587c0676004f05628290c1a0a02cd0161826fc13e617b305fc81d6c1879018782b5813dc0a0a000d040d8221c2d2a0bc50305847741ea204310436807cc26c209250496824bc124e0a45019d85024030e11f301c484e14306e131109d2824c203e704310436815ac178a060b07a8847740ac614c5027b814140ad2000d006c8206c110e03fd0b4a80b340906088309d28660c17f60fb303ad81b8406de06dd060e80df406fe11c300f98305c109a0b590b9f4120e059a0ac501fe8120c1306134d04cb852d428110483816682944158a13a701fe807140906097104c6812162c560c388241c0b34009e18c50c4b855bc2811) (ReplayFast.packedGroup 2 0x20f8691824dc07fa0935055880934041e1879082c833b4275a09388107c348c126e088701fe80e4c0552036f01ba821fc06a60c5900f9c60541271002180c38206c001a00bb00928011410f200d9044380ff42d2a0ac9044180084126a012b055882bbc049a03c70199840e429ae088509bf824e40a92149d03c882484022a02e301e080c74073a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x45043c82d241642000d006c8206c2d2a0bc509b0802ec10da012500c380084126e0d2303d082fe4041e087d030f83a1c018e075b0a7f81b74272e05b10a7c81a142a01) (ReplayFast.packedGroup 0 0xbb8435854020043))))
def a16 : List (Nat × Nat) := [(16,0x7e830413208503e81e4082028), (34,0x7e830413208503e81e40ac041), (93,0x1fa0ef073037c1ac0c706082180fa041), (98,0xbc03f41c20c104c81f40f2074038015c082028), (99,0x2000fd07083781a00c906082640fa041), (149,0x16007002a00fa07102c0154082028), (150,0x7a03701920a804c82140a8028), (204,0x7f838419e0c6054013805c028), (249,0x14e07883bc15007e030815c050007), (388,0x12907c02000fa079034016006a029), (421,0xf806402d81680a803e81e40d00580240104052004), (577,0x6b83101680990308144090034), (578,0x7c03c010007d03c81c40d005802680d4060029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fd0b4a82f1406720877031283b0c0066087f016680b0c12ee09c3008782f6c0f42113b00b3826e40726029b01ba840ec06ae09c904c5852741ada09428019c21dc06720ab1044380ff4026a03bf07d580dbc12ee003301c98614417a60166802cc013c00420a23006c8221c2d2a1481005284cdc00b2181f0166804d200b3004f0a4080294266e024d019c82ac400420045043c82d2416420b270006803641036088701fe85a54178a00590c4b814140832045901078201c1f0e14d7006380e4c159e121901b782f6c0586134c802cc013c290200a5099b8093406720059001082c84164a000d006c8206c110e1695042f806040ffe0417014f82b9c119a18bb00b740a7e10be00a5099b80ce4009e1481055880084008a0b21059380364110e03fd0b4a83e1c207214d7014f80d5c159e1145013c8527431510181802785204014a1337012680ce415620021002282d24001a00d9040d8221c07fa169505e28083c2072018101ab8116409ee02788107c520416420b250573823342d4e082900b74060607fa0887006c8011410f2004f0a4082ac4014a133704038031c09ee0339002c8008416420b270b4a82f1429ae0fab056780b0c084a0bdb09a6405be290218c3044380ff415060aef097d84d3410fe012585ed844ea018f1481059082c942d2a0279083880d5c20720ae7057782334266a134c8052c013c29020ab100108011410f20b49059082c941036088701fe85a54178a041b043b8029426b206170acd8160c04f2045708c38625c06ae08070b56821d40676112105cc80e4c2d460ced03748338c119900a5820d80164009e1481055880084008a087905a482c8414460b270006803641036088701fe85a54178a18930c0f80b3421060aeb0a0482b3c312e0505037b8131c1a1e024b041481094315211a105ed80c8c079500598027852041562002100228288c001a00d9040d8221c07fa169505e28158c0a4a1897002c853a4303e10830a04401660a4a18970c50800cc0eba052902b2814ac29020ab10c6182b14110e03fd099b80b8400b2134d05fc830f4077e0a8307d540166156203fd044180b0c0595004f801082b14001a081b044380ff42d2a0bc5043e81e8c00b2004f02958158c0ebe0525029484fb41d0e02e10c4b4013e00b20021002780b0c110607a3043e82b14008a0b21059282c9c01b2081b044380ff42d2a0bc50a628029409ee11df09f6809f4266e033901b780fac072a0c450bc782334318a0bf3031a83744159e0133005dc0c042e1500a58a62801640042004f01618220c0f46087d05628011416420b2505118003401b2081b044380ff42d2a0bc5013c8330c06ae039506228233423ba0bf3031a8187c0cfa1893010d854fc31721896802cc0084009e02c3044181e8c10fa0ac5002282d24001a00d9040d8221c07fa169505e284f2c00b200a5005d8187c17ee153d0761826342f2e0970805dc290c0586169505e28262c03160aed080e863c42812099b00d383bd42b3214688052c01640042004f01618221c07fa000d0b4a80114279607a3043e8288c01b2081b05e281d7c0a4a0e8701a5825c428120aed080e401660042004f01618220c0f46087d05628011401b2081b044380ff4178a04f709f680164014a11df03af814940a520e8704bb824f415da0fd28052c206c09ee13ed00108013c0586004505a482c94164e000d006c8221c07fa169505e2802ec06de033907d9802940832099f0025829942b6e177904de402ee00b2002105218013c05860883056282d24164a0b27000680364103603fd01be80e24072a00670032849a4188a0a3f0414825540832099f0c788494a00b304f700108290c009e02c3044181e8c10fa0ac500228003401b2088701fe85a54178a033b0bcb830e41a0a037d01c48012c147e006506c7820a400b211df0a3784c8c12bd005983d182f140ebe05290743863c41285004f83d180084158a00450006803641036088701fe85a54178a004f09a68290c00b213cb04cb813dc27da09e9019c80dbc1a0a037d0025825a423be052502948260c1b1e094e802cc013c0f4600210022821e41692081b043f80b341386061f05fb853dc018d004f83d1821f41692081b05e282f6c274a0bfb002780ce40676033d07d984cdc0a0a0525020c8131c0af20ea70a424013e00420a230022802ec31260bfb043e84e9417b607a3056282d241642000d006c8206c110e03fd0b4a82f14009e1089037080dbc0eba0753035581ab406fa03890a62801941052016f027b8113c29aa11df02bc82e642e560b8105978116409a604cd002c8625c2bea0180802cc51bc05c1004f80108288c008a00bb0c4982fec10fa13a505ed81e8c158a08790006803641036088701fe85a54178a08810092845bc201e116303ad81d7405ea0753033e8531410f60059010d8083c021e02e1018e8262c13720943002780e0633c20ee2818ec0b34281203530a7940b86144618930c0f84cdc313202cd0155c00cc319d020f81078625a04370b4905e281414083218290c154083e2d2a020f02828106428da04c68107c55b412ee02cd0a79401660f460bfb05e2821f40eb6067d043d81d74298a0753017a800841446189305ed82b14008a0b4905908003401b2081b01fe813dc089e14d508ef83a140af20b990b9585c5c17020a61059782cc408b204d302668016412f609550c4b867cc12ed005985118624c00b2181f0c4c80b342eb50059802c80b34137209bb04ae82724031e0add0ab840166158a161b002c4049600420a230c4982b14008a000d006c8206c110e03fd0b4a821fc0d960c1d01b7834142386037d01c483054182e012500b7813dc041e0d8f04a1862a42326146f0108c538c128d020f879f8625c12ee004b08c98061e12aa14e304bd405be2d2a018706c7805bc1e82189680b7c5a542796016f077a83cfa030f18a909e5824fa024b0bdb04268540a01770bfb05ed81e8c10fa087905a482c8410360bc504368187c1d0e00c703ad853fc0dba139702d881a140175) (ReplayFast.packedGroup 3 0x64c262c09ee0167068280dbc0096039304ae82f3c01910167802c8221c07fa000d001085a54008a00a509e58262c09ee0a43002782b1401b2033b019e80ec4075a03af04bb83cfc1052046d00328250c24c600c7814c829f4236d00a585588013c00420ac5006c80ff42d2a0bc5043f80b34058609c305ed81e84227609b9067680a8c014a033b01d8825dc20b60505064d4029607fa004f055885a54004202cd01618270c10fe07a105ed844ec13720ced01c982b9c00b20a43002280364110e14d701ba8272406ae0f7f04c5826ec293a0a670cd28250a00670021002c8290c009e0ac50022821e41692000d006c8206c110e))
def a17 : List (Nat × Nat) := [(25,0x1fa0c8060826410a07d03c81840aa041), (39,0x7e838418209904281f40f2041), (44,0x7e830413208503e81e4082006), (82,0x1fa0c8060826410a07d03c81a40c2041), (93,0x2fc10007f03841b80d005002000fe079038815c07c02f), (99,0x9483800f206102e016008200d), (100,0x7e83e01ac0d50640304150099044021410007d03c81a00c2058024010407003601800a4010007), (146,0x4001fa0f10740334182070), (195,0x8003c41d80b4038013806802e), (264,0x8003c41d80af05601c009c02c), (269,0x37c1820b605a826410a018), (341,0x7c02a010007903401600aa03501800b4052008), (448,0x1900ac05401b009a04801e00e006a03001680a404c008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x983019080eb415da004506bb409d6059a000d001084f4c158a00d901fe85a5406fa038901ca8468400ce082b002782bb4308e18f1062280c542f12195b0434821ac147e13b30b90811d41f320b6f05b482d74194618dd00e0c10d42d65004f89eb8260a009700210006803641036088701fe85a54009600590027824dc19a2139904e182b14059a01c104c1809960612119680e0c277c13860adf083485a540a0a00a30c358070413d1004f8025801640042000d006c8206c110e03fd0b4a82b24018e004f0912831942756092f049584c44031e15970492861ac0146093100e0c4f7c06720d0680c7c0cec295a14088027c012c00b200c7056480084001a00d9040d8221c07fa169501618013c072a032b0a2880dbc0672018b09e980114308e13a904348184c0c6218cb020f80c8203170e6f04bb8028c137900c7857682b8c1375005983d1800841036088704368084c17ee0b148027c221c07fa1695006c80b0c1592031901d680dbc0712037d0cad85e24188a004b03d180084001a0bc50027839bc28160c610476826ec13720943062b83c3c239e063505e9814a42ec60f9904bb827242f6a0b9b060d86152009f02c300108003401b2169509e98365c033a1847018a821a4276611dd07cc8182c25cd004b80108003401b2088701fe85a54126a17210666827ec2bca09dd05628292404260ae304e080714105600450bc785e2431ea0f0f04b382534110209fd05b08152c26b90045852480c8c06560033818a801920043000d006c8221c07fa169505e28011400420ac50027801640066004b044180b0c279609950063827742b820ae304fe85804293a096704a682f3c1e02121901ca8052628a209808063c013c00660059044380ff4001a00210b4a80114009602c309e58265409ee0883056282d24164a0b27006c8206c178a00c70a2880dbc1ad20981019c80cf41a6a088501a9814941e7e18b1026583a9c13ce0da104fe811cc0972136b01bb8545c0f220dc28063c2c94164e037d01ca849a4188a096704e882f3c16ce0b5b01e84012e00660059002780084158a0045044380ff42d2a09fb05ed81e840096087f01668031c21f209c1093082fac24de12bd04b38279c211209fd0532804cc11020f21081d4012e0f4200330010801641486004f056280114001a00d9040d8221c07fa169505e284f2c132a04f700a48341406de004b01be8259c23be052502948060e13020d8f04a64052609ee07a105ed82d24178a033b019e834d4130205250087c3a9c0af100c7802280164009e003304ee8063c2c2209fb03d082f6c0042087905a482c84164e088701fe85a5410fe02cd0930844ec138209e704e885c8c2ba20259036f82204018e09fd013a840cc207500c784fd82f6c0f42087f089d82744059a09c10ae8833dc129a0a5f036f822042ea21723052182b142a6614e1093c8259c0b5e004b043485d040382014908fa400ce00b200210022800cc018e087f01618043c05520183043982b8428f2088100c582f6c0f42110c80c5c008400b20a43008782ac403060ae105628299c1cae0a61043980114055214790440821e42d2a02ad0a3280994072600c70161800cc009e0b490006803641036088701fe82f14132e04f709ac857e4207610390af1822140f2205490a4e842b40f0e094f06d081d1c0e8a19a5059a8091a0307010f01c980084018e02c3043f800cc10da0ab1002c8290c009e004505a48003401b2088701fe85a54178a018305738062c13be08d305f58495c2bf2103b081c8578c110a035703c88265c09ee054908c580a5426d9018b80c182b9c021e039300108031c0586087f0019821b400b20a43002780114169200d9044380ff417b607a1092d82fe419ee06dd03ae8062c13b209490aae853bc3349018b85ed82b9c156203fd0b4a82f142076103901ab8062c1efe098f0107c13dc1d09018b85738290c12a611990cd24060e0306010f01c980084018e02c3043f800cc10da004505a48221c07fa169504e98272c17b6125b095e82734207609d680c1c043c07260021006380b0c10fe00330436801641486004505a482c84164e000d006c8221c07fa169505e282d6c282a0bf102bf8059c0b5e15f904ef821ac0672103b088980dd42bc60969044280d5c1b360f6b04cb8201c030304f70a104043e004200c70161821fc0066086d0558801641486004f002282d2416420b2700068036407fa169505e28416419da010f05ad8505417e2057f03ab816bc10d601670afc8277c0672024d0c3c83e1c22260ce90af1829f414ea0969043d81e4400960f6b06ea8388c19160ddf00c084f1c132d018183c882fc402ce0b490436815fc0b5e0b5b05e2813dc0a92149d04a78045403020b6b02b2838841c4a0e2706eb838ac1bb20ddb06ee838a40e8e075b0b8281e0a0303079105f883c5c052a05cf03c14059e17b607a1085a4043e169209d304e582f6c24b612bd04e68275c0197024d0c3c4031e00660ab100108016414860a1f002782b14008a08790006803641036088701fe85a54178a13cb00638341406de082b0025828dc14760a3f01c380e3c06fa038301c880e4c00ca10590676820a402ce0aef00c0805bc049a17930c3c8062c01960cc904af8275c13960bdb05b3842ca0197024d05e28206c15620ced04148060410da0a2302bf85a9c0ffe041900f78032c161a16cd0087802bc0306105b042d82b342da5018b84c68265c131e1469035581e8429c5018185a48106c26b2124504c6405be1322096304ec849b413d1016781c982d24178a0f87072a829841e760963088982762018f0059044380ff4001a00210b4a801142796003305218013c158a00d9040d82f140672033b019e80ec4075a03af077a853a412fa0525079f8092c1052094909318031c00c900a5814c846da00670021002c8290c009e0045006c8221c07fa16950052800cc03160aeb00ce80326071202a50207400ce00b2088701fe800340042169500228029427960033052182b1410f20b49006c803241379) (ReplayFast.packedGroup 3 0x2a98c788354c2f12195b0434828fc276612e1023a82dc4085d02a3857680b34158a03fd002280c64075a036f01be80e24053f031508d040a560a0a16950912823742e2608ab046d8319427560935049b824ac01460e1d0c358292c15da13110498824cc06720d0703e9409d60096005900108003401b2088701fe85a5404ea13ab049a824dc12560925052581e8c17da0aed098880cec2772036f049880e2402ea1846802cc0084110e0213002c8333204eb0ac5002580084001a088701fe85a5404ea140b04e0825dc13860a4903d182fb4007202c309dc8633c13790275856280084001a00d9044380ff42d2a02cd013a8514406de))
def a18 : List (Nat × Nat) := [(16,0x3f418209904281f40f2041), (25,0x29012806402a00f2071034016009203801800a4010005), (34,0xb8832015007903881a00b004901c00c0052005), (37,0xfd078033818209903e81e40c0041), (39,0x12807802d015008403801a0082038), (44,0x7e832418209903e81e40c0041), (82,0x9483800f206102e01600a0041), (99,0x6703200e2051), (100,0x14907e83e01c008003e81e40d006102c0140082038), (101,0xb0038010007f03e81840ae055), (135,0x2000f406082f01700b705a82c014009904a0220068018), (164,0x5e01f00e005a01f40f20680300160082029), (179,0x3f41e20e80680334182070), (183,0x6a030414c07002a013806c02e), (192,0x7f83d81820b7053026412c036), (193,0x2500e005a02b015006803000e0052008), (197,0x70832018209902a0120068018), (199,0x3f41f00f004001f40f2071034016009e04901c00d4060018), (224,0x31814c09f04c8238110087), (263,0x8003fc1820bc05b82c0140099), (306,0x3e015008003e81e40d005801a80c0052005), (314,0xfd078030416809903e81e40c0041), (330,0x3e01e00c806082d415009904202000fa07903000e0050018), (335,0xa404a01900a803c81c40b004902080a4010005), (337,0x3f41f00f006402a00fa079038816009204101c00a4010005), (340,0xb805802900fd07803841a00c806082f01700a004c82100fa07903881a00b0055028012408a041018009c010004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d08a982e0407720b8d0b9640366019201a10025821f40042000d006c8206c110e03fd0b4a80514281602130099804bc0385013388e883574158a0a8f057382bbc15c20cb506688333c17b607a103558538c1b7e06e1066984e6c110201330b0d4051601920e6f00d082b14009600210006803641036088701fe85a54178a0a11052480594042601450547829d415ce0aef057085fa419a20ccf014b82f6c0f4206ab0a7181b8419a60881078f8318c09ee13090891845642a7d0145844380594042601a1052480514158a004b0558821f40042000d006c8206c2d2a012f00328315c145e0cb30acd85be4196d016580d08292401920ac50025821f4001a00d9044385a5402ca012f00328315c1052003504bb8250c0a0a052505e980a5404b306f700e4c107c098d016580648008418c201a1052482b140096000d006c8206c2d2a0a8f053a82b9c15de0ae104dc8270c13760bdb03d081aac29c60dbf014a81b8412ba09c9098a822041e3e098a80a2c032403420ac50025821f40042000d006c8206c110e03fd0b4a8072415060ae7057782b8404b2016501be80a6428a2036f06b480ce4076203af00b5833a407a6025f050880a5c042609b904e1826ec028a09c8814bc5fa419a20ccf073c8051617b60144812fc502c0642159b09d44096600ca0a330a0584ecc2732021303d081aac23a20d5d0667849a429c60cd280e4c032403420ac50025821f40042000d006c8206c110e03fd0b4a804bc03860a490b1d4070e1cde0ac5055885a54178a140b0109847441aba126909018334c31d60bcf027b83a7c0a8a1861066a80ee4193a091f061f8444418ba0fd509cc404be07fa01c28064c06840096087d00108003401b2088701fe85a5410da13d3016682bac0192019b00ce804bc02c201c381be80a64081d016188e880b3427a60ac508d08019c14660a3f06ae404be2d2a004b057580684059a000d001084f4c10da0887006c821f40192019d00cd81044026a0ac505588206c07fa012f08db80e4c0532122b01b7835a423420067003d80ec41466171100b084c54018700c30c75404be03860a25002582bac10da01a1016685a54001a002109e98221c01b2087d00648066c10d2132900ce81044026a0ac505588206c07fa03af01db8094406de0d0500b080df407261325055a820ac339e11a1003d828cc161a17110b6884c541b6a18eb047a8449c025e1059046f84e6c11e60bcf06b94070e2d2a01a101668012c15d6086d00068008427a60887006c821f40192180905a282894033a019b009a82b141562081b01fe810f4038611b701d780dbc1a0a037d0992820ac2342007b0b5983abc1466171105b482d84262a160b0afd8449c31d501c3816684f4c158a169505e280e4c0532122b0a288468400f60a330b8880c840a0a12d68064c0ff4019101a1802582ac410fa002100068221c07fa169509128319427560a250109824ac30a613d300e1821fc262202c105ed81e84261a130700b88296404a20ced015380a941906175300d080bd42ea2092107c582db416e60bef02948128c260a092f08d4866540952092280e1c0034110e002106328084c1256004b043e80364103603fd0b4a82f14026a0931098a8070c06de0d69019d84dfc2b2e12d680e1c24ac27a6185309d582ac407fa037f01c480e4c072a192100cd833b4236e0a2d0519824b404be03b701d9803140d6e0b5f02df82fd41aee09368062c556c00b3008104904012e0042000d006c8206c110e03fd0b4a82f1400b2004b05ed81e84110601c309d5824d4125613b7052582fec1262033900ba8031406de038906a98066c125a0adf031a81aac2276092f033e84e5c0b9606bf00e2c644c238500c5802c800340386092b001084eac1036004b09db824c402ea0339049a82fec110607a105ed82f1410fe130d09838458c01da0ae5012c81d6c124217530cc180e2c018a093280e1c012c110607a105ed801640042000d006c80ff42d2a0ac500e28502c138209b1048884e9417f609bd019c80a5410fe02b5015f833dc187a116f04a180bd4283a09b9008a800d402f202590b3980f0c06fe01c901e080a5c1d0601c3056e821bc21ed029584de80ce414920ac5044380ff406de038f01be80194283e0829001a828bc1466097704a1861740a4a02ba80e2c012c110607a105ed801640042000d006c8221c07fa169505e284f4c059a01c50b9084e9417f613a9019c80dbc07120d5309d9818d40d56113b033e84e5c183a11c306048644c1806086f013ac172c2d4901c5816680034004213d3002581e8417b600d9040d8221c07fa169505e280714274a0bfb013a814140a4a0579014a80dbc06720cb705a2861ac13ca0d570661827bc0a92151e814ac012c0f420bdb05e285a5401b2000d001084f4c038a13a5013a814141936085f01668016407fa038701c780df4071211a10414800d4145e0a3308ac85724033607f701dc82b9415be016b01d880edc03de09d904e685e2c12910275816682b14110e03fd07d980dbc071e037d08d08315c105200350517828cc12fa093d0c2e814a4197a097880e2c0b340042000d006c8221c07fa1695048c80714130203090b1b4071600420ccd01668003427a6004b05ed8016401b2081b044380ff42d2a0bc5028281494038a036f019c8279c25ae131509ea40716059a037d01c4846841052003505198253403360cbd0c194012e00b200210006803641036088701fe85a5404ea0295002585c8413f609c1052480a8a009703fd04438206c01b2000d00108016404ea029505628217c0a4a0505002585a54178a07a305f684ee4038a0e6f0a05831841386018b052482d8c0586033901b780df4072a00650622800d41372168b04a14071617da0021000680364110e03fd0b4a82f1427a602cd00e28334420d2139904f482d8c0672017501b780df4071211a100cd800d42cfa168b04a740716059a000d001084f4c158a00d9044380ff42d2a0bc5057680714054613a9019c80dbc0712039301ca80aa4308d) (ReplayFast.packedGroup 2 0x17510c8e8250a0043000d05088068401b202c3043f82b1400960ab1043e80084110e03fd0b4a8084c19a20bdb03d082fe4187a113b007680bd42fd20ca30a0e833b4022a003508ec40036034200d90161821fc01920e6f0025821f40042000d044380ff42d2a0bc50a118502c17b607a105fc8084c227600ed08e883574196a0ca3052182b9c27f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x95d008a821340a520d8d03568128c13920f8b0255853340af20145827b8262a022b0a5905628250c022a0133801a80ba40101012f81618270c227609b9052c82b1419ee) (ReplayFast.packedGroup 0 0x596332a))))
def a19 : List (Nat × Nat) := [(6,0x3f418209903e81e4082004), (16,0x3f41920c104c81f40f2041), (37,0x3f418209903e81e40c0041), (44,0x12c05602a00d803c01800a004800c), (97,0x16c08403b80fc04e004), (98,0x12c05602a00d804101e00a004800c), (100,0x3f418209903e81e4092041), (108,0x3f418209903e81e40d0041), (138,0x12c06402b00fa04d0240104052005), (151,0x25810007e83a01a00c805801f40f20690240104052005), (153,0x2580ac03e813407803001680a4018005), (162,0x1900c105c8264090036), (176,0x4a015008604201e40920470228104070029), (178,0xb084b02000fd07883a01c00c806082c014009904601f40f207003081600a004f02681200820290100030010005), (208,0x3f418209903e81e4082028), (225,0x4a01fa0f8070030415009904202000f2068030814009004101c00a4030004), (226,0xf807483981b80cd065032015004c), (228,0x7a03541780b805a8290132034), (300,0x7e83541780b805a8290132034), (303,0x60826410805402400d0030004), (314,0x1de0ea06f836819604a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x120b021d8098c0a820331019180c9c064a09bd075c83d2c214e0081091680ce42aaa12050026801dc076e0f9d00f78517c141d010b800684cc413860943017180b0c158e03f902928141411da11490b4a82f14190a0ea906488270413920aef06968558c2632033304c580edc0216011d02a3815c419d20a9b0138c09c42e710179800684cc4138602c301fc826e42a9e05250282823b42d2a0bc505e981adc16be120d075483244138209c900bc80e540666156304c58098c0ae209bd09a980934338e09ba80bcc270c15de02c30563826e411da0fbd0cb1826ec12ba135302bb402d61062026c803cc012c13720a230630839bc1492000d0b4a82f1412ee00b505e9814a40d6e0b5f0092805e40a1a04f704c5809b4138607a105fa815cc19ee1581003c830e412ba029581be8449a04db03f9056380b0c04c901798006802d4024a052905e9825dc009609b90511831841cde169505e28483420260c9108be8270c13920ac70161830e406fa039508cb83ef42cde09ba8092c2f14023f051107b6402d612ee00ef019d8012c13720943005a8211c0f3e011f0b2380b440586012504e14047e1cde000f0128826f2016b097704a18046c14ae0039007780cec009609b90b4a802d430e21145008f826f2016b094301c1802d4226e02e301d38270c18720bdb03d080b442275011f84bb8250c02360a57055f800e401de033b0025826e414460c610737829242d2a0bc5000080044262a103504c5826fc06ae011f01f580df406fe0383089b8597c016203a1017180e9c13860bdb03d082fd4187a186906c7801bc2dee08410a08802e41eea09c8808fc03bc0676081d01ba835a4138607a501688049200970a23000685a54178a0a5900258047c1cde0c6104a1800d405d201790998825dc067600ef089b8046c2cc6037f005a841ec0002001104de84c54206a098b04df80d5c04a2037501fd84e941381025185e281444219d017980258047c128602e9001a82afc11da0a23063082964001a11490b4a82f14138603f9016182ba42d0a131901ca80ec4076e011b04bb8141404a2017904de82364137e026304c5803741b11026384768003422920505046c826fc2b3e131504e48209c1dad025181918270c15d20035055f8288c18c20e6f052c829241c6e150902108207c107604590766806a60876098a808fc012c14b20a49051185a54178a02cd00b882b94033601a700d480cac023e1689083483344129e0abf001a80ba41b5e1447071a80edc13060421068181414103e083b022c83b34025f043b04cb4047e035201a701c4805c4059a0a5905248288c001a169505e284cc40f42011f049e8328c01de003900e582d141c6a0949000080044262a1035049f84bd420c60d690811824ec0a2211d304a94047e0f420bdb000685a54178a0abf001a836bc023e03ab01d88478c2252006d807f80dba00970a5905248288c001a169505e2814a40096085701748213c00da02cd00b882b941a06019b01d480ebc03fa0389015280cac06de012f007f831ba00db004b042782afc102e082f052c8288c001a0c61003680fe410aa02c30b248577c065a00ff006e84834131609c1098a8663c0153017904de401b614460c610025800d4157e08570417814a417a60a49000685a54178a09c3099881e8418de06ad04bb815cc1d4600ff019d8262c00f200a90428833dc29a20f8b05f78270410a609bb0128801b41392035501368032623ca11208036c1e841d46098b02b984614281e095d0036829ac013300990ced401e6138607a1047680034178a03fb01f68270400f209c88025c14a417a60a23000682f1401920c6104768012c07f207a501fd80fb41386057304e0827240d5a007985fd84e5c0ef60ad1033e4012e0192004b029482f4c1446000d08a485a54178a0299099881e840d5a097702b98140c015202d10161833dc29a20d7507c582dcc17de09c109818128c1376025106768301c181204ab045c8212c19d20aa7055581b2412ba00790131815342e7100a9800682f4c0a520bc503d083a8c131605730ce784cc412ee0039019d831bc01fe0503089481ab414460c6107378296414921695061c80fac06fa038301c580a5400d21127054482b1c281e095d04e482d8429c603550b30826ec2cf603a101d280e8c327e00a8814cc288c01920c6107378012c0a52000d0b4a82f1413860ac7016182ba42c92033101ca80c8c052a07a303cf81e4413820c3904e48094419da09770ab1841ac155e050504c5826fc262a134104de8108406720f24814ac2f4c2fe6050308cb825da039b08ed01ab80d6c06aa09bf04e4810f40c0a02968064c012c0a520bd305248288c001a169505e280b3402e20ae500cd807f4071201cd00d380cac0192133103d0831bc2252057307518140c01fe0d69014a830e406de0cb30472825c42ada17f70ab180d5c06b6043d097c81814130e0297862980f7a052b0ae5051180fe4074e03a909fe85e9c197a01a1801e80596182e16b88064c05c4059a0529051180034178a012f01fc81e9407da00c90a138280a025f02cd029482f4c001a169505e28592419a2012f0bf9815bc13060511061c404be20d20ae5016685a54178a07a303cf81e4413f60c39050180944130615630b7a864440a0a099704f984c54268209e9021080366067201ee8064c2f4c2fe6050308cb8260a00970a490b4a80a94009602cd0038c05c42281004b81998288c009600710b448270a00e3029901c9814a417a60a490511800342d2a0bc5099881e8418de112904bb83a8c0a0600ff001c83f0c131600690a07827220097029d01c9814a417a6000d08a485a54178a0071016880b0c1386133103d081ab4225214d104bb815cc01da0ea307c582704067619cf05b982fbc131603fb01ba8128c137603550255822e4109609c904ae8503c157200218535848ea001b169505e280ff40096087d055880684019200d9043f80b0c001a0a4900108270c17b607a1089d826e414b20ae7067680a6c025e0b7305f7805941375) (ReplayFast.packedGroup 2 0x3b10a90813842e3e11208026c01e4009609b90aa78288c18c2017904a18295c006a010b05e78257417ae000d09988270c05860a490b4a801341392159f04c5864a4225e01cd04de40136339e00790025826e42a9e0a230630805e412860a57001a8042c179e095d05eb80034266209c3017180b0c158e03f90282839bc2d2a0bc50ab180c041316))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17904a180b8c006a0a57016182b1c07f209b90aa7814940a0a0a490b4a82f1402160bcf05eb82574009a05750cc881e8c139209c10ab180c0415de098b098c866840876) (ReplayFast.packedGroup 0 0x7784e083214179e0bd704ae8022c1d71004d8006801e4266209c300258288c18c2))))
def a20 : List (Nat × Nat) := [(6,0x1fa0c104c81f40f2041), (16,0x12e05682ac0dc04f01f00c005e026), (37,0xfd064030413207d03c8134052005), (38,0x5e01fa0f8064030413207d03c8120052005), (54,0x17807c02e410007903a01a00b0029), (56,0xa403200d00580268124010005), (59,0x9403f41900c105c02d40de068030012008003001680ac052005), (60,0x1fa0c806082d013207d03c8120052005), (76,0x129077830417e06e01800bc04c00e), (84,0x1a80c8026812008a005), (90,0x1fa0f805a81f40f207102c00d4052005), (100,0x3e01c008003c81d80e806102f01700b0029), (108,0x15406a01f40f205c02c0154088014), (143,0x3f41f20c10568280132040), (146,0x1fa0f906082b4132040), (151,0x1e009904b821c0e0036), (178,0x1d20b40540294108024), (188,0xfd07c03201820b5056826410e07d03c8130090029), (208,0x3a41680a80528210052005), (212,0x19009904b821c090036), (230,0x3541900c105f827013208703c81dc090037), (296,0x7c835418209904400d402a005), (310,0xf805401f40f207102c00d4052005), (312,0x1900a204f01fc0c205f02d012007401c), (330,0xbc82a00f206801b80bc052008), (331,0x3fc1ec0d806b83541820bf04e0258124056)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f8b4a802d404da097905fa818e4059a0aed056380fe4008a117505248288c142618470c7880c5432420a2d006a816fc06fa008905af80dbc127a03b101d68020200c3004700268288c2d2a0bc500308209c00f2011d808e832ca00f3089f042382bb4158e03f9016680cec01de119700228069c06320fb101da858fa00c3004d057682b1c07f2004701668012c1446000d08a485a54178a007900308098c04ce0bd7040a86184268203b903fe810f425ae0d7904be8273401de0c390a048063c072a0eb304ec83204309502678136802d401ba09708131c01e41446169504128211430c2026d01dc8047625ae097c8030c01e42d2a043f003082094108a0d0f0136825f200c300790b4a8018401fa0815005ac0a9c06fa03890055c0c541b2d00798b4a82d340fee026d047240186087e0ac701fc80b34144616950c308343c0772097d0077809b4031e10a104ec4011e009a02cd00258292414460a110006845242d2a0bc502828149426620079008e8011c2b3e11e10b148098c07f20aed005a80ad416560b45021d8099c12c609cd04f780afc2a9e0eb3019180cac308e03150c22805dc0582186b0165801842efe15210b5983abc16da0b6b05b4816a4233a074d07d64018613ce09ef0b888258c14260a1105eb81f8c00c209d900558631a059709e7019980e542e2203f901668284c1422004501b781f8c075e02c38ce382762058302cd0b4a803f4102a0044815fc003422920a23028281494023a1695003c80134266200470acf8098c016a02b5013382794009a000d08a48288c26620079008e8011c2b3e0263057680fe4178a0505029284784059a169505a28099c12c609ef018083acc06a603e901ca844841dae039f075280f740c4a19cf0c834099e2d2a00790006845241446004d099880474008e159f0131802d40a4a0505037b8107c262a04c7007e82054007a12dd01534098e0a0a02cd0b4a841a419a208fb04f48280c08761315046580fb42f5600fd04f9827ec28020aaf064e4011e023a0079000684cc40a4a0505002680b3414920a2308a485a5404c60cd1047d827a4132e06f7020f8236401ba09f301ab835a407d6037d01c98099c12d211270831820c4008e04c68133c003426620525028282f14179e1185064283aa41406117d04fd8673c2dea026701d180f6a04c7011d003c814940a0a0a230006845242d2a00b5013180ad607720cb705c182e1c0dee04ca8131c5a5400f200b5002682bb4158e03f9008e8003426620525028280b3400960a4908a482f141656026301be80e2407260395018a83c04063203b3015a83214233a0c9103a580afc05820ecd04c882654133608d90b7a8264a0583052508af8117c083e0cbd04e640afe1656050504a48253412a608d90b7a8252a056b0bd305eb80ab61d9a093e8131c5a5400f200b5008e8003426620525028280134059a004b05118098c16fe0b7105e982f5c054e00dd04c882634127e06f7020f800d4098e16bb0154c1ad40b2902a7857682b1c07f202cd01b78011403fd0263859580fe4001a13310292814142292169505e283214233a0ea9064881d2c04c600dd0ab180dc413de08d90aa14098e339e0b450595814940a0a169505e282644131a099504cd8107c11b2154f02658264c17c60ed70aab8343c308202ff059d82d040aae037704c782fa42a8d011d803c8003426620525028280134059a004b05248288c14320a17050885a54178a0175013180fe4158e0aed0c2380e24034e032b0c9483bfc1e02177d018c834c432b60b11016e80474127e0c6304c682f4c16be00f10aa683244007a099b0bbf80c04240a029d8a90855da023b0079002680b3404c603f90576829242d2a01750c2380e241daa00b50563800342662052502828288c2292029d008e81bdc083e1315026580a8e170e03b8814ec14940a0a114905e281084051a0b7703fb84674170e074b026540a361446186104048555204c7004d00ba801e4001a1331029281414059a004b05248288c2d2a0bc50834841e419a209d305078098c31aa0bd30bf984834197a07a504fd850040536003d0c8b8093401ba02a501468265c14f2043b0c314098e1446000d09988334420d2004d00ba80ce400f20505016685a54178a003501318265c2b3e043b05018555407da18430bc6850041daa0ed109f7827ca04c70035052b82afc009a0175003c800342662050501668292414461695006e80a6c190a0bd7013183d8410b1029b819c845f413f61401014cc0dbc071219168131c00d414ae0abf08348141414920a230b4a82f14179e0bd704b482164225e0e3101ab81084268209f2803cc003426620525028280134059a0a490511845242d2a0bc5090d8211c0f3e082707b682ddc179e05750c308219c077219bb003c827a4129e0969001a8022c08760e7b021e8265c13e600dd00bcc0d5c2bcd008b8511831a42aaa14010c21401e6178a082700068486c16ee19bb05e7814141eda1331002680b341492169501fc82bb401160963003c824ea0117004d057680fe4178a082700068486c16ee19bb0546814141eda0847099880b341492169500bc8022c01ba112700228069c1e02019b00f7c05d41291017985e28209c001a121b05bb866ec22920a230282861840772052503cf815d410ce0a8d043081bc42662004d0166829242d2a159f021d85d541d4e0c69030782004023a09e704f78279406021556808ec2bb407f2033900ba8611c03fa032b00f78042e076603188045c2bb407f2093f04c8801e61e02017501a04013600960a49000682f14137200790282814942662154f04e180fe4158e02c300268486c108e079f07b68400c16d60bcf02ba8250c12ba0867052b800d405c6008b090580fa406460325042c801940102098b01b580e942b3e03dd04e44022e11da089d018280c04137609c902a1801de07be0ba1068640136001a007909988270c05860ac701fc8141414460c610025805e412860a57001a80b8c009a037d01bf80e54245e0319090582bbc00ed) (ReplayFast.packedGroup 3 0x153c284418c609570133c2d142a4212d0805ec18e40c0a04f705e28112c2182115d0b1683514230e00bd03a582e240dc609568131c00342d2a0c3907e180fec23ba144f04fe4063e007202cd01be802cc18720fc301d58651c1a750067827b803fc0a1a0061002380134059a004b05248288c1422000d08a485a5412f209830659825f412e20bf5035582f6c0f420b4501588059c0dc20c1d08e18165416d20b5f049e82afc10b2037d00d3835a4033a035508d48261c29ca14188030c011c009a02cd00258292414460a150006845242d2a03f90563801840a1a00ff027b8144404da00b504b8832cc312a08e504be83874031e038900d38558c1abe006704c3854d412a9))
def a21 : List (Nat × Nat) := [(35,0xfd064030416a09903e81e4052005), (38,0xfd064030413207d03c8120052005), (48,0x3f41ae0c806082640fa0790388150052005), (51,0xfd07c035c1900c105c82640fa07902a00d0052005), (59,0x7f83b81a00cf066830417e0ba04e024811c04e), (60,0x7e83e41900b403e81e40e205802480d4052005), (69,0xf907803201700b5050026412c08803401600aa0490168090030005), (85,0x5202500c805401e40e205802480e0052005), (90,0xfd07c03c01900a803e81e40e205802480e0052005), (94,0x2300fd06b835419a0c406082f017209903e81600a804001c00d4066031017009c032005), (133,0x2e00fd07802000fa07103401740a0030), (142,0xd705c02d01400990420150068018), (188,0x5b02a00f206802b80f807003701780a402c008), (199,0x4a41fa0f805a01f40f205802480d4052005), (247,0x1a80ac0248114058005), (305,0x2f00fd07c036019a0c105802640fa07903400d4062029), (307,0x6b82bc13208702380a404e006), (326,0x2e016e0b5051028013208802a806002a005), (332,0x1f00c804001e40e806803081600aa05002480e0010005), (333,0x1f00f007003200fa07903801a00b005502480e0010005), (334,0x4381c80d4066032010806c02e014809c044006), (337,0x59828810c084), (339,0x1ae0b604c821008e03601700a404e005), (340,0x3f41ca0d5068033411804c), (342,0x2500b605602a00d003001600a4048008), (346,0xfd05e02e016a0a204302100a8034), (353,0x2c00e006a033810007f03081700b0054)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b051185a5412f20cb3049e82d14006a000f04c082bac00a200dd007a825c412fa043b0c218200408b1005180268011c0002004b04bc8003c13020aeb01fd800340a220bc507b6824f4006a0a57055f8288c1966082704238000c059a0a490b4a8019406fa01a70c8b825f4007a13150ab680de2007b03b101d68498a001f089b0c524000600060047002680b3400960a49051185a54001e000104bc832cc12fa097f0158803d4007a07a308e780fec10460051098a80ec4075a09710040833e4127a03890996403d601fa00dd005ac4c5412e1003d802380004130203fb0001825fc001e097d0511832cc00960979002680b34001a169505e280144076203ad01d780204127a0bd30294832f4007a00f504b8813dc262a1013040a802d4130500f584c080b3419f2037d01c98418c2dea095508c28261a01030a230659829242d2a0bc5055f8295c006a008104178205c2a7e13150ab640206157e1695093180204102a131d01bf801be2ada0d688028c0fec0002004700268003c12fa02b10511832cc168a000304bf8012c12f202cd0524800342d2a0bc501b780fac06fa037f01c480674033601850516828cc12f60b6305f480044127a0abf0917803fc00de082d05eb81434102a131d073b83aa412e219cf0831825540a9604b504c3821042dcd001185e98329a0003000f00018011c009a02cd00258292414461695019d803bc0072018f00088205400020f7101368591c150a0a8d0544840f4217e01770028803d40a520cbd0b5c8305c02ea07a503d081e4413e609fb0a6b8280a02eb000d0b4a82f141d46113b04cb845f429ea09f2807ac40f415120a850166825341296094f087480fec1ffa14d703d084b4c17ea14e50056c538c13c5005183d18208c17e60f9909dc8252200230039007780cec001e0003002380134059a004b052485a54281203ed07e180fac0706038901ca8004403360fb100bb845141a76142901da80edc074a00510056835ac06bd00ad83d180fb4001a169505e282f6c25a6050302b983a8c04da19cf09cb854c40efa154501ee401462d2a02cd07e180e54072603ed001c803bc06760a4900068014417b607a109698140c054e12fb081e8279c2cda094c8028c35ac002709fb0c3b827ca00231695002680b3428120fc301c18011c031e0039007780cec001e000d05e282a24054e0bd7028680044146214290637831b428010011828680034178a0bd707548673c14461149054782d3426121861002682b7c15d60aed053e80e24007202cd0025829242d2a18310716820dc00221841022c810ec1676001303d1831b427720cdf0295827a41c9e09d88009c2b7c15d60aed04ca827ec13a209dd083181e840d5614e304b34003e008e004d0166829241446169500ba8004c0072000f014d82054281200f507e14004e009a0175019c8000c008e02cd05248288c2d2a0cb304bf8004c130203fb05758645c049a00bd00fe80e24054a00fd006e8448419d20971010084c5403ed001380288288c008e0cb305a280134059a0a49000685a54178a120d049e800d4015a0aeb0411802f4308600dd000984bdc12e100ad802380144001a120d049e800d414ae0abf03d18288c19660b450001825fc009609790026805d4067202cd052485a54178a11cf0056803fc01fa00dd04b8810ec08b200130cac838cc076e1406807fc2afc00ce00648056c2fcc0f460bc5031a819f411ca000d0b4a82f5c0a0607ab0584825ec130e180b0cb24019e06fa008901b780e9c075600808028c288c008e0cb305a28000c12fe004b04bc8013402ea02cd0524800342d2a0bc50286803fc09ee00bd04b8855b413020d69089781e8c17e6063501c4825540cfa196505e782d8412f6184b0a954000e008e004d01668012c14920a230b4a8019c00a200ad00018143401fe029b04bc802f41302060b08ee402f6067203fb057580a62015b0a23003380144008e004d0006845242d2a03b9065982e14171a000f014d820541af1000380268288c00ce005100ba8011c2d2a0b45021e802b4000608150410802f42092060b014d8260415d602c1855785be2053702cd0511800e4217a02a6805ec288c00ce005104108205401fa00030026805d4008e02cd002582924001a169505e2811341976052b0637802d413a60983014d800e4054e17c708ee402b6168a004d05118019c00a20175002380b341492000d0b4a82f1425ae186b09a08004c1976052b0637845f42802019b00fe80e242dd20d3704c04019e001a114905e281444104e060f003081fdc1dd603b88030c2e0c170a04548028c0184008e004d01668292414460a150509800342292169505e28019c017a005100568098c054e098306598625411ca09550809831bc25ae0e1d049e8471414ae0035007e836dc24c6037d01d680e9c06dd02a781668063c232d02638b148404c21d100ad81668284c001a169505e2825f42e2200ad04b1803bc031e00bf855f836da017b114905e282054169a186109a080ee40ffa043d096b835e41ae209e88028c019c00c20047002680b34017a00ef0028402f6001a0bc505e783aa40a960545051185a5413060cb304be825c4130e1013096b80fb4127a0e9b005cc2afc00d3037d042c4014600ce000d05e282f3c1d52054500308011c009a02cd00258292414460a110b4a80cec0072018f08cb801a41b1e0a89081e82ae4015a0605013180e0c0712019d07d880a9c28520051063780afc19a100ad84f48404c1291006780308011c009a02cd0025829241446169505e28143401fe006700c78465c1b1e103d055c802b412c60cb704f482524168a17c48056c1434009a02cd003385a54008e018f08cb82ae40096103d054482a14149204f7007f84f9c00720069019d801841446000d03028098c07d6037b01c180e240726019d07d8864841a761429005680eac076e03a5005e85024054e0051005f802e405821011013b8259a05830a23050882f14230a167b01ed80afc19a2108b066740afe168a12d08153c288c054d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbb703bb8155a0097071f084e4011e0c9a1114801cc295c02e20e3306d7400d6196e047b04b14003e178a050d07548673c22921861022c8343c07721449023f811ec0a560c910a934000e092e0491060b85ada00030a23000685a54178a004b002680b34008e0003000081444104e0f6d001a80cec01de0039003c801441946094504a782d14001e0bdb0894847f4129a11c5039180fec21aa1755069d84bd400cb038301bc40146007200ef019d8211c059a0a49050c8285c14220abf052b8591c02360d8f05188498c06fa008900598069c306202db017380e9c06f2122f00588066c11160b1d05898217415a60adf0735832842d9e03570b69400d6001a0001028882f141eda0827002380134059a) (ReplayFast.packedGroup 0 0x3cc167c0b3a18568028c23ac20fe08ed070e4013617ce))))
def a22 : List (Nat × Nat) := [(0,0x7e832018209903e81e4052005), (1,0x1700b405802b01520a60440210050024), (7,0xfd06082d01600a9053826412c088042010006a018), (8,0x34019a0c1056828011c088), (9,0x16007803801ac08003f81c00b8058), (26,0x1a80a905382100a802e), (28,0x5602100fa04d02480f006002d0120050010005), (30,0x7e82b015007d03a81a007002d0148090018008), (35,0x4001c20d7068033c132060), (37,0x17807a82e41000790340160070035), (38,0x1f60df05f82d815c03e), (40,0x15a4190048), (48,0x1b00b80500264126018), (50,0x9a82000f207603a01a00b0038), (51,0x2520fd07c02b00fa07903a01a00b003801800b404800c), (52,0xbc82a00d003701800b4052005), (55,0x5e01f00d605b02d00fa0790340160070034), (60,0x19c0c8063821c090047), (86,0x8003f81e20ec05781f80e004e), (90,0x6a830416809904380d8068018), (92,0x5e415006801b80b4052005), (94,0x7c03200fa07903401840b005502480e0010005), (95,0x56809402a00d003801780b405200a), (127,0x3f41f00ac05401f40f2074034016007002d0148090018008), (305,0x7e83041700ae0500100062029), (351,0x35c15e0a604c821c08e006), (352,0x1c00d403e81e40c20550280110032014)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x11305730b25829ac32ca05270701827d41bce12eb05058383c1d8e0e530c8c40206296209e0803cc062400f1
def a23 : List (Nat × Nat) := [(60,0x19c0c8063821c09e047), (64,0x19c0c105e81f009c02c), (68,0x32615f429010007f83e01a20c806082f81600ad051028013008703c01600a004f024811008003a01b80c005e02200c8050018008)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 3332 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 3332 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 3332 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 3332 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 3332 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 3332 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 3332 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 3332 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val) < 3332 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val) < 3332 ∧ newAt (outRef (576+i.val)) = (576+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val) < 3332 ∧ newAt (outRef (640+i.val)) = (640+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val) < 3332 ∧ newAt (outRef (704+i.val)) = (704+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val) < 3332 ∧ newAt (outRef (768+i.val)) = (768+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 34, outRef (832+i.val) < 3332 ∧ newAt (outRef (832+i.val)) = (832+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 866) : outRef (i) < 3332 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_7 : i < 448
  · by_cases hp0_3 : i < 192
    · by_cases hp0_1 : i < 64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · by_cases hp1_2 : i < 128
        · have h := routePg1 ⟨i-64,by omega⟩
          rw [show 64+(i-64)=i by omega] at h
          exact h
        · have h := routePg2 ⟨i-128,by omega⟩
          rw [show 128+(i-128)=i by omega] at h
          exact h
    · by_cases hp3_5 : i < 320
      · by_cases hp3_4 : i < 256
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
      · by_cases hp5_6 : i < 384
        · have h := routePg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := routePg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
  · by_cases hp7_10 : i < 640
    · by_cases hp7_8 : i < 512
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases hp8_9 : i < 576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
    · by_cases hp10_12 : i < 768
      · by_cases hp10_11 : i < 704
        · have h := routePg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := routePg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases hp12_13 : i < 832
        · have h := routePg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := routePg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 866 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 866 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 866 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 866 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 866 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 866 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 866 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 866 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 866 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 866 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 866 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 866 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 866 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 866 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 866 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 866 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 866 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 866 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 866 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 866 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 866 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 866 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 866 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 866 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 866 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 866 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 866 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 866 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 866 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 866 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 866 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 866 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 866 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 866 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 866 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 866 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 866 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 866 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 866 → wantedMask (newAt (2432+i.val)) = get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 866 → wantedMask (newAt (2496+i.val)) = get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 866 → wantedMask (newAt (2560+i.val)) = get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 866 → wantedMask (newAt (2624+i.val)) = get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 866 → wantedMask (newAt (2688+i.val)) = get4 s24 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 866 → wantedMask (newAt (2752+i.val)) = get4 s24 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val) < 866 → wantedMask (newAt (2816+i.val)) = get4 s24 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val) < 866 → wantedMask (newAt (2880+i.val)) = get4 s24 (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val) < 866 → wantedMask (newAt (2944+i.val)) = get4 s24 (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 64, newAt (3008+i.val) < 866 → wantedMask (newAt (3008+i.val)) = get4 s24 (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg48 : ∀ i : Fin 64, newAt (3072+i.val) < 866 → wantedMask (newAt (3072+i.val)) = get4 s24 (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg49 : ∀ i : Fin 64, newAt (3136+i.val) < 866 → wantedMask (newAt (3136+i.val)) = get4 s24 (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg50 : ∀ i : Fin 64, newAt (3200+i.val) < 866 → wantedMask (newAt (3200+i.val)) = get4 s24 (3200+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg51 : ∀ i : Fin 64, newAt (3264+i.val) < 866 → wantedMask (newAt (3264+i.val)) = get4 s24 (3264+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg52 : ∀ i : Fin 4, newAt (3328+i.val) < 866 → wantedMask (newAt (3328+i.val)) = get4 s24 (3328+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 3332) : newAt (i) < 866 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_26 : i < 1664
  · by_cases hp0_13 : i < 832
    · by_cases hp0_6 : i < 384
      · by_cases hp0_3 : i < 192
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hp1_2 : i < 128
            · have h := newPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hp3_4 : i < 256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hp4_5 : i < 320
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hp6_9 : i < 576
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hp9_11 : i < 704
          · by_cases hp9_10 : i < 640
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := newPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases hp11_12 : i < 768
            · have h := newPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases hp13_19 : i < 1216
      · by_cases hp13_16 : i < 1024
        · by_cases hp13_14 : i < 896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hp14_15 : i < 960
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
      · by_cases hp19_22 : i < 1408
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases hp20_21 : i < 1344
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := newPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases hp22_24 : i < 1536
          · by_cases hp22_23 : i < 1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases hp24_25 : i < 1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases hp26_39 : i < 2496
    · by_cases hp26_32 : i < 2048
      · by_cases hp26_29 : i < 1856
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases hp27_28 : i < 1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases hp30_31 : i < 1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_35 : i < 2240
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
        · by_cases hp35_37 : i < 2368
          · by_cases hp35_36 : i < 2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
    · by_cases hp39_46 : i < 2944
      · by_cases hp39_42 : i < 2688
        · by_cases hp39_40 : i < 2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases hp42_44 : i < 2816
          · by_cases hp42_43 : i < 2752
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases hp44_45 : i < 2880
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
      · by_cases hp46_49 : i < 3136
        · by_cases hp46_47 : i < 3008
          · have h := newPg46 ⟨i-2944,by omega⟩
            rw [show 2944+(i-2944)=i by omega] at h
            exact h
          · by_cases hp47_48 : i < 3072
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
        · by_cases hp49_51 : i < 3264
          · by_cases hp49_50 : i < 3200
            · have h := newPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := newPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases hp51_52 : i < 3328
            · have h := newPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · have h := newPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 7543
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7543 < 866 := by omega
    have rr := routeEq (i-7543) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7543+(i-7543) by omega]
    change Replay.Sat f (wantedMask (i-7543))
    rw [ne]
    exact good _
