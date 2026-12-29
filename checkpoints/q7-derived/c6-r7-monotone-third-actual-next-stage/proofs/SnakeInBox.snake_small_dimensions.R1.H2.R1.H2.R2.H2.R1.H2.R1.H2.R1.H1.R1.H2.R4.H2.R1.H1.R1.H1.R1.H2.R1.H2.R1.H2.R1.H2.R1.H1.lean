import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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




namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x15a4ecf13c6e380e883a70ea03c80ec8f7d3e2cf7f3e6427a3e10f8209dc2763dd8ecb02840a43b70eda05641583b04ec00554eba3ae41543adcc202dec3040c243390c84a471fc88f323a87e023e892f23d88f123c0259095c25523988e51ff413a04d413020007f81fb812b04a07e6 else 0x4f0db0f324d3e460dd3c269411762a70b742dbd17245c4a992c751282a50b1b449d9602d10b42453d14e2a5995b2d0514d60057ff2c4d124ba62e6c223cf4e22b88972434920247d95ab9aee3b1e987891e5c71d5c817155c3d70eba26e6ab8e86563ccc6571a3c6693e32e69b8e4588) else (if page < 3 then 0xbb8ee9aba36e6eb8f8414105841710a442176241d50a8829f780c296780029577e5df805c5da605b9d97764816d7642ec0ba66e8cb9b6e3d34c8d503520d3e37c16cc379db1037a96c56e94dec6ea15ac65d8ce355dd9626e90ce956a55a8337996f55d95956c58c654fad83e323d3c4 else (if page < 4 then 0x77808be23408bf231494278a9e2988a2f1dbc5af05bb9ae71b9047b575cc7c41ef084b2129db7216484876c485888722131ca62158852f04bb96eb8ba72e4077506aa1aac6d21aede1a1c047007ec46fb7839e0dbc0eee4badee9bb9bee3f75c059916f45a67eadfa818104fa7e89fa0 else 0x36f8db138023dd87c0dfc8f58dfe8f6249192221a68e28cf5864a1908dee48e868ccf186823878e1218f904a4448b2e094824e43d32920a28b222c5824a2c08fb8bbf305cbbd7d10bfa8af4bf97ca4bb97ca0bf88ae1f262eedf35301e3757cd22aa2fda2a87c922a7bc1aee7ba7ae42))) else (if page < 7 then (if page < 6 then 0x9a2949e52815f557c95ee86c15ef58621b3588e1bb57c669458721b896e61b24c3a0c750b945b830542d994145982f65a2515e0b998665ed46ed21d46dd2177d891b697d52127d7d1b44835f5c7d6d1b5483df5e7d76f32bcb6f1fbc62f07bba2ec6baeee9fba4ae73b90cda48770daa else 0xba52e75b9163c768dda1a68b5a238f9e3e9980a79e676a3a766e19ca8e519d38e719d966dd9c99e759d78e819d29d2d8858b998848b5a2e4620e77162a22e0969a2dc628e2dbbd12f33bcbaf20bc66f08bba6ec7ba82e93b9d2e445a021df5ac56845a996985a365f699465e29792698) else (if page < 8 then 0x95da72ba052f5cbd6ef55bd1ef31bc72f0bbbb2eca91a1b856e01b7d6df24959a7a4936f0e699bd6af54bd1af35bc8af1bbc2aeebbafae95b9dae469081ae96b99ad96b89b259119b3a9135a8f905dab1906e416a0f9ab0906a6229d3ef53bd16f34bcbef21bc6af09bbaaec8baf6ea1 else (if page < 9 then 0xa56cf26a56abb431ce9cf27b49ef2888a0a27f8c553128c49a7a0c4f3148c51ab8cc483132ae42364965a63c964a634962ab8a98ba62aadeab747cc21b886da54aabc21c2ab6aacaab11b641dd02c1d0b95d5d0f9589d129595d3095ba72495edd149cbdd26959e81974ca5719c99d36 else 0xb1a2be167c99e5b1dec745f0d7ec5f557c75f2d8bbab0eac9af1eac2ab16bc35c1ec63543d53d544152d5482a8a5902bdfb04abd84d7138b4de536ca9babc1b03d25a496d2e0b032c0bafde9da418109f418907741a92413d9a9973f7a996a654fdca652993af40ea0a578f29a574f27)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x6f4ac3ead51bd5b236b56b0eacadb0f2c8bb2e5afb6d0ac256d2db40acf1b44b0a2b376d1ec7aace6c24b08db49b2aec26b1e1a3e68fda7dac49a8769f2b186a02bf6ac45a84ac56b0f6a0ec76ac52bf269eeb17ac41a85b226b16afd2c72646593f64a991a648191d67cd9ecaf96aec else 0xb5d6d74b572146852215f852aa96873ad0b874ed4c8106043a9e6cf2a771eac7ab5eb77ac9f7d7df1f897e21f877e0de4178fe99f791299eb41e99d75e1dc9a59ddc8a595dc7a591dcda58ecefb3aab7171e1c8a7219c7f71edd437501d487505d497509d47b31db91ad55bd06f66b59) else (if page < 13 then 0xad02b42919ab44917eb3fb52eb41b632d47b52adadb5264028f363f08fe2b21ac9eb20b496b24ac7ab23b622d218ff6b26ac7ed24ac96d96b48eb22b616d20b6123648cce33f8cd233b8cda3b3abe63b2abfe3bdb636d8689da27889e627c8bba2ed8be2ad5ab3acfd8bb22f78bdad73 else (if page < 14 then 0xb0aac2f999a66cb0b2672b0cad51b0c2de397665d3973e5d09846bff9832bfe9852c04b4aebfd96beb7b94b653c94de53394c6588960ad64961ad62962ed679626db7b68a47b91ea47991da4abad764aead7e4a8b562d5ab666d5692c6b61ad72d5b92b6b5eb66adafb66242690a6427 else 0xa096ca3b69edabb79ae049e4e7919e3678e9ea27ac9ec2c92b67e7ab9ebec919ed6c97b6827649d7a75f9dee77fb1fa785b212d92b1f6c4b9c367159c4e7109cee7389cfad6bb5a6de19ceac57b7d667c99de6789aa26ac9ac2c43b116c479ad6c48b586c46b57e63998d263199b6c2d))) else (if page < 18 then (if page < 16 then 0xb34e90da446cd4b35edc8b356cd8b726cdab72edfaa43ecd6a45acd9b72acdbb732dfbb372dcdb7f28e6a3968e2a3cecc8a3d68f9b326cccb706ccfa3eedc3b7de892a246890a29e8a8b2ea8adb2eecbeb6e68b2b2fe832a0ce849a046805a012803a00681ea08ec9ea09a829b292de5 else (if page < 17 then 0xa04ee079e5ae03b7e67209a06dee98feddf977edc79566dbfb6da430b6863d3b64e36eb60e2a6b5ca211b54a18581fad307e76d1a7ba6d0177c2ce6760acd27282cc56c06c996926c8565257f9b17570b554ac1c4e7ac0a497ebebaf36baf3aa6b0128c48df1f5af7fa41e90ba432910 else 0x2fdcbe32f84bda2f30bc92f18bc32ee8bb62e8cba22e84ba02e7cb9e2e74b9c2e6cb992e60b972e58b952e4cb922e40b892e0cb812d74b5b2d18b1f2bfcafd2bf0afa2be4aed2ba0ad52b04ac02ae8ab72ad4ab42ab0aaa2a90aa129b4a5621888512100818a426e0fa3c6e0ea0eae0a)) else (if page < 19 then 0xa960e6c147c505147a57295be56895865608ac62ab7d69f547cfdf2e7cadefb7be9d217479d15744dd117435d0c73fdcf172e5cb672c9b2d693d9c56615979614973748151f547cd1eb46c11943b20c4430f8c3b30e4c3530c0c2d30b0c2b30a8c273094c24303cc0b3010c013000bfc else (if page < 20 then 0x7b61c157039c0b7021c016fbdbee6fa1be3727dbdd6399944634979c5e497f25dcd4df534154952493324e5530740d902a4295003a300e6b9f34e67ae8ce6f3971386272899fa2f07479b38743aa85d6a1d2c73a70e0739aa78e6d1d28731a2ec51c9b20519a96dd69148050f70c850e else 0x1be06e611585d41c3c6f51b886e0092c24818845f5045c11511c045c1168108041810408e0280098425d057c13604bc1140aac17a0a4426e05a4147bf86fe0bf26fc0bed67b79b026be9aee4c692ea3148c26251846210f8079e8479f9e62a39dd68a2568069c69d64953235c85de070))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x96965a1967222c7eda41490361f67c61f16822e0897bda189861df044a3d72849e97276a91aa15b29111443d3b84ed90c9558956043953a137bca4b2920a32336ca3633b4905325a41d6ad0cff32a4cf8339cca33248c7c1cb620a5bcce085b6cdf6378848a11d846518585fb178870c else 0xaceeb31a6c2c53ae26b7fa7ea9f3a7aea7aa9cea6ba782a97aa3ea87a786a65aa3aa85aa0e986a612a72a9a6a67a51451da7ca9eaa79e93ba4e697ea64298ea54691aa672992a61e97fa586959a52a93f5d697599d367474aed2d57f352d4987e61b3f45e3696dddc09d4e5c196f65b8) else (if page < 24 then 0xae56ce5aeaece4b7b2baab38edddb76aba9b38add5b74adceb6c2dacb5a2d1fb47ad45b512d1bb556d54b472d4275b2ce0b37ecdeb376c15b2b2c69b14abf0afbec22b086becb0e2c37b076ba1ae82b9cae6eb86ac26b08ad4ab5aaa1aa84aba6b3da9aaa68aafaabda86eb60ad62b43 else (if page < 25 then 0x7ae4fb1548dc8b408093171d5c3941f103b27599037a1ca106f9497328663ea427988e27fe70fae901626e86a1a4d545868a489fb0a125275f7a6611c2a65382fc044ac312e959e2647417cd6a0f512f4aae4a134e258366e7db0a4241b6344e4beb5aa6067b066beab766bc8b3fedcf else 0x45a63c134397e87105c779f299e10be05c00ddc31bb4b2b72ae9c6783808c5d5f982c164eea2a0c383281e52316539a6c4846a4d08cd47741f0197a4e447ba5a301e8369a25f8088e305e8c7ad6d5e9c51de26fd56b533f38a5ba6a88ea34a8d5c7a14e81da725cd6836ca437724dea1))) else (if page < 29 then (if page < 27 then 0x357968671789dd75bdabd3818c77005c4b612aa6fc9c5a6ec9b72a3cada1b8294ee3a17af0ef5a47260a6c303789e9a6d36b85a309de0054108ea4d944568e0f11a1c10d02e45a0deb87aecc19792a7ef604d61d9fe03cb5168a93a909ad08f699549921c8c65c15075f91ce545e0d7e else (if page < 28 then 0x9b0617987ee60fa3563853455eda78be65facbe64b102005641f9b7e8d59ee07b5649080ed06e81b61a287f0d8210003e96b76b2d86d9c803576555878167a952dce2910e5a968281eb10dc2a5714dc7d0d9864423e0bbe7788d9997b97eb9b65367072c380a9167cfa4a113459fa9de else 0x7b1c9966d51ae060f6071553e4f411265f352899d8882440c8e1830597e99a465fe1db84f48cc485ab1c1114d9a2260c31220c30236b4d6d35b216d9839ed667d213e838a13fa834d4419f86148501c529bd11e2689ab4b7049c9b5bbcf442d9803e16e20024e4dc639b826e59bba17d)) else (if page < 30 then 0x2de1602859a145992a16c7b66bce440d52939de34cacb9c7471467e48d3569a5aca34e369637f93ee32e0f71c469b8da35678a35d8d6977172208b67b269e922b23579a92065997a1a1993d8acacace399a4d66f4e720727c212fba28268d1e45802478cf7299363487b1a3499a49ec8 else (if page < 31 then 0x104e2e537c629464902c781cc4fba8e617b9bde05d4f7eca8a4761fd56842c9ad14a5001a96cf36da3548508d6006e00534291ed37aac40298f97cfafe1913ac68d245835628425e668aece5f46c2dc4272262fd0eec4639e7210585f8d2c7b6cb77649cb6e2cd15e69a415465f481bc else 0x9d1a59296b6596985e594966e59a3934e4a3924e483350c7a31e5bdb6f71d546a81a9f902e8f0bf8afdebf76fdcbf6efd8bf5afd3bf4afcebf36fc7bf1afc2befafb7bed2fb1bebafaabe5af8dbe3044f367d5b594dab6b948d07d917264eaf9abda7a9e42b622937516ea64c7b72bfa)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x7d2a5fbaf3d093238a855a2dcf733f5895ba06e6137b0267338bce2e13344c5017005b0154051013c04d013124e3a4ce990ad463518e40b60b342cc0b3820b07fc0c903100cc87b21eb7759f9b77b9b4d75fdb9a69196bb5aea42f3758dd51d507d49e5676601884e51cac09106ba745 else 0x71aafc171d8021287aa16419c6087ad29dfa694b5854bdd070105a2261329d6752d61f91046cd9f21eca106e00480168798068d316c345b485d03624ddaaba22cdea83c95fdc37360090e4c4448d7eb4aa9007b2752a03a80c6a43819aacbadbcd76a478d6e85eacc681d24547b5c3eb) else (if page < 35 then 0xa8b59ac9516a178bf818159d4b21295021e4d953cb857543a2daa2b32d3cb5100dc8762cb4582a9224df9ee5d4d60522af2c587692cb8aa91f1e5b06782a2872397991b6976e66f5fa196c66277172a490a184df907c0252dad91e011e73105855fd1d340b72db4c5c22a10e97ac1c7e else (if page < 36 then 0x3654c1831e2718504559343b0e3c6da41426dcdc697254b2200d23a550f63a66d70e843158cb96a2a9780199bfd2a25c2a0dc9c6b9474b206a22fd95e1d0cb5955c87a8ae2c32a057c95614ad3a8ee02c501dbe632161b700e826ca4a43546b2d59a28d03dfa5203490becb15572a552 else 0x9bb44e92270d879bc1c9d9f30ba40e743c10e783f60dd5c7321e25d129f9c649484fb008588861a295f318e8e056fe5bfa9435c1c7155c1068cc17d9d68df393b5c1b442dc2da6a506b41b1eb339001370a9d3b244161530f003e81150e469381c2f287e06c93f5c2059ec453946671c))) else (if page < 40 then (if page < 38 then 0x91ae9dd24ba883022ccb3a5cdf67a494d0b7990f67285014f9c7694b236c0af036681710c42b283b9c703ce05c939d21592a5d64e66e4d8ba7447cd34bc3171f4e51f9f3ab987d8c319a7424d4a8816d847a81d8520e93c9b2d36fa919bfb721472372641e33659c6d71a231a0df56dc else (if page < 39 then 0x442103897de68b9948dc75a7976a945cd8f7a1a91b7fc07c8196806411326f13f84fe2387982c700a57d5b4d6d65b526e65b5c143305a1711ec56dd2cccc5866c0221a49022d53203953718d9d93780f641a032a0e500fe194e9555b79e379b0c06732b96c95469ec1374dc9e40068b9 else 0xaeb44fe93ac3ed9dbc1a80dc04369f0c44326bd1f95560d00695898f11cabae96554c26945b9472bd2e85aad6675ab167c26b509841783d665a59339a9a2a95de534097c1356694a4fc42725c60fed9680eb4d9271c9a02569535826fd5a397f45da6c4e4c15ad516b441d6615892312)) else (if page < 41 then 0xc8871ecc6971b5c813225c68b253c88f1c4c86b1dac75f1d6c557211c6fb1ccc4fb1f3c8f3141c7e31f6c65b136ca0f15cc9fb1b9c9cf199c69b13dc8a31e5c61f06ec2cf042c0a302bc33f054c2d30e4c1870ebc2ab07ac2eb0bbc3c3082c23f090c3530c910e03ec54d5c441b71c43 else (if page < 42 then 0xccbf32bcd17346cc532becce730bcc632f8cb13335cb0f341cd0334bccc734ccc972deccef2c6cabf33acc1f2cbcb7f33ccbb32eacc8f2f1cce32d4ccfb2e3cc9f2e8cbcf2a9cacb31ecc6b2d2cb172b5c7871fec60b1f7c62718cc663257c5e31f5c7c3180c9a3264c98b1c6c4c71c8 else 0xcd3b2bccaf732ecc6f2d8ccb7330))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x37c0ee04a0045065c0ba0504105079810f020419803e800905681fd043807a08d019b08d00cf03c81b502b41b003bc23301f40f101c0050068012d0448044082c04d06a40c7045c0fb04a80a408340ea02d8066066400803a400001d40d3088001c005801e072808f087c0fd062c0ca else 0x38814408d0113036015d004401a069406c08a00ff014c1dc02f801702ec0dc073808b05ac12608680c608d001d01c405b012419601301eb08d004e02bc1350320030009023402e0165015021d040c1b9049c00205481c106b00a908a8043088421c03d01be001812b050c17a07d81cd) else (if page < 3 then 0x8d017702e423408d023402f006f01ec23404642340084083009c0f508d023408d023401ac15f08d0234059816708d013e06300fe08201f704e81fc06680d204301d904402340214209069c025071416a038c00508d0001073023405881e908d0234072c1a808d01ff027c1da08d0095 else (if page < 4 then 0x8d0058056c0b508d00a508d023407cc1f1073c19e04e010102c8189074c10b08d0218012c079029c1aa07480e0024c15e05f00d906d80e505a4234087823401440e8076c17b047411b015813f0424087018c03e069016c04681ae08d00b301c8089053820407801d001d805902f41c2 else 0x6ac234015416d02440a20490057048c07708d023408d01e808d012e0540234051414008d01d708d0018058000408d0234077416f05d0020067423408d009408d021b047c1fb07d41e108d023406dc23408d0234053c1b2036802b0628097057004a04f023402600c908d005f04c8219))) else (if page < 7 then (if page < 6 then 0x5b81ef048023401e01c901cc133030c23408d000b08d023408d0234069822b08d00e604f4234045823408d0234038400308d014d08d0156017815908d010002581ed07c006a08d00a805c00bf08d00a1019c23408d01e708d01d1055423408d023408d0154068c23408d0234085c234 else 0x18023406c40a603b423404d8234035c222045414c08d008d08d02340228234031423408d00cd08d023401f012503cc23408d023408d015708d000700dc23404bc23403c01a208d015803081ee08d023408d023408d01e408d019308d0234081423408d023408d011804c00dd08080e4) else (if page < 8 then 0x8d023408d023408d023408d023408d023408d00f904dc23408d023408d023402b0234019012c08d023408d0129089022308d023401a017f072023408d023408d018008d006e078810a078c1d403ac139031023402dc1730358234047023408d013108d006108d023408d023407e020e else (if page < 9 then 0x584234054c23408d023400b423403040de036c23408d023408d023408d023407a823408d007408d008802ac065054423408d021100a023408d0234034404f06d00d005e023408d023408d00b102681ba017023408d023403d803908d023408d023408d023408d023408d023408d0234 else 0x8d023408d0234085818108d014608d0186082823408d023408d023408d023408d014908d0234048414708d023408d023408d023408d01f908d004808d023408d023408d020c044423400f404708d011e00d823408d020008d01bb0718023085023400340d508d02340488171039c234)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x59023408d023408d023408d023408d023408d0206080400c08d023408d023408d023408d023408d023408d023408d023408d004608d0183058c11408d023408d023408d0192028c13b067c23408d023408d00b002b823408d0234084c17d08d023408d023408d023408d023408d0234 else 0x5f818d08d023408d00f808d0234035001f08d023408d023408d002608d023408d019502a823408d02340038234081c02906e017505d814203f01d507001bf0028187010404200b0052062009c05a023408d023408d023408d023406f423406f023408d023408d023401f81f408d0234) else (if page < 13 then 0x8d010608d023408d0234089823402d023408d023408d01fa08d0234077823408d023408d02340300234021823406b423408d023408d023408d0234070c1e508d023408d01d808d005a08d023400c422908d023400c8234089401b006418f041023407c821006cc19108d023408d0172 else (if page < 14 then 0x6bc1ec08d023408d023408d0234064023408d023408d023408d023408d023408c023408d018e084823408c823408d023408d023408c409908d023408d023408d023408d023408d023408d006208d023408d001008d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023400ec02f08d023408d023408d023408d0234083c23404d0090068423408d023408d023408d0080008823408d0234052023408d023408d023408d009208d002a067008208d003308d023408d023408d023408d01d6027409b08d023408d01c7027823408d023408d0234))) else (if page < 18 then (if page < 16 then 0x8d023400e023408d000f08d023400e8234005401408d02340408234077c23400b823408d010808d023408d023408d023408d023408d023408d0234041c013004823408d00a008d023408d005d08d023408d01fe08d023408d0234080c23408d023408d023408d023408d023405e4035 else (if page < 17 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023401000f708d008c08d023408d0182052814b01a408e00fc23408d01c400f007f02100cb03380cc08b422e08bc0ec061418408b0227065021500d006d08d023408d010d else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234)) else (if page < 19 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else (if page < 20 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234) else (if page < 24 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else (if page < 25 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234))) else (if page < 29 then (if page < 27 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else (if page < 28 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234)) else (if page < 30 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else (if page < 31 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234) else (if page < 35 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else (if page < 36 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234))) else (if page < 40 then (if page < 38 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else (if page < 39 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234)) else (if page < 41 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else (if page < 42 then 0x8d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d023408d0234 else 0x8d023408d023408d023408d0234))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4b015806c01e00c005a0240066d01680ac04b2a05501a807402c01580880152908cca00d003801800a404c0240044a015006801800a404c0240044a015006801c00a404c0240044a015006801c00c00520260044a015006801c00c00520240046901880a404f520a7014809f901b80a404f9c06e02f013ee02f013801e9c06e029013e701b80a404fb80a404e007bc052027003ee02f014809ea414a029012c9014806401600a004a02200249014806401a00b004a0220025280d405a025ca03501680975016809400b4a02901280169406a029012e501a80a404ba80a404a005a501680a404b9405a029012da0290128017501680a404bb209902c8066e413203900cc600b0038010006402c014004460130058010006402c01400446013005801c008003201600446013005801c00800320140044c80e40420199901c806402b3203900c805e6404201900bcc806402e0159904b806402f2e05701b805e5c0ae01900bcb80dc032017ae03700c805e5c032017003d700c805c00fb806402e007ae01f00c805f700f806402f3209500c8056540aa015002ca80d402a005aa03500a8016a80d403a0159502a806402b5406a01900aca806402a005aa01900a8016a8074032015,0xe330dcf0da10d3d0d270cc30c5f0bfb0b970b330b050ad60aa90a7b0a4e0a1f09f109c40997096a093b08d708730844081607e907ba078b075d0730070106d306a60679064a061b05b7055304ef048b045c042d03fe03cf03a003710342031302e402b602870259022c01fe01d101a201730144011600e800b9008b005c002e0000) else (0x1f407a035016de81f408203dfa04101e8077e810407a02dfa04101e80d6080f406a02d8103c81040737207901c80a7c80e4052019b902080e4033e408203900cdc8104072029f204101c80a6080e4052019f203901a8067c80e406a029e406a02900cc101c80d403304072035014dc81e4072037b901c80dc033e407203700cdc80e406e029f203901b80a7901b80a4033e408203901bc101c80dc03304072037014dc80e406e035f203901b80d7901b80d4033c80dc06a0299b84be6e1299b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016ee037013805fb80dc066017fc06e03300bdb80fc0720379a84a66a1199a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01c00d40480149902c80e403a01a00cc044012b301d80dc0676603b01a80cf980dc06a033ec06e035019cbc25b2f094cbc2332e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d880bc0560279684a65a1199602b00d803c01800b405400c,0xda10d730d440d160ce80cba0c8c0c5d0c2e0c000bd10ba30b740b460b180aea0abc0a8f0a610a330a0409d509a70978094a091d08ef08c1089308640836080907dc07c607b0074c06e80684062005f205c4059705680552053c04d80474041003ac037d034e032002f302dd02c702b1024d01e90185012100bd0090007a00640000)) else (if page < 3 then (0x52428349097d2425b49094d242334803401600a004902301100114806401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b00500248110011a4092047022d1818c06602b013808e04200363815c08e007c7027811c00f8e057024811eb812408e007ce057024811e7812408e007ce04f024811eb813c092047aa04d02280172815409a045aa049022801728154092045c5026812408b34092045002d5026812408b4109bd0425f41096d042534108cd0010004101f00f007003001050018008002080f807803001050018008002080f807003001050018008002080f0070030010608204082021c104081040638204101c80870410204101ee0810407a021c102080f40638208102080ff0408203f010e082fc08203fbf03f80fc05f7e07f01f80dff80fc06e01ffe03f01b80bff80fc076037bf03f810407ffc08203f00fdf810407e02ffe04101f80be080fc05e01ffe04101f80de080fc06e02f8203f01d80bf0417a04101ecf017804001e80e806802c00e5e81f407a02dbd03e80f406bf407a03500ede80f406a02d,0xcf70ce10ccb0cb50c9f0c890c250bc10b5d0af90a950a670a0309d409a509760948091a08ec08be089008620834080607d807a9077b074d07370721070b06f506df067b061705b3054f052004f104c2049304640435040603d703a80379034a031c02ee02c0029102630234020601d801aa017c014e011f00bb008c005d002f0000) else (if page < 4 then (0xab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016d702b811c02fae05f02b811fb817c0ae047d703b815c0a7550a7d5429b550a4d5428355094d542335403a01700b005502901100295406a01d00b805802a81480895406a01d00b805802a81480295406a01d00b805802a8110029d40aa04500add02a811402bd40ba055022f502a814c02b540a604500af502a814c08b740aa05300af502e81540a7640ae055029d481a407202d01580a60420097302b81540a76c0ae055029d3c2934f0a0d3c26b4f097d3c2334e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801dbc0be04f023ef027812c01f7c09e04b007ef02f813c0973c096047007ef027812c08f7c09e04b023d342934d0a0d3426b4d097d342534d08cd3019806c02e014009a04a02253019805c028013409404400653019806c02e014009a04a00653019806c02e014009a0440066681b409a04bda05d026812e6812c08a00da503280d405a026012c08400ad604f026812ed813c09a04b,0xe240dc00d5c0cf80c940c300c010bd20ba40b750b5f0b490b330b1d0b070af10a8d0a2909c509610933090508d708a9087b084d081f07f107c3075f0731070306ed06d706c106ab0695063105cd0569050504a104730445041703e903bb038d035f03490333031d030702f102db0277021301af014b011c00ee00c0005c002e0000) else (0x16007002000c205e02c01400416007002000c205c02c0140041c208103080878410206102cf081840b2051810308174043c206102e8166040c205f010f081840be059e106f81840bf0207f030817f7c0fe05f027ef81fc0be057fe05f02b807f7c0be057027ff02f815c09ffc0be05b02bef81fc0c205fdf030817c09f840be04f00fff030817c09fbe06102f815ff81840be057c205f02b813ff81840be05be106e81840bbba07d02e8157740ba055026fd02e815409bba07d0308177e81840ba01dfa06102e8137740c205d02afd03081740ab840ba055026fd02e816c0abf20d903c8167c8164092019f206102c806708164092019f206102c8127640b205500cec81e40b2055f205902a8067640b2055024d902a8124033e40b2055024e102c8154033e40c205902ae102c8154093640ae04900cf902c815c093840b205700cf903081640af840b2057024ec81640ae055b205702a8067c81640ae055b205702a8127081640ae055ab8526ae141ab84beae119,0xba50b410add0aae0a7f0a500a2109f209c3099409650936090708d808aa087b084d081f07f007c1079307650736070806da06ac067d064e061f05f105c2059405660537050904db04ad047e0450042203f403c603970368033a030b02dd02af02810253022501f701c9019b016d013f011000e200b4008600580042002c00160000)))) else (if page < 7 then (if page < 6 then (0x4081fc0e206fb703b80e006f035019809c02eb703b80fc06f035019809c02eef037813c05ffc0de04f017ef033813c05ffc0de067027ef035813c05ffc0de06b017ff03781ac09fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813ff81c40de067e206f035813ed80ec03e01b40d406402600b3b40fa06d026fd036813405bda07103680b7b40e206d026f1036813405bda07d03881b7e81c40da02dfa0710368137e81c40da065fa06d03580b7e81b40d604dfa07103681ae040f2071034f481a4092029e903c81a4053e40d2049014f481c40d2029e903881a4093c40d2049014f481e40e2069f207103480a7c81c40d2049d206502480a7c81a40ca029f20690328127881a40ca049d206702480a7c81a40ce029f20690338127881a40ce049b0855ec2155b0853ec214db08526c2141b084dec2135b084bec212db084a6c2119b002000c205e02e01600a0020b0038010006102f01700b0050b003800c205e02e01600a0020,0xbb30b840b200abc0a8d0a5f0a310a0309d509a70979094a091b08ed08be089008620834080607a207730745071606e706b9068a065c062e060005d205a405760547051804e904bb048c045d042f040003d203a403760348031a02ec02be029002620234021e020801f201dc01c601b0019a0184016e01580142012c00c800640000) else (0x179096de42537908cde01f008003c81d80e806802c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40ea059f903c81dc0b3f207903b81a7e410207903bfb81fc0ee037f703f81dc0affc0ee05701bff03b819c06ffc0ee06702bff03b81cc06ffc0ee07302bfb81e40ee037f207702b80dfc81dc0ce037f703f81e40effc0f207701bff03c81dc0afe40ee07301bff03c81dc0e7ea07502a80d7d40fa07502afd03a815406bf40ea06502afa81e40ea055f207502a80d7d40fa07903afd03c81d406bf40f207502afd03c81d40cbf40ea07302af903a81cc06be40ea07302adc42c3710abdc42ab710a7dc429b710a4dc42837109bdc425f71096dc42537108cdc010007103701b00d00500185c01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187882040e2069f104081c40dbe207103681a7c40e206f034f883bc0e206f,0xcb10c9b0c850c6f0c0b0ba70b430adf0a7b0a4c0a1d09ee09bf099009610933090508d708a9087b084c081e07f007c1079307650737070906da06ab067d064f062005f205c3059505670539050b04dd04af04990483046d04570441042b041503ff03e903d303bd03a7034302df027b021701b3014f00eb00bc008d005e002f0000)) else (if page < 8 then (0x4081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe155bf8536fe149bf8506fe137bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03eff03f81bc0bffe07f03d81bff81ec0de05ffe07b03b80fff81ec0ee06fbe85e6fa171be8586fa157be853efa14dbe8526fa141be84d6fa12dbe84a6fa119be03f010007d03d01d00d805cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfa07502e80f7e81d40da05dfd03e81ec07bf40f607502ede81f407c03d81c80d405a01d7f03d81ac0b7f607d03d80efec0fa07b02dfd03d81ac0b7f607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2157bc8556f214fbc8536f2149bc8506f2137bc84d6f212f,0xadb0aac0a7d0a4e0a380a220a0c09f609e009ca09b4099e0988092408c0085c07f8079407650736070806da06ac06960680066a0654063e0628061205fc05e605d005ba05a4054004dc0478041403b003820354032502f7029302650236020701d901aa017c014e012000f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 9 then (0xb5054829410b5a0a90528096b41520a5042da82b41520a5dc05e028013a0940460073601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c028013209604a0063601700a004c8258110018d805c028013209404400636417209900cec8264112019b904c8224033b20b904c82276413209500cec826412e019b904c825c033b20b904c825e6412e08900ccc825c12a019d906b826412fac0b604f025c12408600b6b82dc12e017d705b825c10fae09f04b805f5c13e097043eb826412e017d705b826412fae09904b821edc132097043eb827c132097b704f826412fa80b404e025412408400a6a825410a015b504a821402baa0b504a82175416a09d04ada826412a015d505a826412baa09d04c8256d413a09904ae702b813c08f045021801d8c0a604b023811008700362029012808c04402140090207103081060208103c8186040f2061020c081e40e20618103e81840830207d0388186040fa079020c081f40f20618103e81e40e30104081fc0c30207f03081060208103f81c6040fe071020c081fc0e20618082040fe0798103f81e40830207f03c8186040fe079038c081fc0fa041,0xd980d690d3a0d0b0cdc0c860c300bda0b840b2e0ad80a820a530a2409f509c6099709680939090a08db08ac087d082707f807c9079a076b073c070d06de06af0680065105fb05cc059d056e053f051004e104b20483042d03d703810352032202f302c4029502660237020801d901a9017a014a011b00ec00bc008d005e002f0000) else (0x7b82fc16e0b3bf05b82cc14fee0b905b80dee416e09701bfc83d41720b5c105e82e416b780b805a82c814809401a7a02f01700b50590290069e80bc05c02d416409401a7a02f016a0b20520250069e80bc05c02d414809401a7a82d414a035f505a829412bea0bd05a8257d417a0b5052de82d414a095bd05a82cc12b7a0b50598297c81740b40598288124032f305d82d41677c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177782bc14e08fbf057829c05fde0bf057829fbc17e0af055df82bc1560a7bc05802b41540a404600b3b01780b005682a814802cec05e02c015a0aa04600b3b01780b0056829011802ced056829411bda0bd0568297b417a0ad055f502e81580ab0510228055d40ba05702ac14408a0155782b415602beb05782b4157760af05682afe41d20b9054f402e01600a90530290111700b005482981480880147402e01600a90530290051d00b005482981480880147402e01600a90530220051d00b805802a41480880147482e4152029e605b02b814e0a2043009b9c15e0a7043db82bc14e027b7057829c10fce0a9053821edc1520a7013db82a414e087af054829c10f6e0af054829f901680ac0528288108024e5056829410b6a0ad0528096d415a0a5042da82a414a025,0xf8f0f600f310f020ed30ea40e750e1f0dc90d730d1d0cc70c980c690c3a0c0b0bdc0bad0b7e0b280af90aa30a4d09f709a1094b091c08ed08be088f0860080a07b4075e070806d906aa067b062505cf05a005710542051304bd0467041103bb0365030f02e0028a025b022c01fd01ce019f01700141011200bc008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec15f820bf05d82de020fd06082f7f01800bd05d02d013803cbd05a82b407bfa0bd05a82b7f41820bd01ee082f413a03dfd06082f413b820bd05680f7f41820bd056e082f415a09dc105e82d407bfa0c105e82d70417a0b504ee082f416a0adbd05d82d415b820bd05d80f7f41820bd05de082f41760adc105e82ec16b800b905b02d015009801c7c02e416c0b40540260071f20b904c80e7e41720a904cfc8304172039c105c8264073f20c105c8267041720a901cfc83041720a9c105c82a4133f20b905a80e7e41720b504cdc82d4152099c105c82d4073f20c105c82d7041720b504ce082e416a0a9b905b8264073f20b905b8266e416e0a904ce082e416e039f906082e416f820b905b8267041720b7054e082e416e0b5be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705f82dc06f7e0b705380dfdc17e0b7053df82dc14e097,0xd200cf10cc20c930c640c350c060bd70ba80b790b4a0b1a0ac40a950a660a370a0809d909aa097b094c091d08ee08bf089008610832080307d407a5074f06f906ca069b066c063d060e05df05b005810552052304f404c5049604670438040903da03ab037c034d031e02ef02c0026a021401be0168011200bc008d005e002f0000) else (0x3cc1ae0d5069ed835c1aa0d3ff077837c19fbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e02777037819e0ca063023809dde0df067823fbc19e0c7027f7833c1960c7ef068833c09ffa0ed06e8337701a00cd065031011804cec06803341940c40460133b41ba0cd046ee83341960c5e806c03401920c60620223601a00c90630310110048e8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123a4192089024ec8324112049e906c8324093d20d10648127641a20c9024f4832418a049d7063821c08f920c7043811f9c1920c7043eb832418e047d7064831c10fce0d7064831f3c1920c7043f203501900c50610210089aa0c50428117941aa0c5042e6831410a045d5066831410b920c50428117941920c5042ea832418a045d5064831410bca0d506483175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c10588107041720b1020c041820bd020e082f416204180830417e041c105f82c4083820bf05e8106020ff06082fff817e0ba05b02b813c03eff05f82bc13f7e0b705780fffc1820bf01fff830417e09f,0xeae0e7f0e500e210dcb0d750d1f0cc90c9a0c6b0c3c0c0d0bde0b880b320b030ad40a7e0a2809d2097c092608f708c80899086a083b080c07dd07ae077f0750072106f206c3066d063e060f05e005b105820553052404f504c60497044003ea0393033c02e5028e025e022f01ff01d001a001710142011200bc008d005e002f0000)) else (if page < 13 then (0xfd06e833413bfa0dd06a8277f41c20dd02efe83841ba09de106e83340bbc20dd0668277f41c20dd066f083741aa09dfd07083741abc20dd06a8337f41ba0db066fe83841ba0dbe106e836c19bf40de06e036c1a40ca02d7c03801b20d606a03200b1b20c904c8167e41b20c902cfc8364192099f90708364133c20d90648267e41c20d9064fc83641aa099d906a8324133c20d906a8267e41c20d906af083641aa0c9f906c835c0b3f20d906b8267641ae0c904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064ec835c1aa099f906c835c1abb20d706a8327841b20d706afb03781b00d706903180adbc0d806b834818c09602b7b03781b00d706902580adec0d806b834818c09602b7b03781b00d706302580adec0de06b834818c09602b7b835c12e057f706b831c12fbe0d704b815fdc1be0d704bfb83641ae057fd07a83741abc20dd06c8357701b00d50690310128054f406c03541a40c404a0153d01b80d50690310128054f406e03601aa0c404a0153d41aa09502aee835412a055f506e83540abea0dd06a8257741aa0c504afa83741aa0c5d906a82540abea0d906a8157741b20d502aec835c1aa0d3,0xd940d650d360d070cd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310adb0a850a560a2709f809c9099a096b093c090d08de08af08800851082207f307c4079507660737070806d906aa067b062505cf0579052304cd04770448041903ea03bb038c035d032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000) else (if page < 14 then (0x1da0e506682b7f41da0e5056f883b415a06df107683340dbe20ed06682b7f41e20ed036fe83c41da0adfd07883b419be20ed07582b6020f907883a7e01e00e90730390190068f807803a41cc0e405401a3c01d20e60720320150068f807483981c80c805401a3e41d20c9034fc83a41920a9f107482a40d3e20e906482a7e41e20e9034fc83c41d20a9f907883a4193d20e706482a7d81dc0e8073831814c0668003841bc0dc06c0340141c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20d9030f083641a20618083841b20d1e106e83640c3c20dd06c8346020e106f8186020e106f8347841be0dd030c041c20df06ef0837c1ba0d9fe070037c1b40d6067017bf81c00df06d035813c05efe070037c1b40ce04f017bf81be0da06b033813c05eff06f833c0bffe0df067827ffc1be0d702fff837c1ae09fdf06b833c0bffe0df06b833ffc1be0db067ff837c1b60d7df06d835c19ffe0e106f817ffc1c20df04ff0837c19e09fff070837c19fc20df06b817f841be0d704fff83841be0d7ff070837c1b7c20df06d835f801ba0da06a033013805cfc07003741b40d404e0173f01ba0da06a033013805c,0xe890e5a0e2b0dfc0dcd0d9e0d6f0d400d110ce20cb20c5c0c060bb00b5a0b2b0afc0acd0a9e0a6f0a400a1109e2098c093508df0888083107da07830753072406f406c5069606660636060705d705a8055204fc04a60450042103f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000) else (0x3e41ee0d903cfc83dc1d20b9f907b83a41b30107c83dc1b30107c83dc1d30107c83dc1ebfc0f807b83c81cc0d603b7f03e01ee0f207302d80edf00f707903981ac0b603b7f03dc1e40e606b02d80edee0d705b81dffc1ee0b703bff83dc1ae077ff07b835c16ffe0f7079835fe41ee0b703bfc83dc1ae077f907b835c16ffe0f907b81dffc1f20f705bff83e41ee0d7fc07c03d41e40e406a01d3e01ea0f20720350168074fc07a83c81c80d405a01d3e41ea0b503afc83d41aa075f907a835416bfa0f907a81d7f41f20f505afe83e41ea0d5f5079835416b0007883b81d80e806802c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00384041e20d1038f883a41a20718083c41d20718083c41d20d1f107683a41a30107883b41d3e20ef06881c7c41de0ed058c041fe0f1077ff03c01de0ea07302b80dde00ef075039819c0ae0377f03bc1d40e606702b80ddde0cf05781bffc1de0af037ff83bc19e06fff077833c15ffe0ef07382bffc1de0eb057ff83c41de06fff07883bc15ffe0f1077833fc41de0eb057f883bc1d60cffc07803b41d40e406601b3f01e00ed075039015806cfc07683a81c80cc05601b3f41da0cd036fe83b419a0ad,0xe8a0e5b0e2c0dfd0dcd0d9d0d6d0d170cc10c6b0c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009ba0964090e08df08b008810852082307f407c5076e071806c1066a061305e305b405840554052504f504c604970467041103bb03650336030702d802a9027a024b021c01ed01be018f0160010a00b4005e002f0000)))) else (if page < 18 then (if page < 16 then (0x10107883841830107c83041030107c83841030107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41830107e83e41c30107e83e41e30107f83041030107f83841830107f83c41030107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0f6077037817c07eff06f82fc0fffe0ef06f82fffc1ee0bf03fff83dc1be07fff07b837c17ffe0f707782fffc1ee0ef06fff83ec1ee0bf8083fc1be07f8083fc1de0df8083fc1ee0ef8003f41f40f406e02f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e837417a07dfd07682f40fbfa0ed06e82f7f41ea0dd03efe83d41ba0bdfd07a83b417bfa0f50768376020fd07681f7f41f60ed05efe03ec1e40ea06d02e80f5fc0fb07903a81b40ba03d7f83ec1b607b8003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20d905c81e7e41d20d903cfc83a41b20b98083e41b20798083e41d20798083e41d20b98083e41ea0e9,0xde50db50d850d550d250cf50cc50c950c650c350c050bd50ba50b750b450b150ae50ab50a850a550a2509f509c50995093e08e7089008610832080307d407a507760747071806e806b80688063105da05830554052504f604c704980469043a040a03db0385032f030002a9025201fb01a4014d011e00ef00c00090006000300000) else (if page < 17 then (0x1f903c7dc1edf703b7d41e9f10787c40e1ef0377b41d9ed0367a41d1e90347841c1e103077c1bddd06e7740b9d906c7640b1d706b75c0add506a7540a9d306974c0a5cf06773c09dcd02672c195cb025724191c902471c18dc7023714189c5022704181c10206fc17dbd01e6e4171b901c6dc16db701b6d4069b30596cc065af0176b4159ad0166ac155ab0156a4151a7053694149a50126641319900c65c02d9500a4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d306903301960ca4041fc0fc07c03c01c00808083841820818083c41820818083c41c2081,0x7f107db07c507af07990783076d07570741072b071506ff06e906d306bd06a70691067b0665064f06390623060d05f705e105cb05b5059f05890573055d05470531051b050504ef04d904c304ad04970481046b0455043f0429041303fd03e703d103bb03a5038f03790363034d03370321030b02f502df00e70090006000300000) else (0xd706a82640ae05500ceb833c1320570278067f419a09903e8134033aa0cd04c815409a019ff06482640fe04900cfc83241320790248067c41920990388124033c20c904c8184092019d506482640aa04900ce6832413204d0248067fc18209903f8104033fa0c104c81f4082019fb06082640f604100cfc83041320790208067dc18209903b8104033ea0c104c81d4082019f106082640e204100cf7830413206f0208067b41820990368104033c20c104c8184082019df06082640be04100cee830413205d02080675c18209902b8104033aa0c104c8154082019cf060826409e04100ce6830413204d0208067241820990248104033e20bf04c81c407e019f905e82640f203d00cf082f413206101e8067bc16e09903780dc033c20b704c818406e019c105b826408203700ce082d413204101a80670416609902080cc03301057826410202f00cff82bc13207f0178067e415e09903c80bc033e20af04c81c405e019c1057826408202f00cda82bc13203501780670415a09902080b4033920ab04c8124056019c1055826408202b00cff82a413207f0148067e415209903c80a4033ea0a904c81d4052019f105482640e202900ceb82a413205701480675415209902a80a4033920a904c8124052019c1054826408202900ce0829c13204101380670414a0990208094033c20d704a81840ae015e106482540c204900ae4830412a04902080575c15209502b80a402b008203fe0feff81fbfa0fcfd81ebf20f8,0x111010c7107e10350fec0fa30f5a0f110ec80e7f0e360ded0da40d5b0d120cc90c800c370bee0ba50b5c0b130aca0a810a3809ef09a6095d091408cb0882083907f007a7075e071506cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085006e00580042002c00160000))) else (if page < 19 then (0x28c11716023a3005c600b93005ff83e41c207f03c8187f41f20e103e81e40c3fe0f107081fc0e2061f707883840ee071030fa83c41c20750388187e41ae0d503c815c0abc20d706a81840ae055ff07083240fe061024f883841920710308127e41ae0c903c815c093e20d506481c40aa049e106a83240c2055024f0833419206102681277c19a0c902f8134093f20f106081e40e2041f507883040ea071020ff838418207f0308107f41c20c103e8184083f60e106081ec0c2041f507083040ea061020f883841820710308107c41ba0c10388174083e20d506081c40aa041f106483040e2049020f083241820610248107541920c102a8124083fe0e105e81fc0c203de106082e40c204101cf8838416e07103080dfc41820b7038810406f920c105b8124082037e106082d40c204101ae6832416604d02480cfc41c20a90388184053f20d705481e40ae029e106b82a40c2057014eb835415205702a80a75c1920a902b8124053c20c10548184082029f905482940f2029012ff83e413207f03c8067fc1e209903f81c4033f20f104c81e40e2019f507882640ea07100cfc83b41320790368067fc1c209903f8184033f20e104c81e40c2019f707082640ee06100cfa83841320750308067c41c20990388184033d20e104c81a40c2019f906f82640f205f00cf8837c13207102f8067c41ae099038815c033c20d704c81840ae019ff06a82640fe05500cfc835413207902a8067c41aa0990388154033c20d504c81840aa019,0x113a1125111010fb10e810d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 20 then (0x320186048fe06001f8081f80c003e0103e01800780207803000e0040e00600180081ac0c002b010350180054020660300098040c80600120081860c002060010c081e00b603800db0c16c036c005b010006dfc0b403f00d3c016807001a6182d0069800b402000d3f815c07e0177802b80e002ec305700bb0015c0400177802b00e002cc305600b3001580400167f02a00fc028f005401c0051860a80146002a0080028fe05181fbf80fc023f805181e3c00e0023c3051e1808f00080023ac05180b3c013007000c600260080018fe04981fbf80fc013f004981c3c00e0013c3049c9810f0c0270c027800930206001000274609393011d1804e3009ff022c0fdfc07e005f8022c0e1e0070005e1822e2c0878600b8600bc004581030008000b,0x8fe08dc08ad087e084f082007f107c2079307640735071306f106c206a006710642061305f105c2059305640542051304e404c2049304640435041303e403c203a0037e035c03470332031002ee02bf0290026e024c022a020801f301de01c901b501930171015c01470132011f00fd00db00b900970082006d0058004400220000) else (0x6200f8401fe009f006c7803e780bc01f3c03e00fbc03e00f9e00f003de00f003c68036680b401b3401a005b401a00592029004c900c8026900c80264802400b4802400b900480164802400f1c04e0078e017003ce017003c501280162805400b2805400b2803400b0e00785002c3003c6007860058c00bc58e07c08ddf890c237e8bcf698b27fc0f803f01e3f81e007e0387e03c00f8070f807801e00e1fc0e003f0183c01c00700307f03580fc056f006b01c00ade00d40380153f819c07e0277803380e004efe06601f8099fc0c803f0123c01900700246b03200ac048fe06181fbf80fc043fc06181f3e0186078f006181c3c00e0043e0061818358186056ce061813b3018604c,0x8430830081d080c07fb07e607c507a4078407630743072e070d06ec06cc06ab068a066a06490629060a05e905c805a70587056605450525050504f004db04c704b404a0048d0475045d0445042d041503e603b703880359032a02fb02cc029d026e023f021001e101b2018301540132011000ee00cc00aa00880066004400220000)))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then (0x3981975819738197d816c0a76c0a604bf605f02ddf02e816f881840a3c40a2049c2051024f102881370814409b4409a049e2051027e1028813e8813c093ec07602bf603b019f6033015fe03b019fb01e80eff01e80ef88104063c406202982031014f101880b6080c405b880b4053c406202f82031017e202f014e202f016e1020808708084033040420198403a019c202100fc201f00cdf01f807ef807c02f7407a01ddb02ddd80ee7c03f3a01db601fec03f6c03bd8077e01db804f440a362031a1010d1018d1010e2021a2009c401308026880371006c200da200f,0x6e206ce06ba06a60685066406430622060105e005bf059e057d055c053b051a04f904d804b70497047704560436041503f403d303b2039103710350032f030f02ef02ce02ad028c026c024b022b020a01e901c801b3019e018901740160014d013901260114010200ed00d800c300af009b008800740061004e003a002700140000) else (0xbb04ecf8277401600a00470230111a20b1d1050d882874411362089a1044e88236c411b4208d8d044e8823ec411f4208f8f044c782373c15e08fcf04f823ebc13e08fcf047821ebc11e087cd05682373413a08dad04e8236b411a0858b005e482a411392099044d4826411392089042d4822410b92089043e3825c10f4e097043d2825410b840a2049022810c084c3043d1821e4c10f16087c3042d182164c10b16085f6073019f703980cfd81dc0e7dc0ea073d604b015fb03580afd81ac097bc0d602bf606f035fb03681afb819c04fdc0ce047ee069033e90328117cc0e7ce067e6067d6067,0x7380723070e06c506b0069b06860671065c06470632061d060805f305de05c905b4059f058a056805460524050204e004be049c047a04580443042103ff03dd03bb0399037703550333031102c802b3029e02890274025f024a0235022001ff01de01bd019c017b015a0139011800f700d600b5009400730052003d002800140000)) else (if page < 24 then (0x1e40ea07303901840a2f3061f5828fac187e60ebe7051f3830fcc1cfd60e7e5051f2830fcc1cbd60e5e7072fd837c1b7be0dd06df883841a3e20d1064f08344193e20d1066f0834419ba20cd064f8834419fc20d1067e8833c193a20cf066e1810f4c187960c3c7061e2830efc1760abfb05e82eef41760b3f106082c7c41620a9c105882a7c41620adc105882b6c415a0a9f105882bf041620afb105782b6cc147560a3a7051d2828f841820a1e1050826704142099e1050827f7c17e09fdf04f823efc13e08fdf04f825f7417a09ddd04e8236f413a08ddd04e8256f413a095da05d02781380920456d827eec13fb609d,0x7890740072b0716070106ec06d706c206ad06980683066e06590644062f060d05eb05c905a7058505630541051f04fd04db04b904970482046d04580443042e040c03ea03c803a6038403620340031e02fc02da02b802960281026c02570242022001fe01dc01ba0198017601540132011000ee00cc00aa0088003f002a00150000) else (if page < 25 then (0x7403601aa0cd0648220091520a704200dc04ffe0ee06082c015e0a604700bbf41e20c105e02e0140040f105c02a414c08803480a26412e08401b805e000ff06082e016e0b00500102000c105c02d41600a50500254081f20f105c02a414c0880145402181080289804302100316c08604200db2010c08402470832417009904b0220031d80dc068031018008c02601030c11007802400a0031b00d506082d41400990440062820a304001e40b3e20c905180a2f80fc05e82000fa074036017006bb00d705b82d41320940440063fc1e20ec0740340160070d406603141472805401a007003501800a400b600a304701fc08203fe106f835c17409e04e0248115d80b005182300592c056028c0d803c01a80c005200cdc06c03541a40c405a81536016e0a004c82501100189402a00d003801800bc052007fd07883841b00d506802800c1f20d50518264069e20ed05181b7b81600a3027803f841ba0d505181c40db600a304601c40da04de406a0330190084022009002800c004e806082c01520a60520267b819a0a303680b80597007802000fe071034013c061460a103e81c40dbd00b80518220051fc0e004001fc0ec06e03081780b805801f00825006801c00dc06a03001780b4052008fd051810407e0370166a02d014609c04aec02e01460a004b0220031fa0f106082c014602cb005181b408203d01aff03c01600a3037010407f4608903e810407b700b005182640517e07f02000fe07903701840ae03ebc03e010007d03c81a00b0035014d801c008003c81840bc05000cdc01e00c304001f40f206e02800c3b01a00cd065031015a04cef07582afdc1ce0a7f7074839f9418a0a5ed0728317b41d20e5,0x1377132112e51282122c11d6119a113610c5106f104010110fe20fb30f5d0efa0eb10e4e0e110de20d710d0e0cb80c890c250bdc0b790b3d0acc0a760a2009bc0959091d08ee08b20869082007a4074e070506a1066506290592051404cb048f043903f003a70351031502d9026801f70193012200cc00aa00880066004400220000) else (0xa0030014608003080f0070029b0038010006102f01700b14004001f408203e01c00c005a020fd07c83041460348003e41820be05802640810006082ec1700b00500102000ff07c83a01ae0b804c81e35816c0a304f026412e037e006703200c205e02e01600a004f026812408c03001000380114c06601b00d605c028013c09a00ce004c01840bc05802a814009a03801a8064011c009803081780b805802800e004001900a0023e81bc0dc06d83481950007f83dc1de0c105e02e01600a0d6067031c1472907f83c41de0ae01f00c005e0260075be2c98278138061010dbe2c9827813801e00e7e83e41780b805180d252050018008001c00c0047f83e41820a301b6d030417e0b704e02481156809803a016007803801a809004001900a0022d015007403400f007003501800b405201400446416807401e00e006a02400a6b0218108056ae043021005de008604201c33810c084027700218108060ff06c035c1a40c604b015b801a808003e81840b0055028011006a02000a5501a807d03c81840b00550220052f00f804001e40d005802b810406ffa0cd05e02c015a0a40167c035010007903b01d00d005c02c0154088014b083c010007103601a00a0030cf064829812c088043801af208003081780b805802800835010c08402a66021810804ca981c80d406603201080456808604200d2a80d406001e40b8058022010006a014bf03f810007f03b01c40bc04f01f68033415a0a90500238111c00d404001d00c205c02c01540a00440100053f41f20f107603401920b00387f02fc16c03f017d6021810802c9981c80d406603201080450007e83041700b5058028008203f8003fc1b40c105e02e01600a004e0248115fe0da06082fc1380920457d837c17e09c049022bfc1820bc05c02c0140040a082700b803c010007402800ce806a832418c0a604b022010e0480037e83841820b805a82c0081f00e004001e40ec06803081780b005001c0082e20e004001840b80580280083f41c20d806803040c005dfd07083041700b00568103a01aa0cd0648264110048,0x17cc1768171116a01664160d15b6155214fc143113c013291292124911d811a9112b10df1093104a0ff30fb70f610eca0e330dcf0da00d710d420d130ce40c8e0bf70b860b150abf0a2809c4096e090a08db08ac0855082607a8073706e1064a05e705ab057c052504b4042903d3038a033402d0025301fd0166010200ac00560000)))) else (if page < 29 then (if page < 27 then (0xa001fc0e204101f00f0070020b803c00fe07103601a00a0030fd07c83041700b00568280081b00d505c02801320880428062e20cc06401b00d005c02c014009a0490227e03c019008003e81d00e206802c015409a04901e4001fa0c105c02c015a081010ee030415a0a004e82500396808403a01100780380120050018009fc0fa07b033019008402200f007002400ae406a03301900b404201d008803c01c009002bc41dc0e80708304160070ff07883b81d00e105801c3fc1fa0f107703401600ad0387f83e41e20ee06802c0152070da06082f416a09e049022bf41c20c105f02e015a0a0bf03c41de0df05782000fe07602f00fbfc1e20e106c035c140060c105f828810c08403c81dc0afd00d806b833c19208802454829414408604200d404bc80b4056029410c084f80748320150069cd058028c0fa04101ec6013006102a80e006a0190047c83dc14607f03bc001dc0e806802c0146070bc83f010007d03a01b00b803cbc03fc1ee0d704001e40d005801c7c83d414607d03ad1c084022009002800c004bc83200d00580280124088008ff070837419a0c105f82481150007f83841ae0d006482800c17907802000e206c0340140061f00a804001e40e806802c00e00600290130022520f804001e40e806802c00e2900c803401840aa0500268124011980c803601a00b8058028013409204400600225e0f003881b80d806802800c3a01ae0d50668324110048f9074035419a0c90440122000ff07882e014606102c8067a01b00d5064822010c0840260122000ff07c83a01ae0c905c01e2520f803c81d80d005802a80e006bae0d0064828c11c07103780be000fd07c83d81b00d505c01e2e20a803400e00600290130023f41aa0d0064828c11807103680b63006102c015c0aa03701a80a4033fa0da06082f413c0920455f01f808003e81e40d806102a80f2e01460a004c82580f206102cde01f008003c81a00c205701c00dec014607d03881b7fc1e20c105f02e0140040f1051810407e037ff056828c13e08e0177a02f01700a301a5c01e00a304001b80d0050020d000f206102080f8078029b0038010007d030816009a020,0x18a4184017dc17791716168b15e71583152d14b114281392133c12e61283122011ca117410f610a0103d0fe70f910f480f0c0ec30e5f0e230dcc0d680cf70cbb0c640c000b9d0b390ad50a3e09da096908d2086e081807c2075e06ee068a061905b6055204ee047e040d03b7034602e30272023601e001a4015b011f00bb00640000) else (if page < 28 then (0xff07b83c41d00d005801fc0e1fe0f106b830c09db00c304401840a3f00e906181a6000ff07703741b60d705f01fb3818606102f815e800c004001f40820380168083a01b00c30247f83d81b00d7061817c08fe20ed06181f40dbbe0da06182fc17a09ccf06181f40e206d94030c1820b1038812407003500454c084022009002800c004e806182e01600a604400a2fc0fe06182b810007f03b01c40bc03ed806b830c17e09f02b7403601920c60620123601860b10246f835c18606102ff0837018608c02674030c1700b00520220051d80d006683281880b10267b03601ae0d206301840be04ff906c030c0c2051b003800c205c02c015c0a004f0104a01860a803400e006e02f0044a015006801c00dc05e0290045041f808003e81d00d805c01e6d030c1820bf0578272000f1074034018607f03801bc09fe20e106182f81700b00500103f810007f03b01c40dc05e02080f80780380104001c20de06e03600c17907802000e206e03601a00a170078030c10007f034013c061e20e106f0360182060b803c00fe07103601a00a0041dd06a81840bbc5c1e40ea0730196f00f804001fc0f206802b8124071920c6057829812c08700352019006802c015409a04900452019006802c014009e049003ff83e41820be05802a4140040ff07c830417c0b80580280081f009804001e40d005802b80e006e02000c80229c0ce03b81b80ae050027805c01d2e08700c805fe01c007802c81240335606b01fc0e605e02c015c0aa046b003800fe07103081600ae05001068032418c0c404401e40e2069d505e02e016a0b205200d3e41e20ec07083401600a90387602ec1600ad0520230059260600198080036017009c00d1804c01840ae03801b8064011d00c205c02c01520a6052028812408a8003f41f20f607402d4152078d5064829012808c0440216f00f804001e40d005802a80d40537007802000e206b0340140061840a90510248114089,0x163815d51599155d152e14ca148e142a13fb13a51369132012e41273121c11c6114810ff10b61087104b100f0fb90f630f000ec40e530def0d8b0d270cde0c6d0c0a0b730b290ac50a610a1809b40985094608d5087f081b07b7075406f1065a05e905ba05710500048f042c03d60373031d02b9025501d80174011e00ad00490000) else (0x6c03401860990246c03541860a003c80e406e018bf03f810007f03b01b80ae04f01f5c41f808003e81d00d805c01e4001860c105c02800fa03d01af083701a20c30267f830c1820bf0174001c20d50668280132060a403841a20c303401600ae0500046c030c0f2071034f0832818c0c303f81c40de04e01770836018607903b80df6018609903881465010007f83e01e20c906182c00e004e01c00dc011e20c3030817c0af7902c00e004001900b0050011f00d806181c40d3fe0f706b030c17e04e01bdf81fc08003f81d80dc05e02080dee00ff06181f40c205f02b8143b81a00ca063030c11c04eab03580ec06102c015c09e04900b6c030c0e2069014fc83c41b00d00648318188099a4032018606802c015c0a004f0045801c00c305782000e206102c015c0a0020a082d80ec03e01c00dc04c016e106c03241860990308067801ac08003b01840bc05802b814008c02000b7002000c205c02c014007002000c80580280088c838010006102e01600a0020b003800f206102e01600a00410105801e20e006181840b805802b8140082020f106182bc09d860c105881a7a01860b10247b83bc1ac0c305f80dffc1a00ca063030c11c04eb803fc1bc0c303e81840a004ede067833418608e0276d02bc15a0ab04f027012408aa003000fa04101f00e00600209702b80fe07101b80bc04c00ec3056013401bbc0d0061823809d0006082d41600ad0548280081fe0f107403841600af0385c01e008003881b00d0050014de01f007d03c81d80d005801c7e83681860c105e827a000ff07e83d81e20da06182bc13c07e0204001fe0da06182f01700b00206182b80e20319702b80e204f01f00bc04d860bf04c025c06e019e4066032013c09a04b021008802400a00300129810007703a01860b003801700a004400678830c0fa06d03581330c16a0a905280b2000fd06082f81600ad0500102000fc07703a01860b005601c3c41dc0e806682c015a070ff07e83c41dc0e805802b40e1dc0de067832818c04e,0x170716cb166815f71593152f14f314b7146013ef13b3134312fa12be121911dd1179113d10e7107610120fbc0f4b0f0f0eac0e3b0db00d4c0cf60c5f0bc80b640af30a680a390a0a09db0992093c08d8088f082c07c80764073506f90695063f05db0577052e04a3043f041003b9037002da024f020601ca0166010200ac00490000))) else (if page < 30 then (0x1860a803c80e40337007801fc0fa071036014005fdc0cf066832818c0af04f813bb819e0cd065031811c04ec906181f40e206dee070832818c0c3057813be01e00e106c030c091860ae054029f9815c0a8053828810c02f014ff83b816e0b005782a411c02e9402a00e204901c00a4049bc0d806182dc132056da061830417e0b704e7f83e41820b805b82c01400408003dc1820b805b82c014e0a00207f83e41d00e106c02e016e078f906c030c16e09902b5c01e00c304001fc0fa071034014006170078030c10007f03e81c40da0680187f83601860b704c815ae208003081780b80580280082000d806182800fe06002f815e000f106e03601860990307f836018609602b4a015006801c00d405a0290044001fe0fd070837c1860b00500270081fe0fd07883a01600af05681c2c20f804001e40ec07402c00e37c1ac0c305b026412e037f606f0360186056f606f03601a40c6061815bf41e20c306082e014004001a7e83c41820b805a8280081ac0c305f825c06e016f106c030c132048f8074830c1320899b03a01860b805b02c014c08803b00f8070037017805b601860bf04f815bc41de0c303f81bfc41b80c30568132000f107703a01860b003e81b7f818606102f813fc41d20c303e81c40db0007c83a01b00d505c01f40ea0358003fc1c20df06d030c1820b805802b414009cbd81c80d40660320108045e20c303f81c40df700b005201e00e006182000fe07903681a00c204d0187e830c1820bd01676037018604cbc83c01c00c804001c40d006102e016009e049c306082f407a02cfd81fc0fbae0c306082fc13807f03881bff016808003e81d00d805c01e00e006a02400a5000fe07d038818408203701adc01e00d806181fc0d8050014f4030c1700b004400dc050027dc06181f40e206dff07c83601860ba04e02640adb00cd0618264091fe0d8061827c132056de06181fc0e206fe106c030c132048,0x15fd15c1155d14fa14a41468141213c9139a133712d4127d123411eb1188111710b4106b0fed0f6f0f260ec20e5e0e070dcb0d670ce90c860c220bcc0b900b3a0ad70a810a3809fc09c0090e08d20896085a07f607ba077107000668061105d5052304e704b8042003e403c1035e02c7026301ff019c016000fd00c10078003c0000) else (if page < 31 then (0x17c0a403f01900c304001f40e807103401700b005702800f0011860b403e81d40ab30086042010404386054f606182f81700b705702a012c036a481400600200070030011fa0f106e030c0994a06501bc0b404c0258108015b40bd05d02d415a09e049022bfc1e20e1061813a000fd07a83c41d00d005e82c00e1b80d0066832818808f0265f01f808003e81d00c204d01e00b7f81f80fb06182ebf41c80c105e82d014a086042788370186061028ff03841be0db06182000ec05702480f805f4f02800c004000e0060022000fd06d030c1820be05c02c014009ee006180840338605601b007802e0060026182b8082031b0038018608002e01600a0020ff06182dc13e056f106f030c11c04ea0030c15c08003f810407803801045816e09901b0078030017009001a8a04201100480140060027883241700a905300a3c41860a90247403401860880244a01860b7057829c0d00380180022000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e707283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca01b3d017e0bc05c02dc16a0a704a00d3c41b00d0064830c1530007f83d81ea0c105c02dc16a0b0050025806dd00d80680324186099a0030010007f02080f005e020bf03f810007f03d01d80bc02ff106f030c0fe06f017fc83c41700a90530264051f80f1076830c0db860b40540297c418607903881a7d01860b805482500fa04101eff83c41820b704c8103fc1e20c105c02dc140040d806182dc13206102f815a500c305401a00700300120023c4186019004ec030c16e09903f81e40efe20e106181c40de04eff077038419e0ca063013bf018008003e81e40d805c02080d4060020f90788360186048c305682940f203900cfb03041700b705782a412c036fd070830c16e07902000e40337807c02000fa079034016006a019ca063030c0e206f030817c0ae04e017e182f816e0b005481fc0e206fc305b82a414e02ef406082e016a0ad05482500691606b82dc0ac03600f005c024006,0x177516a9166d1631161c15ac1555151914b51452141613a5134f12de12a2123f12031179112210a41075101f0ff00f8c0f500f140ea30e320ddb0d920d630d270cb60abe0a4e0a05096d092408c0085c081307bd07810752071606b3066a061405be055a052b04d5048c043603ac0370032702c4026101f00173011000d400710000) else (0x3a183c80e5c0c1d40e607201a80cc064e8471707503980d4066e8470307503900d4064e8071707501aba11c0c1cc0e40330193a01c0c1c8064e2c6ed0720192f416fc144022bcc5bd051008ae8169c144022b9c5a5051008ade169c13c01eb7859304e0072d315f413801ccec64b0610300084040c9a0c206001080819d0c960c202164e31282e8075930c460ba01d6ee36283680b5dac1fc07eed4743ddc6c7dd86c5d8c69fd8869dd3c677d38675cec64fce864dc98625c94623c445fbc405f9c205e9bf05d1b9c5a7b4857d98449b93445f8bc437ed871fb20cf76219dda40880045801c007f03c81840ae0500105c01e007f03881a00a0041017ff83f41c20db06802800c1fe0f106082f01700af0504001fe0e106e033c140060c305c02d415a0a604400a3f01e00e106181778418607d03881b7fc1860c105f829f0c16c0ae053f403341860880247e03801ba0d406601737416809c04a82100aa035ec06082d41600ad05482300594c06601b00b8055028013409200cd006181f40e206df90740384186048f907083241860a9,0xc7e0c590c000bb40b680b360aea0ab80a860a540a2209f009be098c095a092808dc089d086b0839080707d507b0079807800768075007380720070806f006d806c006a8069006780660064806300618060005e805d005b905a2058b05670503049f044903f3039c0346030a02ce02920263022701de0188012500b40078003c0000))))) else (if page < 37 then (if page < 34 then (if page < 33 then (0x3fc1f20e10618164093d20c303881a70c16c0a8053e0828c13202897042006002ff808604201f3f810c08403f538210050027a9053821004f32097042005e020c104081e7c41d2069990448123f41da06da581c80d406603201080454703901a80cc064021008aa605a01d00780380120054ac0b403a00f007002400ab7810804401200500180096d021008802400a00300129604201100480140060024f4084022009002800c004998108044012005001800927021008802400a00300124a04201100480140060024641d407a03701b00d604a0154a41c807403601a00ca0440125841c807403601a00ca0440124f01780a003e018008003e01600700300116104f017807c02000f805801d7f04f017807c02000f805801d0805002200c004802000a0038018008002dc40a00300100038018008b0814006002000700300117902800c004000e0060022c2086023009802c00e004001e32086023009802c00e004001e92084022009002800c00400165a084022009002800c0040016aa084022009002800c00400161b10341a005086840b0680142060f841940c6025011a050f8419404a8183e3063011be21db831017c04401f7c03b70620113e01db82f807ddb0e34170038e386ca0b001871836305800c22f10d41b805ccf06260a0010674311050008312169825812801600a6202d304a00526183d80ed30c1e8074b28092045021810801200500180095f012408a009002ac915a4124012ad008a04200280095a0114086005001bb51d041e4072,0x1186113d110e10df10b01081105210230ff40fc50f960f660f440f220f000ea90e520dfb0da40d4d0cf60c9f0c480bf10b9a0b430adf0a7b0a17098d092908c5083b07e4078d073606d2066e060a05a60542051004de04920460042e03e303b203810350031f02ee02bc028b025a020f01de01b90194012100e200b0007100320000) else (0x3041780b805b82c015e0a00206222f3c001820bc05b82c0140040a4032010806802c012808802400a0030013601ae0c105b8264110018dd06a833417409e04e0248115820b705802bc1520a404400a29c0ce03701780a004f0230037601aa0cd0648318110048c9061028812408a044ed03401820ba05802b413a09204702281117807c02000fe079034016006e019ee06082ec1600af056823805dfe0f00618180083e40ee07203501900ae04201100480140060025c41f008003c81d00d005801c5e01f008003c81a00b005502080d7a01c20c90618264111fe0f9078030c083a00c304701c40de02fd006182300c205da7033818606e030815c0a00460074001fa0f9074035417009903c7c83a018609902452019005802b814009e0490220023c01d40e406803341940c406182b011806c0267e03c01d40e406803341940c405602300d804c8003f41f40f406e02ec16a07cd006182300f804ca0030010004101e00dc060020c305482940fa04101ed301fa0e106e81b00a004d0220033fc1c20c3058813a3009802c01540820350100064011fa0ec05a82c015a0a904600b3501860b404e0256ac0d603981600ae05502300dc02df20cd0618220091860ad054029404bfe0fd06181bc09c04cb003fc1f20e006182000b805001070830c0e206d0264601f20c305c82600ae0380100022900c806181a00b00550268023fc1f20e1061815bf41c20dd06182e813dfa0e106e82e813c0920455501a805f02e01600ae0550238110029fe0f00618304083fa0d00618230099b80c30448132000ff07e837419a0c105c02d41600a0049022bf41b80c30568133f41a80c306082f412b0007f83041780b805b82c01416007f837018608003081600a004e0260083f41c80c105e829410c084cc04001bc0d806102e01600a004f026811c088020ff077038418604eff07e83841ba0c306082fff41d80e106181330c16207d02efc830c1620489402a00d004101b80bc052008,0x168e162b161315bc153214dc1479141613b2135c13131289121811b5117910e3107f100e0fc50f890f400f040e930e2f0df30d820ceb0c540bf00bb40b500b070a960a5a09e90986094a08d9089d0861081807a7076b06fa0696065a061105bb053d050104c5049603fe03c203790315028a02340190015400fe00c2009300640000)) else (if page < 35 then (0x3841be0cf05d027012408a8c03041720a904302100ae05501bfe83841b00d006683040c1c20dd06682e813c09c049022b841be07f02f815a580ac03901b00d406602100f005a029011004801800a0035c01e007f03c81c40d004f0185501a807402e01600aa04401a8066680b403c81d00aa03c01a809003379043015c08c02600c8038010007ec06082d41600ad05202300597c07e02000fa079036017006a02dee070835c19e0c9047013ae00f004001f40e206802800b6f00f803e81e40e206802a80e00337807c01f40f207603881a00b0055bc03e010007d03c81a00aa03700cde01f008003c81a00ae03700ce3019809c048023810804401200500180091804c01600aa035014806402d7807c01e40ec06802a80d40332c05601c40d803c01a80b405200cfd07083741820bf0578248115c20da06c035c1a00c105e82e415a0920450183e018408604201e2880d504281900a8048022810af00f803c81d80d005802a80e006b7807c01fc0fa079034015c0ab1804c015c0aa03701a80663009802c015c06e03500c8052f00f804001e40d005501a8066f00f804001f40f206802a80a40335406a01f40e805b02c015c0aa014ed470307303900cdfc0f807b83c81cc0b603f80df841ba0cd06082fc16e09c049022bf41c20c105a82c0152040fc07c03901a80bc05c02dc16a0a404a01e40699c0bf057023c1140860076082f416807d01e80d35816c09e04b824810c05701bf4238b83a81cc0660278134097da8e8471707903a81cc066ed474107901ae000fd06082dc1600ad0500103841be0d706082f416a0920454a015006801c00dc060029003fd03901a80cc06402d010807a035011007802400abe03f010007f03e81d00e206b02e530198084036017009c04401200500180097807c02000fa0790340154070019f606082f816e0b5053025806dfc0fa07b03901980c804201100480140060027f03c01de0ea07303380fe0719402a00d003001680a404c005b803c010007f03881a00a002f8c02600b003800c80580293008402200e004802000c805802800c0040016f00f804001fc0f206802b80e00336f0afa09e04e00780393605b01fc0ec03801b80bc0520169702b80e204f01f00dc05e029d806b833c1920c40440123f41820be05c02c0140040,0x1a2619d0195f190918a6186a17ab174716d6166515f41591152014ca146613f51384131312af122511c1115d10ec10890ff20fb60f520ee10e7d0e260dc20d5e0ced0c7c0c3d0bda0b6a0b140a7d0a2709de097b091508bc088a082607c3075f06bc064b05c1055004ed045703f40390032c02d5023e01cd0181011000ac00560000) else (if page < 36 then (0x16007002000fa07903081540a0020e806803241880880308164033b1cb7c59305d8270039fe0f1074033c182070a603f41c20dd03e01c40aa04d02480b7e01e008003f81e40ec07103401600a0038017f802b815007f03c81c40a003701780a777164c1840a2021008afc0fe04001fc0f406e02b80fa500a803400d406002900c8016fc0fe03f81f40ec06e02f00fbf41f20c105c02b4140040f9070830416e0af0205501a807d02e01600aa04401a8067100c80540240114084022009002800c0048003e41d00d805c01fc0ee057a603841ba0cc064831410c084038814005b0007c83d01b00b803f81dc0af7e07f02000fe07103381780ae03e9602f414a07d02680c005a024ddc57d061028813c09c02d010807402200f007311169c14409e011007b77188c18405a02100eb5c1920b7057822010f5a011400a0030012000fd07083601ae0d006082c015e09204501800812805401a006e02f0148066000dd06d03041700af05002481140409402a00f206801800a404c0190044001820b805b82bc1400408003841b00d706782800c15406e83500f207402a813408803500ce2106d03081800ba02d010808003ad8c677fc07c03901a80bc05c02d414809403e8154069f00f004001f40f207603881a00a003501680a7e01e008003c81d00e206c034015c0a00380184001fa0c105f02dc16a0a00207e83841ba0c105f82dc1380920455f01f808003f81f40e606c02e0156500a803400d405a02900cfa02f016e0b505202500697e07f02000fe076038817806e02ff807802000fa07903881a00aa05001c00b4033fa0da05e82e816a09e049022bb01b80d0066832410a04ca603300e205c028013408802dec06e03541a00c906002300980409602b00fa06c01800b404801dfe05701f80e206f027f203781a80c8047021008802400a0030012ac0d603b01780b0057027806400f880ad0548250118088042c6013005802a80e003a0190045f01f808003f81f40e805b02a80f2fc0fe04001fc0fa07603700ec05f7903e815405a01d00cde415006801c00d405a0290046803241600ad050023810b6c0a803f81d80d003801b80bc0520160045702a00fe06e03400e006e03001780a401c008f804c01e40ec06802b815406e03500cd3819c07f02f014009e046017c001fa0e106d83601ae060,0x1a7d1a0c19a9195d1914189617ff1782173616d2166e160a15b4156b14fa1470140c1381131d12ac124811ae1162111610cd108e0fe90f920f140ea30e4c0df50d770d040cec0c550bbe0b270ac30a5309e2098b093508c4082d07ca0774071006a0063c05f3056a04f904a3043f03ce035d031302af025901cf013800bb00570000) else (0x1fa0f107403841600ad0385680a4046019009804501a00b004901c00dc0620190054d816c07f03c8104070037013005ac00e003f81e40c2058028013c041fe0f107603a01820b005781c2000fd07c83441820b50204001fe0f9074035c18209903c7903041740b6059828813209202080678019008003401840b0057028013c0920200047c83c41d20c802c014009204601c00c00520260045802900e006402000de06803081600a004f02480800112805b82bc14e06801c00c00520089402dc15e0a7034010406002900c8022000c105f02d41600a002046013007902c015406a01900b7c03c01d20c805401a2680b403c81d00aa03c01a80b4052019c105f02dc16a0ad0500102000e106e036c19e0a003053821006e027d604301d80bc05802b812404c016007002000fac0ce03b01b80bc05802b813c09202100b4b815c06e01d80cc06002f015003a000ff07883a01a00b0037813c05ffe0f1074038416c0b005701d809e03e01c00dc06002f013005801d7007801f40e206e0340087e41c20d806803041520a004902280c00408003841b00d006082e01600a004902280c0040ff070836019e0c10500182000da06082f416a0b0050025c12408a0204001fe0c105b82a4140040ff07e83d81c20de06e83041600a004902280fc040aa83e010007903b01d00b0038ad012805402280d003801800b405200a004001bf01ea0f2072035017a0a503a7803200fa07103701a00b00490230087e41c20de06803041400990304001b40c105c02c014009e04a8248114040b803c00fe079038813c06002980037c1ba0c105c02c014009204501038419e0b004c8238118088e806082e01520a404400a3c41920b80548290110028f907883601920c404401232716541740a204f02700454806401a00b0050024805400b4806401a00b0057028012400f7003f81f40e206e034014006002de405401f40d8068032813409203801a80c0053dc0db068033c18c08e0274a015006801a80c00520260044a015006801b80d405e0290045680450124014009c9859505d028813c022ff07e83841be0d006082f412408a0304001fa0e106f833c1820b80580248114040a90448063f41c20cd06202b40990007c83841b80d004c8182000da06082f015e0a004e0248114040b803c010007f03881b009e030ad008a01480280130007083601aa0cd0500182000f107703b01d0070,0x1b551aff1a4b19da1969190618af184b17ce1737169315e1157014f2149b143713ee1370131a12c3129411fd1173110210910fb90f620ed80e400dea0d5f0d080c640c000b660b030a860a230998093408b60860080a07b4075e070506a1063d05cc053504df047b041703d8038c030f02840262021901c2014400e000a1004a0000)))) else (if page < 40 then (if page < 38 then (0x4001fe0f607703801ac0ce05f02780fc05ec2051026412408a044f08324132094044015c06e0178003f41e80ec06e02ec0f92e05701c80dc066032010807c03001780b404c0220090028009930b260db051027004401ed706782dc14c08e044021ff41e20ee06802c00f2069024eb832418e0c20510248114084f807001fc0f2071030815c0700290107c03a01c00d6068032418c0980440160091de0bf05b029c1440860135922be83601700a004b02200313405a01e40aa03c01c00d4048005e060f0038688310148094042eb02d812e092047805bc015a0a905281c00091902200d4052014006002000b820be05c02c014008103f81e6900f907482a40b005002481180113006102c013c07003000c805001c00c0047e03e81c00de06d83501a40cf065031811c05c02d013bf41f20c105c02d41600a00206702b80dc05e028013c08c03e01800bc04d980bd052823411400c9401e409203701780a4049fe0f106d833c18c08e0277f83e41820a9052826406e02900cd000fa06102080f80780380184001f20e806c02e00ee05701bd801c008003081600ae04f01070832417009904b0250111ba0d405a025412408400a50018007f038810407003701800823005702a80e006e02000c8050011a80bd0528254124014ff07883841b00cf0500182000fd07c83a01b00b505481e3fc1e40f107783901840a2b805802a414808803c81a40931803c815c0700370100064028008d806082e013209604a0222000ff07083601a00ba04f024811a08a0307f83f41f609e04e02481159804c018de01f008003f81f40f205802b8154053920af053025810e0470037f83c41820b005782b411a07002000bb541920c20520288128092046022810b0007883b01600af055823c0e1fa0f106082c015a0a404600b3a01840b805b82c015e0a9052028812408a8003c41c20d806082e01600a004902280c0040ff07e830417c0bc0580280081a407203501980c805a02b014c0840220097c83841820bc05c02c0081ae0c6053026411c088043801af20e004001f40f206102a8140041fe0f106082e015e0a00207e83c41820b80568280081ec0de06b834814e08702b460130079030815406a0190045801c007d03c81840aa031,0x198718fc18b3185017f9172d16d4167e161b15b8153b14b1145b13f51384135f132312da1291122d11ca115910cf101e0fbb0f310ee80e910e3b0dcb0d670d030c9f0c490bf30b820b110ac80a720a0e09b8095508e4088e080307ad078b070d06b7063a05bd055904f6046c03d4037102e70291022e01bd0167011100bb00570000) else (if page < 39 then (0x12e07f83c41de0a3043021007c03701800a7e41920b8051822010c0840147c03601700920450218108071034e802a412408a04302100fe071037f682b410c08403881b6c00ff06f833c10c08404001600a0020b803fc1de0cf04001c40d00500187c03d01800bc05a82a014809804a00e0069fe0fd07083781a00cd0500182c00e004001fc0c205c0278083e41d00cf06482d814609e04b824810c0840245b02781300970490218109d80b4051025410c08402a81337416809504201540292e05700ec06e03001780b404c00ee406a033019008403300500180091805a026010c08403c81840aa0088003c41d00cf05802bc0e1d00b805802a414408801a00b8058028e805c02c015e0a9051022006802c0146501ec0e406603201380960420116182d813003901afc03c01800810308102020f807802040c34c07883b415a05c0268110063c00c804001a00c20550268124063aa0c502481140630007883a019a0b005681c3801900c504001f40d006102c0154092031bc832013006802c012407003100c8016f00f807802d010007d03c81c00d005800cff838419e0c6057813bf01a808003e81d00d805c02c015408803c00a5801e00e003e81e40e0055018c641f008003e81e40d005801a8067251694afa0ba05100e804401e00e78036018c0ba04e02580f2077038015806f49043015c08c0370130038010007d7061028813209704902281094808c032013006802c01400920380100064010007f007702f81600a904381c005d18078035c12e08703801600700200045801fe0f006f835c10007002c01400416007803801a00c9057821c10007903801600ae0500104001fe0fd07083601a00ba05002481140608c03c013007002c00e006a0200040017e416e0b005782a41480880145201e00d705782a410e07002c014003201700a8022300f005b825c10e07002c00e0040008a403200d00580280134092008002d381ec0ce03f01dc0e406f03301900bc056028013c08c04201b008801dfa0dc06a82b414009d042d801c0080030816c0b0031f0063821c0e0047fd07883a01a00cd05802040e164c1b40c002d010808003a00f004800c004c945a5051027407402200f6002dc14e08702000c7fc1e20b705802bc14c08e0177403601ae0d506483081440a10490228091c00db0600284130020c460da06002e8081800b705782901320400144001fe0f607702f815609e04e024811407e,0x1bb11b261ac31a5319e3199a191c18ab182117be175a16c3166d160a15c1155014e114701419139c131f12af1273122a11ed1189111910dd10860ffc0f7e0ef30eaa0e130daf0d3e0ccb0c410bd00b6d0ac80a6509e7096908b7082c07ae074b06a6062805b704d1047b042403e8038502f8029f025601f30169012000e1008b0000) else (0x2b4028eb4022810c0840054001bc0d0064828c1400990304a015007903400dc05e0290047a030414609903e81e40ebc80d406602a812408a0420110048014006b405401d00d005501e00d40600290120064011c00c804001a00c205e02c015409a0490044001f20e806c035c18e0b804b81e3c41a80d106402000fe06803081700b00570248023541820b50518264090018bc03e010007903b01d00b0029b803c00fe07103601840a0030017d0414601fd7058028c13204101cfc835c14608604200d8031650146029004f03051f0307903a81c806a03381933c1600a303881bc05d600a303c8104073fc0c005f82f415c09e01f5c01fc0f0058828c10007d0280124083dc0a304302100fa07103680b80597007802c41520a304001fc0fa0500185c01f20f007083601ae0cf051823811008003f8140090030b803c01600a304001fc0fa0500185c01e00b0051823810006c02780c3e41e20e106e828c12c04800c7c828c142028f9058028c1100289402a007003701a80bc05a0290045f81fc08003f81f40e605e01f00dfe41ae0a304c80dbc41de0a3037d182840b205702afc828c0c205902480d2c415e08604200b2c014607903881a7f41600a304600b3c414607902080e6000e106f035c1a00990307c83a01820a30147c03c01d20e607203641ae0990344a01820b105181a00700370148022fc0fe07b82000fe06e02f00f806f2805400e006e03001780a4048008b002000fa06102f01600aa0500104001820be05c82d41600a00207f03e010007f03c81d80dc06802f016007c038bf04001fc0e8060821810808003f81d80bc03e017e082f014608c0164001f20f105c02dc1460a003081640ae018bf04001fc0e8060821810808003f81e40c205701f00bfe41d2071034d840fe05701f007c03200df906082e014608c02080f7fc1c20de068033414008604201f00c170078033810c08404001fc0e20680185e01f008003c81d80c204901c00a65c0ae04302100dc04f01f00dc060029a003e41700a304c821810807903081640820308003a018208604201fc0de02ff907483781b00d706903180f2056,0x184e183617f71793172f16d9165015b9152f14be141a13c4136012ef12cc1283122d11fb11e3118a1141110510af10310fc10f430e840e130da20d3f0d100cd40c630bf20bb60b870b4b0b020ac60a8a0a4e0a1209bb097f090f089e082d07bc074b06e7065005ab056f04e40432040303ac035602d9025b01ea016c00d400700000))) else (if page < 41 then (0xfd05e828c07b7007e03c014607f03080f40614007b03001700a304001fc0780300107c828c07a03901478828c07a035fe07802a414607f01fd001e20c005a028c10c08404000e0060020fd07883841b009d0304a02300fd07c83d81c20d806082e416c0b405182600f007702c80fa6c12808c02d81500a304c01dc07c03701a80a6f80fc04302101000740360170079d80bc05682a814802cfc07803301780a30167a83c01ba0bc058028c0592906401a00b00550268124011f20f605f028c1320369402a014606801b80d4060029f9070831814609903881a40532f05401a006e03501780a40117007802c014607d03881a00a0030b803c01620a303e81c40d004f9402c41500a303400d40600290047c828c132031a003e41720a304c818406140060028c10003801b80d4060020a004a01f20c905182000d003701800bc0520200046ee2ca828eca03e4146099004fc83c41520a304cfc83c41460990146082f415a08604201f2800f1060028c10003801a80c0041e00e004001c40dc06803081780b00500180083e41e20e902c014009204601c00c00520260045181029c0ce04302100dc05e02b812405f7807c01fc0f206802a80d403329057021810806e02780f806e030014ea032418a0a3022cd016807d03a00e006a02d0148052500a801c00d405a0290130022500b6054021810806801c00bc052008f606f035c1aa0c906302580ad0007c82dc16a0a303c01840b2019d7067031c1460478003f41e20e806682c00e16007002000fe06102c013c0410007c83a01b00d706082dc0f10007083601920c105c02c01400920450180081fa0b00518284059ec0f507403781b00d706a83401920c602b0123fc1d00d806b83041600a303881bc091fe0fd06f835c1820bd049022b3810c08403881bc05f7c07e02000fa06c0308154078035be03f01c20dd066828c10006c03080f006bc20dd03e8176c00e003f81f40c205702a8142f20c803401600aa04d0248023e015007d03c81d80d005801b80bc052008be058028c13e02ef9078830417c09902077837c15c08f045021801df20f106082f0132040,0x183c180d17a9172b16ef16c0167715ec15a314ca143213c11378132f12d91275122c11c8116511011090102c0fbb0f8c0f350ec40e1f0dfa0dbb0d7f0d430cfa0c890bf20b5b0b460ad50a7109f309b7094608e2086408010790075406fd06990635059d056104ca044d03ea03a1033002a50276021201ae012400e8009f00490000) else (if page < 42 then (0x3c414606002cd181800b20568003e81f20d705f028c0fd7007c83841a20a30405c41f808003e81e80d805c01e6c035c1460a003c80e40315a0a303c81c40d34008083e414609903001640900378083f01f20f006e83601a00a304c812007bf20c905180c72414607801c8067e41c20de06c0340182060a003e41ae0a304001fc0fa03f0180066000fc07c83d81d00dd06c03141460788003fc1f80f907403741b00d70648314146078fd070837418a0a3d905181677c1479e0c7051811f601a00c605182200e2069014d8028c0fe071037d181fc0fa07b00f0072820f105882a014606f01f00e001b9c08604201fc0e206fb905a826410c08401b7f02000fe076037017808203e01e00e0060020e1068828c0d2029cf058028c0fe071037ff03c010007f03b01c40d005e028010406002ffe07802f815a0a301777028c0fe03fb803c0146080034014009e04d0187f83e41c20d606082e014609e04c82200c34007f83e41800a304c82000780300104001fe0f1074034015e0a30384a01500a303400e005e02de8070834018c0a304c8123c416208604200bae00f005181f40e206802780c3c4146009a703380dc05e02b813c09200ebf03f814608003b01b80bc03ef105e828c07bfc0c0058028c11c08003b01b80bc0380180082f00f804001e40ec06802c0104033fe0b0051813c01ffe0b0051823805df20e8067828c13206102c80d2c00e004001840bc0490100067f41f20a302080c7e41e20a301c8067fc1fa0e805181e00c205900cd001fe0f906002e014608001c00d4060020e106082a4146099030fc83a014602800c4a01f20f1074828c0c20590185c01e00a304001fc0d004f0186c035416a0a905002640310007c83d81d00d805181f40ee0758003f81e20ec074034019c0a303801bb841aa0c905181f40e206db804b01e00e806c028c0fe06c030816409003c01a80a66811805a01dc0e806102a80f007003701a80800320088003f41f20a303f81dc072029,0x169e166f164015e9159f153b14e514a9143813ad137e134212ec126e11f01158111c10fa10e510b6105310170fce0f5d0f140ecb0e340df80daf0d180ccf0ca00c2f0ba50b270ac30a6c0a1609da0976095408f0088c085d07c60755071906dd067a061605da059e053b04b00467042b03c70363030d029c021e01c8011600640000) else (0x2f812807e02d41500a304001f40e206802e00d40600290128023e01e00e006e02f81560aa03f81f80f907403841ba0d806a028c14008003c01c40ae05202400f003c018f004041f20f007083741b00d4060028c140078034815c0a40480100063741aa0a30300167f01e00cc05180f68c0fe07d03d80868c0f206002cfc028c0c0059,0x412034601f8011200d6009a005e002f0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2696 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<13135 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<13135 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<13135 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<13135 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<13135 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<13135 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<13135 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<13135 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<13135 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<13135 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<13135 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<13135 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<13135 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<13135 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<13135 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<13135 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<13135 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<13135 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<13135 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<13135 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<13135 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<13135 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<13135 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<13135 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<13135 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<13135 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<13135 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<13135 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<13135 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<13135 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<13135 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<13135 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<13135 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<13135 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<13135 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<13135 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<13135 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<13135 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<13135 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<13135 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val)<13135 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val)<13135 ∧ rawSeed (2624+i.val)=rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 8, refAt (2688+i.val)<13135 ∧ rawSeed (2688+i.val)=rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2696) : refAt i<13135 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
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
  · by_cases he21_32 : i<2048
    · by_cases he21_26 : i<1664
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
          · by_cases he24_25 : i<1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
      · by_cases he26_29 : i<1856
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases he27_28 : i<1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases he30_31 : i<1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
    · by_cases he32_37 : i<2368
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases he37_40 : i<2560
        · by_cases he37_38 : i<2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases he40_41 : i<2624
          · have h := seedPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := seedPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<13135, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2696) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<13135, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2696
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13d7013c8317415a60273013b82afc29be14dd05d382e8c1a1e145901e88086c12a6066f009c837cc0da200fd064e81e840981021b8a1d84f5c157e01c9009c80ecc129e13f6809ec50ec15a6011b013c809cc04ee0abf0a6f82cc41652021b009e841cc062603ad083a807241a1e1459018784e4c2766053f06358085c0462022106668319c196207570a0c853ac0f2e013903a68371a0a7f0b3105948153c18da053f060b4153e29ba14df05cf81b4427661393059882ca420ea143b05698046c056a145d06338419c0bae14e50a7181d640eb60ccd0671831a4041213d90064832c400b6010f030584b1425f60e4a81d6c0c4c2876011b055f809dc04f2021b05698537c29ba0b31059480eb418d60b9f0368819bc0ce614e10658832bc0412021d06668319c20ce110302eb8331c272614c081d6c0c4c16520b31009e841cc2876011b055f809dc04f2021b05698537c29ba023101198088429320c67065884e4c0cde030b03688419416d20d1b062540c4e16520b31009e841cc2876011b055f809dc04f2021b05698537c29ba0323018d80c4c20ea036f0635808c4046602210a4c8319c196213930370853ac0cde06d105b082da4294614b909d840dbe023614df0a6e850ec16620b2905cf851440da213850337819e419620209011080874199a106703ab811ac0f260747061140c4e06460b290598804f420e6143b008d82afc04ee0279010d82b4c29be14dd01898254c12e6036f063582e7c28a214bd0368803f401ee07a9068340dbe2876011b04a9809e4157e14df0a6e82cc41652023101108319c196214eb0337837cc283a06d08189c343c07a20323059482cc420e6143b008d82afc04ee0279010d82b4c04e614dd00e480edc0766031301b7831ac042e023106668319c0eae14eb01d6804e4024e054184a881f3a0627143b008d82afc04ee0279010d82b4c29be0bf505f682cc41652145109c28305c297a1495066b8253c0192078f03c984b14272606e703ab8049c021e0b450a03852fa039301c90a1d404f62876011b055f809dc04f2021b056982cc41652013d04aa81504064603d102a7841d41a1e031306358072429790313859882ca420ea011b04ba809e4042e0ccd03ab8539c0625054f8a1d8046c12aa0975013c82afc29be14dd059882ca40a9e0c6b01188088418ce0cb10a75819bc027606d105b08313a0a9f143b04aa82afc297a145104a08336c292e00db060b415060236013d04ba8535c28760abf013b809e404360ad30a6f8537416620b29068284f2c272610750a4c831ac29260b9f015a81b4418ce1067018cc53840bad013d8a6b850ec02360abf013b809e404360ad301378537c29ba0b3105948306c06320d05018784f2c272613b3083a804f407d614ad06a581e5c0e8a0cb101108087418d60c67083382e7c0a6305d701b6c53840da1013d8a1d82b4c06da013d06bf833e401b613aa81b6c50ec16620b290a3f8307419560cf9066d814c4027503198a6b850ec1836011b055f809dc04f2021b0569809bc16620b29019180f4407ea0319018d852b407c20d4b01b680eb420ea054102a7804ec2902147882a7c51fc06da011b0a6f8537428760ba1067c81b44126e00f50a3281e4c0a72051b0a374150628760ad3059882ca4027a0d7f067c8520401ba1079063540eb62876011b055f809dc04f2021b05698343c0626095301d6804f20627011b013c809cc29be143b00e482afc258a013d01d9824fc129e0792810dc50ec15a60b31059481fac0fb607f9083a841cc29ae13cb060d80c8c027a01c986a78541a023714df0a6e850ec16620b290662853f429fe0cc905698540402360dbd03fd81fac0fb607f9083a841cc03920541036782a5416c20b6f05ba82e7c278a13b90a6b8313c18d60cb1010d8039418ce0e2d019180c4c061e139305758349a0a830b290598841cc19920bfb05fa82de417a20bdb0a7c8535c198e1115063380ca41876020b8130852ba03930b3105948331429ba0c2d068782de40d9d011b8a818540416520b310a7f8332429fa0cc504338537c29ba143b0a84832c40392020f09dc8082c18d60c6705ed84fec29d207fb03f581f6c20ea14ef08398503c02360a910a828150429e2011101e280fac23de03b7017280b8c059a13d082a0c2cc4165210750a078319c17b60c6b0833850ec19920ad30a6e831a4277a0521062284df418ca0b8b0611810fc040a03b700f380f442726145d018784f2c240e05d7067180b9416c60c5302f0817d2040b099b04bf82e9c17460b31059480b34059602cf064e832bc28d2054f08bc4079e29ee030a808dc2cc4165207eb083a8503c10c207db083983a5c18ce0bdb0635853bc10660889044281fec1116083908338210c101e0851042b821fc28760cc90569821dc10be14dd043282ea4104e0ba7040e82e94102e0ba3040a82fec17ea150b043581e0c0a820831023584df418ca0b8b0611810cc01b600c9083b8202c1052082b09de8203410b601e7079a804f428f608230a3a8530c0236077701b281dd4103211150172820d4298a05d902eb821ec10f208730410826d429b605ef02f6850cc059a083f04268212410760f3e80f3c2cc416520c6b08338319c0f0605410632850ec26fa00c90634810fc01b6046b05c58308c086608310a8581fac20ea140f03ed841cc17b614ef041c81fec1992087700f380814064603c509f282a1c291e150d016681ddc0f020c9d0a308341c1756011b09ea41e0e2a160b31059481fac20ea140f03ed841cc18ce0bdb0635853bc107207fb09ee828e4289614490833850ec19920ad3043b8266c12fe082f009c8050c03ce0205019180f1427ca150d03c181e040dc2046b09be8319400de0b8b0611810cc2a1e0d070a4782a1c059a02cb064e832bc1756054f03338332c170e1081021f831a2150f13e501e280c8c16620b29083a850ec19920ad301db80c2c29aa0a8706474523e16520b310a1d8332415a6148f0663853241a1e03128a87c2cc4165210750a1d82b4c2a1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22f010a8087c18ba0c670666832c429ea066f036881fac0fe607d5009d841cc28ea14c3063684454056206e906ab403f628760ad3008d809e4157e14df0a6e82cc41652013d04df808cc043e0c5d09eb831ac19620b9f007e841d40cde06d103f981f54027610730a6b8306a01fb0b3105948046c027a09bf0119831ac173e021f065884ecc2876) (ReplayFast.packedGroup 1 0x86e15a60abf09ee828e42896144909de80324274e036f095d841ca027b00fd05b882dd428760ad3008d809e4157e14df0a6e82fec17ea0bed059882ca40466))))
def a0 : List (Nat × Nat) := [(126,0x3c01c20d0058028c0e2059), (141,0x28c0c0059), (158,0x7e83c01c20d005181e40e2059), (228,0x1f80f0058028c0fa03d), (243,0x7e03c010007d03d01c40d806802e0140078030), (258,0xe106e82d414609e04e01f40e206d), (261,0xa703380fe06e02b813c09200e), (269,0x50025010007e83e41c20d706802c414609904302100e20680308164082029), (396,0x1fa0e807083741b00d0064828c110048), (438,0x10007e83841bc0d806803141460a0), (664,0x8003f41d00e106f03601a00c90518280110048), (672,0x4001fe0f607083781820be03f01ec0c2041)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x739061e81e8c20ea0d4301d940516287600c90a5882cc416520bb505d7826d427820cca80a0c051416520b310664851dc287600c9068584eec0e76120105da8534c187a0c48809ec50ec01920b290598833241a1614b109bf852ec0e760ccb05da8016c285e09b4807ec2ca4166200db06648046c04f2143b055f8537c0466022f010a84ebc18ba0c6708338333418b60acf009e832ac28ee14410681843dc01f9013d8a1d82ca4166200db06648046c045e0c67062d82b3c043e0cb1010a8333420ce0279062e84ebc04660abf0a6f84fac0862013b062b803f61a160c68806dc046c04f2143b055f82ea417460b31059482b4c01fa094d006d808cc043e13af062e831ac19620139009d8510429560d0b06558533c1b2900db807e82f7c28760ad3008d8537c29ba09bb059882ca4229e07f5009e8050c2922014105cf8244c0da200db065584edc2942052f09e3852dc27de0ce2806dc50ec01fa0b290598826ec229e07f500a082e7c0236091301098342c127a14dd05ef8537c0da214450a2382b4c027a01430a4880fac078a019d00a4809e404de027704cd851dc01b6145f018280c0c056a145d06338419c278e1229083b8538429ca141104b78189c23be14ad005a833c425be0c9d002d834220427011b059882ca418d213bd029084e5c19990141859482cc41376114f007e850ec15a6011b009e8050c292203c503fa809e404e614df06358085c0462022106668319c196202130655851dc02820c6903ae81e5c0e8a096d083a8521c07650141859882ca418d602130655803f40236023106338316c126609bb08a78526c027a03eb00a48050c028207f50a1d8253415a602790137824f41a16145f02a2851b406060d290a564084e16620b29008d80884196202170666826ec229e00fd0a1d82b4c027a01430a4880fac0fea027901378537c0e96142903cb831a412de07570685841cc295a02e30a5a8535a027b00fd059482cc41376114f03fa850ec0236094d0569809e4157e013d06358526c027614410685832ac28520c68809ec03f416520b3104dd8453c0fea143b008d8253417be0ad3013c82afc29be14dd05cf85114122606d1009e80816276e0c3f06338419c278e0cb1091481b5c041214e10a72817640c4e0ccc809ec50ec01b61440807ec50ec15a6011b013c82afc13760b310594803f416ca0b6d05b982de417a20bdb05eb8331c18ce0caf0109808bc0462021d061b83334229e0c6b065884f2427c613c309de830fc0646031b0a658517c1252144e807ec50ec15a6011b013c809cc04ee0abf0a6f8266c12fe0b310594803f416ea0b7105b5804f420ea02050119808bc042a021f062e831ac18ce0ccd0658853d4290e054f029684dec1a26046b01858111c086203d10634832ac289e116902c984e620a5b0b310a1d808141652011b0119831ac15a60279062e8153c027a107501178319c043e0cb10a438537c01fa0b75010a8333429ea0b71013982afc17ea0bed02cb83c5402720df306558541c193a052d063f853cc0dd1054f8a2884e12040b0b310594804f420ea00fd05b182dc416ea143b05698046c04f20273013b8537c29ba09bb04cd8453c040a019d019180f140a9e07db03688178418ce05ef06668085c04120c6b0658830fc1872066d0338803dc061603b309c9817640bae0ea906718182c23be052f02cb8148408e2146709b582e0c0ad105ef859882ca418ce09bb08a781f6c20ea143b0569817b4272614b3066384dcc22cd05ed859882ca418ce09bb08a78538c0bad05e18a1d82b4c02360279013b82cc416520231010e832c41872030b09c980ad42925054f810280c8c037e0b290598826ec229e013d083a803f416c60b710a1d82b4c023602790137809dc29be0bfb05fa841cc27a613cf06368153c199a13cd06638445428ae12070a6c80b340596142706578460c1861054f89ee828e428960b290598850ec15a6011b013c809dc027a1075010280c8c01fa107309e7831b427be13d30633851f4028a014304dd8453c29be02170104831ac19620c3f0a4385154272614848102c2ca4166209bb08a7804f420ea00fd05b8850ec15a6011b013c82afc040a07db03fc841cc06de054f06668084c042e02090633831ac19621451061f84df401ee00db067f4153e16520b3104dd8453c043613e081b7c50ec15a610c5095d8032428f1021b859482cc41376114f0a1d8046c157e02310a738319c29d60e2c8102c2ca4166209bb08a7804f420ea00fd05b582dc416ea143b05698046c29be14dd0368808142726021b066680dbc18d6023101108319c196214eb02eb834ac29ca14e30a8381d7420e612c5029fc044418d1036f859482cc41376114f0a1d82b4c157e145109de833cc185600c9083984aec0222138f09624086e023614df059882ca40426021701048319c18d60cb102eb851440c16046a8102c2ca4166209bb08a7804f420ea00fd05b8850ec15a6011b013c809dc157e13dd051c8512c040a0ccd01098085c04120c670635832c4290e14490a28830fc0616137d007b80c6c01b601390a4a85152040b14dd007e82dd429be06d1059482cc41376114f009e841d416e2143b05698046c04f20277055f84f741472144b010d831ac2892145109de8308408d6044105c580dbc19620c23010e8081418ce030b09be80c6c019213a70a26837cc075b13b5066540dbe16520b3104dd8453c277a011b0a1d82b4c28a214df061f818341d22031383c981d5c20e5021b8a6e803f416ea14df036882ca4166209bb08a7804f420ea143b05698046c04f20273013b82afc046202210633832c429d6148703368541c03ce01390962825440b1e14e70a7d404f601fa0b7105ba850ec15a6011b013c809dc29be14dd04dd82cc41652013d08a781fac0da2066f03398538419620caf010480884043a0ccd06338440c0bae0cc709c9853040646031b063582ca41662011b0a6e82dd429be07eb0368819bc1962021d06338538416e205d70370831b42726020906668086c2875) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x149010b80884199a0cb109de804f4187d01498a6e82ca4166200db066482f7c173e14df04dd803f4229e07f503688046c04260205009ec2ca4166200db0664826ec01fa114f0a22850ec01920d0b0a6e82f7c173e14df03fa81b44288e1453008d809e404de0273055f851dc027e014300a380f1407d61491009e841cc028214ad06a581e5c028a) (ReplayFast.packedGroup 1 0xa4c41cc295a0d4b03cb81d340e8a146a80a2c2ee402890141859482cc4199213bb00a0804f61772073a807ec046c13760b310594803f4229e))))
def a1 : List (Nat × Nat) := [(109,0x70828c0e2059), (126,0x70828c132059), (158,0x4001e20ee0740340152070), (160,0x5042000e8068028c0e006f01b80d4060029), (162,0x4a01e20b105180dc06a029), (164,0x5f82f810007f03e41d00d806a828c10c08404001e00dc06c02f017007c03c), (269,0x5001ae0c005182000fe07d03c0164060019), (393,0x2000f907a03601ae0b804302100fc078), (439,0x14007c830014608003f81c406e020), (470,0xb1043021005c02c), (671,0x16c08604201fc08203f), (758,0x8003fc1f80e806e83601ae0d005182200f0048)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98d04c78291c239e0a930019800d4264a132d00018292c13be0a21024383404265612a5000284d140a2f10ed02e0818e417aa04f782d38177a000b0a4708e782a3c151600ef00198292c000a0035015d8368c2712037106a2802cc067a0499093e805e400e604d1829283c0a093305c10a154121e15a20a2b015d803bc158609d7054982a2c07260289014a84e2408a31321021cc02cc00e5023384d5826a414160a0904de84b8c147211f1080382634131e0a4708e7826cc151e0a8b050b843b4046602870019800d41b1a000306cf8288c144205c1031c836b419860ddd024c817fc0b520bfe8119c285c15260a8f0680808cc254a0a2305ea84ca202cf0ad104d5826a414160a0904de84b8c147211f10803826cc145600ef04c78263415260a8f0545833242006005f000c800d4050e037b013e84cf41a020245051084a940b660439015d8285c21da023300b3410e614420a2b04d98457404620371051180cf4086f061503008185a00db0ad104d5826a414160a0904de84b8c147211f1080382b3c13ee07d70516826cc145600ef03f282b0c13ae057d00df84d44159209d104c782634152e09e700368081419921003013c829140462033b01818145c25ba1296819dc2b4413660a2b007782b2413a20acf04fb82a4c151e0a8b05b782d0424ba033b050b40c0e15a20ac904e882d2c145a09b30515803bc159e09f70181810dc13be0483028a815441b0e1134821bc2b44159209d105a5826cc145600ef054782a2c1e16037b01be800d41a9a0a510510801cc00960d868181c28b4145609b3054982a3c15160a1701818285c16960a450516828ac15260a8b04ef8120c0a2a055108d68109c226a033d02dc80a8e1a7e03708102c2b4413ce0acf04fb81f5c145a09b30515803bc0fca0ac304eb815f4037e135104c78263415260a97054782a2c148e0b53024a8473c099e07b7038c8287405460205050b84d1424de0f0b05118277c089e11188151c2b4413660a2b007782b2413a20acf04fb82dbc167a125d050b84d142685027984d5826a414160a0904de84b8c147211f10803828ac131e09f704c6826cc15260a8f05458332420060a4505a58121c04f20a17011880a8c084e0b6f092e80cee13be0303878580dec071213308151c285c0b6e13470510408c6145609b3054782a2c0462133d0510810ec086e0033099d8277a04f3048705a5829141416098f04d582a4c151e10ed02d78109c0462027d068080914254a0bd5037f8469204630a2b04d982a3c1516028701c9800cc1e16043904ef401b615a209e704d5826a414160a0904de84b8c147211f1080382b3c13ee07d70516826cc145600ef03f2806fc26a20ac904e88263c131a0ac3054b82a3c1516006d015d80aac05460a1708768081419921003052282d2c02ce0231011980a1c0066003502288294c04f20a2109418002413be0483028a8154422d604270601846ea04f30ad10567806fc1456135104fb81f940fae0a2d05058263c13560a170876808cc0532039304f381d94159209d105618081419920b4b05228275c0afa0a0904de82a4c14fe0a97031c816ac08760d5709848109c0bae0ddd050e84974090e0b6502df8277c06760377013982ffc160e05ff031881a940f760277898d806ba04e704af0137c1c5409a10233850b82a3c267a0d010510834b4254902318549829fc151e0a8b000d800d4050e1037010dc07cc04fd0167850b826cc14fe0a8f05458288c003600350143840dc25820167050e8085e179e12ea8102c275c15260a7f054b82a3c15160a4708e882d4c092a0a23063d81c740e320a1d096080944050e029900d784c7c254101bf80ce827dc0fca0a2680cec1f7c0fc209f480a4c2cc416520b6505bc82f3c27920cc680a0c2dcc16be0b7106908528a01fb149d0a1d4036e2876011b055f8537c29ba09bb059882ca404de0279006d8332417be00fd06358085c0462023301108333418ce114f065881b5c29d607f50a768051c2776014900a081d140cde149903cb81b440ebe0b6105d0852a202830b2905988036c199209bb008d803f418d6023308a7808c418ce06d703fa82f7c02920739061e8537c04420cb100a384eec29da02170666809e404de0273013b8537420ea020508fe834ac0bb20d5700a0816b4195e05c3066381b441742030308398086c033a01bf0276c43c4031903038a6e82ca4166200db066482f7c1376011b007e831ac0466114f03fa8537c040a0141036882e8404620c67010b833340dae0d570663817640b8601490110832c4028e13bb0a76853ac04f2026f013b850ec157e07570692852940f2e01af027b806fc28e50205859882ca420ea00db0664826ec023600fd0635808cc229e0231063381b5c0fea0bdf00a481ce4187a14df0110832c4028e13bb010b8333404f2026f0139809dc29ba143b05af83064040a075703878528c0f2e141b06638509c14ea074d010ac06bc042703cb01d94081628760b310594841d418320b5f006d833241376011b007e831ac0466114f01188319c0dae07f505ef805240e720c3d0a6f808841962014709dd853b429d602790137809cc157e1073062785334027e0d4b0a458371a02830b2905988036c199214df008d803f418d6023104dd808cc229e022106588051c27760c670a7681fd429d606d7010b8333417be02790137850ec157e0ba905d1847f40bda060903058539420e6075d03af831a41a1601410a66832ac295604ec80a4c2ca4166200db06648537c023600fd0635808c41376023308a7808841962014709dd81fd418ce06d7010b8333417be14dd05ba82dc40e5206d108fe8355c0cde14e30a444051e16520b31066481fd418ce06d705ef8537417f60bed039d8480416ea0b7105da830f40da20d2b033781c120283143b059482cc401b60cc906858046c01fa0c6b01188319c1376023308a7853b40fea14eb036b8316c04420cb105ef809e404de0273055f8537c28ee013f00a18051c078a03eb00a0805140e720d49061e84dfc0291) (ReplayFast.packedGroup 2 0x44f06cf812c40e3a0719041682034103608730427828740342025904238413410120d6b004fc209c013e0824821ac2d4c188e062d030a817f41672044b021a8121e1c5e04d68002c2b4413660a2b007782a2c151e0ac304eb8059c152e0ac904e882b3c13ee057d05a9809cc046602bb06d18288c135609a9050582824137a12e3051c847c4200e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9df019b80cf4076203af01d5821f410c608790419821bc110605170422805b4244a016f09a58293c10161315041e8204c1082043503008214c250a062b040b8135c099e) (ReplayFast.packedGroup 0 0x259842584a9410ca035501a68221c1052))))
def a2 : List (Nat × Nat) := [(2,0x4601fe0f807803a01c00a204c02000fa06102c00dc062029), (54,0x4041fe0f807803a014409802c00d8062029), (79,0x6cc076037), (109,0x384146059), (126,0x7e83e4146031), (160,0x3fc1ae0c905182240e206f), (163,0x7c83b81c20d806a828c0e0048), (164,0xb803c01a20c905182000d8030), (179,0x1f00f0074038014409804302000fa06102c00dc062029), (206,0x10107f83c40c0040), (223,0x10107f81c00c0040), (258,0x2b404041fe0f8078026010e06802c00d8062029), (265,0xa783f010007d03a01b00b803c), (266,0x1f80ce04001f40e806e03601780b8050027811807800e), (267,0x3e01d00e006b033c1920c604c02200b0048), (269,0x2c00e006b82000c205802b814008e020), (280,0xf8078038013009504282000fa0700340160070031), (281,0x3fc1e00ea074038015e0a204c021c10007d03c81c00c205802400e006e031), (300,0x2000fe07e03e01e80f007603ac1d40e006f83701ae0d6066029011907f83d81e00ea07403781b80d706a830817c0b005782b4144092047022810e07e03e81e40ee07503801a00c205f02e81680b005602a014009804902100dc06803101700880380190090028010005), (311,0x7f83ac17c0b005782a811c02e), (313,0x7f83ac17c0b005782b411c02e), (315,0x14e07b03380fc07703901980c805e02b014009e04602100d804400e), (316,0x3e01e00e507002f816e0ad051026010c08003e81c00d006102c0100070031), (337,0x7c032010007903a01a00b00500248110070008), (385,0xfc07c03c01c80b7054026012808804282000d006102c00c4052007), (413,0x1f00f005f02dc13008904282000fa06802c00c4052007), (538,0x7b03d01bc0dc06c035c1aa0c606202f816a0b005782b412408a04381580a802e), (539,0x3d01b80d706a8310128054), (540,0x2500a803b81a0070037014809002e008), (552,0x5202500f006b82bc10e07703801a00b005001c00dc05202400c805c02a008), (579,0x6d02f81600af056829813c09c049023811402e), (588,0x7b03781ae0d5064825810e056), (616,0x3d01820b505682a4128034), (630,0x14e0a6033819806e03601780b8050027813408c044), (635,0x7403601aa0d0066832418c088), (651,0x1d00d706a83341920c20510248114087)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98304e2836040a3e1303022381486166e04728249c1714160a06d5024981b4a09d712a7086482e1a096307b1097c8469a02cb05c700b28400a093b06f101814120e15220a89069f80dca08a3038b01c880644089f0af700fd4086604321256819ec267c1306098104ce8473c067a043b08034112e26a60d10821dc2a8c154a09eb04f4826dc28760a3307f583edc1f76043b05bf82e04237d043b854e82a8c136e143b04f5827a41fbe0fc1051b83ee41fde0fe507f6828d41f7a0fbf07ec83f84086b11fb08de40cf6133e099d04c08260c239e1007019e80d52084f0a81053f829ec0847006f01d8c05e402d903af83fa80eae0c9e120281aac26dc28760a3301aa82dfc16fa0b8109828475206ab09b70a1d827ac13d20fdf07e0828dc1f720fef066e83f9417060b8507f684c1421f9033d84cf826741302098308e78401c13d609e907ef826dc28760aa7055082a7c25ea1310819dc3d74035d0337812b8460a00a700530199c11f41399030385ef81fbc0e7102c5819980af6069603768155c27dc055608010211810240fc60a288155c27dc24020739038882f7c13fa040504fa4091613ee024504fe8359c1c0609f5013cc105c13f5024584fb8102407f612010121c1bcc13f5023185ff84ac4021306ef0900402ce15620f008039c2a4c150a00098162833b2000b0a93054782a2c159e0ad10564806fc000a07e303ef81f4c0e4e07e104fd8260c133e09f904d8827ac139a00ef000482cd4148e007301bd80e24071603930019809f41a02128101188091413de09f105ec81bdc16a211a10631827b42696016c8039c2b3c1586023304f18274c16a60a4704d8827e401de0ac904e6827ac13d2099f04c182604136e099d04fd82b4415260a97054782a2c021209f10121809f41a02024504f782f641c0a06f705a880af423420c6301b983c2c06e209ed09a58276c066e016d00bb805e4006600350120802cc00e60d810246811e4194a04cf025e83644260e058707b74090e159e0ac301198278c13a60b530523826c413f200ef05648273413d609e904cf8260c130209b704ce82a4c151e0a8b014380a5c051202950019800d41b3e023101b983c2c06e209db019b8368c016609f30120801cc1b02048d0214817040b92016f04f640906090a0a4b087c408ce13a60b53054b84c34261502318567827c4159209cd04f482604136e099d056882a5c20d202bb01558381413da09ef05ee8090418aa134f00b3c16b4149a11e28084c2b3c136209f9007782b24139a09e904c0826dc133a09fb056882a5c151e0a8b094080ce42282023d01e780a1c20d202bb001984a0c232a09ed00018276c17ba1055062a81bec1a2a03bb056b801560ace01088004c2b3c000a07e104d8827e401de0ac904e6827ac133e098303e9827ec0e4e07df03f182b44037e0a97054782a2c148a0b4b002a8381413de0d01012080f3c050e0393014b80a540066016704f884a0c2282000904ed80aec090609ed087682f74084e0c5502d884d3a02cf0acf04d8827e401de0a8b0547800d4006609fb04f780904159209cd05a5827ac133e0983021d808c402ce128308a08276c05760483094e827b204630acf054982a2c0b5605b904f6808160576016c80b3c2b24159e09cd04d8827e413f6016705ee84b8413da0483015d83c2c13b501678567827bc148a09b104fc803bc159209cd04f5827a4133e098304c0826dc133a0ad1054982a5c150a0c55037d84d3c031e0167015d80aac13da114d087683d240bae001b031c827ca02cf0b4b0522827ac13d209b104fc8267c1306098104db8267413f60a93054580dcc1e160371058e8276c066e033d024184a74084e09ed059f805bc26e20a5305868159c186a0063858b80eda00ab0ac905678273416960a4504d8827e401de09eb04f48267c1306098104db8267415860a93054782a2c057a072d03988018c050e0393014480a5400660035088d80dcc1e16037104f88276c066e043b024184a7413da016d00b7816e414a60b0d02138413c20a20b3f002a801cc01660d8e8031c2a4c151e027d068084a04048a09ef04f8816cc18c50005856782b44037e0ac9056182a3c151609b304d582634135209bd050484b8c13ee098f0505828ac13ae09d109a8828e40afa07d703f2803bc23e20a2d080380014057a006306648400c1696023100b380dec07260035099e8340400320a2109528279c0b660279019d8465c0605016785a5828ac057a00ef05058263c1356111b078580dc4144209df019e8120c0aa2129d02758127424c100638568828ac000a02bd04d5826a414160a0904de84b8c147211f1080382b3c13ee07d70516826cc01de07e500df84d44131e098d054782a2c148e020508e78368c1446016708768170400c6111b01b98090c14420d010119818e404b310ef09524090e15860ad104eb826cc15260a8f054580a1c051202950019800d4149604508119c2b44145602bd02e78172c0465006382e08291c15860ad104eb826cc15260a8f054580dec06fa03890019800d4265a0a4b0990836b400c600728119c2b441446063902e082b0c13ae0b530567827dc0fae0a2d0515803bc0fca057d00df84d44159209d104c7826ac152e111b09c483c2c06e20d4504ef80cf40466069b03dc8133c21ce0b39087584cda04670a23031c8170413ae098f04d582a4c152e0a8f054581264086a132d06d98390a02cf0ad1051580af4136600ef05618275c159e09f702be82b2413a20a9709308285c268a049d099783c2c0e2e09df037581544180205a30036c2da41f1100058568826ac13520a0b0504826f425c60a3908f88401c13660a2b0077820bc159e09f703f2821a40fae0a2d044282b0c13ae057d041a806fc26a2088b056482744131e098d040f8208c10ea0837054982a5c151e0a8b042e820441102086d00368059c148e0b5308e7809cc046602bb06d1821641446000500bb80a1c06f6027f013e84c5c267a0d01099584e2421d20f0b01b883514048a0243042a809641441) (ReplayFast.packedGroup 4 0xdff0afb0581840041fe502b38834828bc272602b3051841b4e17d206d3058082c0c0dab100107fb41b4e17ca0be907e9844aa0d9f0fd307fa83fcc1ff20bf10894419f6181604b28337c297c27e5064f85308056406750631859382c940c620b9b085182e1c0c73068906de418c6164e0b250993418b6159200768313c0aec2712061f81be8448a0c3707d7084941866139206178567831420c2b0a4706048301c1919060d833e84c620c170619030f8186a0c130b6d05a584bbc0bb9060183f98167c22a607b082ffc15f4252504458222818f408e905fd86ee8285a0beb04a104e4417be0222048d8565804fa08ff048f02468279c08f7010f04eb403d608f6047f04e8803d413bd049588018110c16a604950214417b602da017301548178620c2016882ebc047401330099005b4172e082e041505134171e043e116082e2c14940aa20bb107128170e1922080682dfc1054237105bb8345816e60ec6063082dbc2914221905b58602811ec0b7505b38564816c614d2103e82d7c058422d905ad806f83532029f05b500a7827ba0b5705a900d780a640652027f054780c320b530a7d053f850fa0b4f09f302cbc17040b2704450316405360b0e016d06d48053406790587852e8295c0679056983f48347a0acf073d037681cfa0a9f0abd00038037c1c8905458143800e20a5f09f100a5808ec1951052d883281bc40615051f84cf827ac2876))
def a3 : List (Nat × Nat) := [(2,0x8083fc1f00a204c0160062029), (4,0x14c06601f40d605c028013c09a00c), (41,0x1800a9052810006a025), (42,0x13c05a82b408003d01d00d005801c), (49,0x17c07e02000fa06c035817009603c), (54,0x76030416a0b005682a414202c), (57,0xa603300fa06b02e013c09a031), (76,0x13605b01d807c03b01c00dc06a016), (89,0x11606b82dc0be05601b005c024006), (122,0x3c01520a504281c008203d), (132,0x4001e20ee07583a015a070), (166,0x2900c806001a00b00500278134092040), (167,0x18a0c0042812408a040), (178,0x15a01920c7045013c08e00a), (179,0x6a83240c8054024011408402200a8048014006), (258,0x14806401e40b00500248110052008), (268,0x6b02180f207602f015c09202600b0038010007), (280,0x4001fe0f207883a01cc0e406102b4144070), (281,0x7f83c41800b7043810006202e), (288,0x5a82b40c804201a00b004a02200a8048014006), (289,0x1e20ed06002b40f8040), (290,0xee07403001600ad04081e40e0040), (300,0x6c03541920c60440130090031), (316,0x1f80c004081e40c2040), (341,0xec07403001600af04081e40e0040), (345,0x7f03a40fc069), (350,0x17807c02000fe07903a01cc0b0038), (354,0x17807c02000fe0790398160070035), (385,0x3f41e20ec0740384160070), (409,0x1800a90528100058025), (411,0xa703380fe061028013c08c02f), (413,0x3380dc05e028013c08c0300100038018008), (414,0x60010000c004), (426,0x593060010003c01c), (469,0x4001f20e106a8334140060), (471,0x3e41e20e106a8334140060), (472,0x9483200d00580280124088008), (529,0x6402a00d0058028012408803801800a4048008), (531,0x1900a8034016009204401c00a404800f), (538,0xcee5be2c982ec13801c), (541,0x2c9830008001f), (546,0x6b83541700a004c8250110087), (549,0x5e01f00f006001e40d006102b8100070037), (551,0x15606b01d80bc05b02c015c096016), (552,0x2f20d606601d80bc05c02d81600ae050026811002c00c), (573,0x1e00ae038010407e037), (575,0x3c01520a704381c008203f), (577,0x3e019008003c81d80d00580248110070021), (582,0xa0020008203e01e00e005a020), (585,0x1ec0ee0738324152087), (586,0x56806302dc15e0990450220014006), (590,0x3f41e20e80708334160070), (600,0x4001fa0f407603701b40b504f024811407c), (629,0x8003fc1fa0f406e036816a09e04e024811407c), (655,0x1ae0c005b82bc1400990428100050018), (656,0x5c029414009904b022010a018), (662,0x17007e83b419a08003881a00a0030), (663,0x5501a80c003c81840b004d024810006a014), (674,0xb0816007002000c8058028008), (679,0x7002000c205c02c01540a0035014806402c008), (691,0x3e41e20ee0760340160070), (692,0x7e83e41ec0f106c0354170078), (707,0x600124080009), (713,0x7b03781b00d7063026410e056), (715,0x7b03781b00d7064826410e056), (723,0xf606f03601920c004c821c0ac040), (724,0x3c01c008003881b80d006102f01600a000f), (725,0xf0070033810007103701a00c205e02c014009e046), (726,0x8c02600c205501a80a4032008), (727,0x179043015c09202600c8038010007), (728,0xb8814009a030016808001c008), (729,0xb8814009a02d014808001c008), (730,0x6a032018a0c205682a414a044), (731,0x260088038012008003201600a0030010005), (732,0x7f83cc1bc0d806b834812c056), (733,0x7f83cc1c20d806b834812c056), (735,0x3e01e007d03c81d80e206802800d405a029), (737,0x8083f01f00f007003041780b80580280100040), (738,0x3f01f00f0070030416a0ad0548280100040), (739,0x17807c01f40f207603881a00c2055), (741,0xf007002040fa079), (747,0x13605b01fc0ec03b01c00dc06a016), (752,0x3180e406a03301900ac04e0238108044006), (758,0x14806403180f207203501980b005602801380920440210088010006), (759,0x14004001fc08203c01c00dc05a020), (762,0x7803a01700b005302200e0028), (766,0x3c01d00d806303100e0048), (767,0x7f83f41820bc05802bc140040), (768,0xfd07a03b01c20c105e02c015e0a004902280f8040), (772,0x6c035c1920c406102b41440920468228110048), (773,0x3f41b00d50690310128054), (774,0x1fa0d5056828013a085), (778,0xf707383541920c604b022010e048), (779,0x9402a00d004101c00d4052005), (780,0x12807802a00e006802080e006a005), (781,0x7f83f41820bc05c02dc1600a0), (783,0xbc82a00d003801b80c0052007), (787,0x7c02a010007903b018409203801b80c0052007), (790,0x9401a007002d0148098048008), (792,0x2000ff07e83841b00d005d027010a060), (796,0x4001fe0e106e036c1b0060), (807,0x6701b80bc057028013c092030010006401c00c), (823,0x2d0150074034015407803501800a4048019), (830,0x3bc1740ae055828811402a), (871,0xed470307503900cc064), (873,0x3b51c5c1d40e5), (874,0xed471707903a80e406a), (895,0x76a38183c81c8067)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d304e7841d40aca04bd0242801bc206a007500018004400d20c6b062282792107f09ff054c805b402f20a0b08728281c107e0f97050780b2c1a61083f84f581f9416560b33063682de416ee05550645817fc21f6052b0a1682752107b0a6700cc827fc14ba0f7900a982de415320b77059982cac134e098b02e784394140e09eb03f28490c18d2083d012483e5c1b7a068b034a81a24140a0d1700ac8324402e6017708be420f616560b3305bb827ac0fca124306348282c13fe0b7905b682a641ef2042505068397c1cd2016d069880e24033e02cb016880b4c106a107504e7842ec19220cab02998455c18d505cf85058299c13fe0a5d07bc8054c16f20b7305b682a6416660b2b011d80ba4084a0a0d072f8107c02da0d3100bb80e24059602d10169841d4139e10bb065584d7c001a10df06c2840d413d6047d0255c14cc093d042581748282c13fe0b7905b982a6416ee10db04f58369c0a6a0f9306488378c106a0e5300cf805b205d30a0b04ff82de415320b7705f582fcc20fa06eb00b68436c0956019f04f5820d41921019985bc82dcc16da0b65054c83de416660b2b05ee82f6c17aa0a0b050382804047601570533810940b9e107d00cc820c415120a8b052d8296418da0c6103708107c1ea60393014b80cbc2346018d01868273c059602d3017380ba420ea10bb04ea83bb419560c69041dc0cfc107300c501b84066617b60a0707bc82f541402023b05ee82ccc1656021f01108283418d610db03708066210630bdd0505841f417b60a0707bc82f541402023b05f582ccc16560bf3041d820e40dd210db041880664157a0c6a841cc2f741416107d05ed8281c17aa06e1041c8107c1419019984f58282c20fa0b79054c82ddc17d60b33059582fcc18da06e903ee814e419ee0ee50648815f40b060c69041a8275403321104841dc2a3c15a60830841cc281c1ef20a01011d8282c16f20a9905bb82ccc165601ab055f82af413d60c6b029983244106a0327018580b2c05a20e9f083a420d614020b3305958468c031a09cf01658510a03570a0707bc8280404760a0b00d583d4a084b0bd505008299c1ef2015705ed8281c04760bdd050582a641be2021d052e820d415a60abf02128436c1ea60e5f00d5c0a5c065e103d00c8806ac0619083585ed8281c1ef20df1010e82f7414160bd505bc82dcc15320b77059982cac134e09eb041882a3c157a0c6b041a820e40fba0539067b811b408d60cf50772832440b02107705c48114c1d1209630939420e6140e0f79010e8280404760a0b05068397c083e0283014b80a54065e019100d1c05d40346030c841ac2a3c1ef2021d0500808ec14160bc905e28094404b602710502818d40eae0e5f041a80c34034e01ad00c8820de033e0174841ac0c9c064a083380c88068402e90831850383de41402023b054c82f24178a0087013e80a04083e0251012d82834105f0a050416c1d5c0c69008784f58280416f20b6d054c82ddc17f20b3305958262c1376029701468468c031a09cf016580b4c20ea07d702ad8167c097e05ff02b88160c13aa04b3070a8021c10570a75081e420a61fae0fcb07e383f0c1f820a3707dc83fbc19ba0b87040b8401c155608250413c2cac166613fc8412c3ecc23a60fbd051a83fb410460fd707e583f1c1fba130f041083f8c17060fe68411c2e04170a11088410c4ce41f65081b87da828cc1036081107f44207e10d6106904364207610e2106504374206e1032099504cc8401a10330a4104be825e4147a11ce840bc2054134209a50803420561486098904c2828fc239d081384d18262c134e098708044204627fe099704cd8401a101f06dd02ecc2f740bb1000f8007810cc13c1080d85a882ed416f5080b83a6820260446016c8400c2ec4217606f3037ec1bf40dd507fb856782afc1ee907f5852280034091f0047081a4110e142609c304d78264c25fa09ad0508827041faa06cf051c847c4200e099108018110c091e016283f7c056414ea0ae107ba805d20fd7001103f4c000c08d50673833981fac0da1058585aa82d4c045f119d050f4045e022e058504ec401160902004504e5404ee255e02bb04e5401ae093e0d8b0902801ac00ed00e7857682b3c045e00e70210805b402fe0295009d804e60272027f013e82acc15aa0aaf05798475a08530b9f032884b9a02c709af04d68284c142209c104e183f540d9e0a3908f88401c13260991080181724085201630512417260b92128c83d6c1eb4059e141283f1c0aec05620a19051782f742315057f864f815fc13b107df831f8470a0fb700190891800d600f2003483eac302c098e07bb85e0812ca0097004b0242827820f730bdd05ec828640f6f131d050d41a8614ca0ac10820409560d420255051241ec6214202808064c2b3c019213a283d4c2b3c01ce02bb003741e86176a0e0483cbc1fdc1776073a83c1c2e740a4e059a83c0c2b241a6e0371002f80df42479074383a18136609b204ee83bbc29d405ce033a8269c134c13b107758537829b4143e135d04ec41d8e143e09d903afc0be40e4104f185db815541b1207470278813fc0b49075d84c98284c138609af059a82d54132209ad0508827041faa06cf051c847c4200e100505358299c16f6075b85e68286a0e630cb505aa84bcc0cc505c1854782a4c04f900e18070831420b7b05bd02e081c66143e06ff8128828920ddf04310329817640da70b3b09554130616da0b6905dd81cf4098e05a48257c1bbc095e04c08367c28ec0dfe06cf038c81b4c15f60fd3037f81cc40e31074d852381d2e1fa60b33059782cb41662015300a88473c200e11f1051c828ec0dfe06cf038c81b4c0e630b0107fc405c60b8205c900b8403a60c7a12fd0074803941af21333097341cb6242e0071077582954149e11ce836ac3204143106cf85f782f9417e20b05051d81b3c15fa0aff036a41ca615c20da8838cc28ec0dfe06d3089e41c3604aa025102fc41c2e0e16070d038bc287c0e2b0a7504ec41bfe17ce0bef05fb81bfc2279) (ReplayFast.packedGroup 4 0x421c21040a660527006c831b418a20caa8420c27ac14ba0f7900a982de416e60b77059982cac192207eb06b981554206a0c9d0027832aa107b09eb050683de4140e023b04ff801a416f20b73054c82ddc16660b2b05e482f1427e20f5301288096c157a0a05031a831ac0ece10f706a2814ec08d603790634839f419220339039ac425420e9018b87bc82f7c140e023b05ec827fc00d20b79054c82ddc16660b2b05e482f141e52072b039a81cdc083e016d069883abc27e20389014a80b4420ea0251012d83d4c139e0a05031a82afc0eca0d4504f584a1c01b20c688008c066413fe0069052e83de402a60b79054c82ddc16660b2b05058004417ae0a07011d8062c141a0e5f020f805b4269a0295019283d4c061a030b055f809c605ce02cb0168827ac13aa107504e7806c60ab605fe80c5c066413fe0069000882f5c140e0bcd05058299c14ba0f7900a982de416e60a9905bb82ccc165610db04f58121418da0da7029a83e4c0afa0de304ea841f4158e02e7053a805b41eea01c1019280c340622027100c5806c2090b10db04f581f74141609ff0034829741ef2015305bc82a6416ee0b3305958394c02da032503fa827740a52127506488283c0aa2041b010ec45941939006987bc8088c043a0a0d083f8281a00230a0b05338066413fe0a5d07bc8054c16f20b7305b682a6416ee0b330595820f418da0ad10729805b4033e017903fa82774107e023b06988468c0596))
def a4 : List (Nat × Nat) := [(7,0x1fc09904a81f802a005), (8,0x7f83c01b00d1061813c09a005), (26,0x9482600b0038010006402c008), (34,0x1fc0b505281f805a025), (37,0x1fc0ad05281f8052025), (52,0x7f830c0b2049), (53,0x56809403a01840b805802a41480a2049022811006801c00c004800a), (67,0x16107f83441980c3038817009e0440200080018008), (100,0x9402a008203701780a4048008), (112,0x9402a00f206801a80c0052005), (115,0x37715f41c00c8061030014409e04e01e40d006102481100840410148088040008), (116,0x5922be835c1aa0c205102801320920450104072029), (139,0x1fc0bf05b81f808203f), (156,0x6ee2be85802800e0061030014409e04e02000c2058028010808203f01c00c0044020), (157,0xfe05c02c014808803f01e40d2049), (177,0x1fc0a604c825811c08803f012408e006), (184,0x14806b831c10e0680280124088008), (197,0xff07883601a20c806181e40e204f0268110018008), (204,0x3fc1b00d1064830c09e005), (209,0x2e014807802000e206802c014009e04b0248110060008), (213,0x1e00e0066030c10006802c014009e0440180080018008), (216,0x7f83f41820b005782b4140040), (270,0x2e00f0056021810808003e81c40d0050), (279,0x1fc0ce05701f80e206f), (298,0x1fc0df06781f80c205f), (312,0x7f830c1600a004302100e206f036813c09a040), (372,0xff07803a41a20cc064030c15205c02c0110018008), (530,0x1fe0f907803601a20cc064030c15205c02c0110018008), (532,0x5922be83841aa0b804c8258110018), (545,0xfe05b82a413208e03f012408e006), (578,0x3fc1f20f006c03441900c303080a4018005), (583,0x149042011006a02900a0030010005), (597,0x7403041600a90520264110028), (599,0x7883ac1780b005782b414802c), (608,0x2000f107603041780b805782ac11a070), (617,0x7f03b81600aa05302380fc02e), (620,0x7a03cc1780bb05c02d4128034), (632,0x10007e83e41d00c105c02dc16a0a905202800f0034), (703,0x1fc0c105f82d80fc03f), (706,0x1fc08f04381f80e206f), (734,0x3f81920c704381f80c205f), (736,0x5801c008003081700b0031), (740,0x6b829813208e044021c08e006), (743,0x7f83c01b00d106603201860a9030816009a005), (748,0x3c41d00d80648318110048), (825,0x7e83e41c20de06c034019a0a0), (848,0x2100a004401780b404802000a0038010005), (871,0xed4703), (873,0x6c031c1820b804c8250110087), (874,0x7f03a01aa0cd04c82200fc048), (887,0x3a01aa0d006483041700b504c822010e048), (894,0xfd07c03c01da0e9073032015a068), (895,0x1fc0d603f01840be04f), (901,0x1fc0f107783ac0fc00f), (902,0x68033c1940c604701840be057), (906,0xfe05701f809e00f), (907,0xfe06702b80fc00f), (908,0x1fc0d606701f80c205f), (916,0x52019006802c013c092007), (918,0x56809402a0114071034012408e04501c00c005200a), (920,0x7c03801b20d406782dc14c096044021c0b0006), (922,0x6a030c1820bd04a821810807c), (929,0x7983541780bb05c02d4128034), (933,0xed408702a812408a0420110048014006), (934,0x76a0438154092045021008802400a), (941,0xfe068833c0fc04c), (942,0x7f033c1600a004402100fc00d), (943,0x7f03bc1d40e606702b809e02f), (945,0x3f81de0ea073033815c07e), (954,0x10007f03c41d00b003f01c001e007), (955,0x3380e205e028013c08c0300178080018008), (960,0x15a01f00a804502000f2074034016007003701680a4014008), (961,0x4001820bc05a82c0132040), (971,0x3e41e20ee0740340182070), (976,0x1e20ee074033415a070), (980,0x9402a00f204902080a4048008), (982,0x2f80ed05e82000fa0710308154078035), (984,0x2c015407003500c205c02c015c0aa0500238110040014), (987,0x5201fc0cc06401f80d00580280124010005), (988,0x2900fe07883440fc06802c0140010005), (989,0x3a817e0ae055828811402a), (1002,0x1de0bf055828811402a), (1005,0x5402600d005801c00dc0600290100064010007), (1007,0x4001c20d70678324140060), (1009,0x1fc0b0056828011c08503f01e40d2029), (1012,0xd805c0280132094044015402a005), (1013,0x6c02e0140099044015402a005), (1015,0x1a00b005702781240880300178080018008), (1018,0xa481540880350148030010005), (1021,0xa481840a00410148038018008), (1024,0x3f41f00e9073032016a0ad05482300d002c), (1028,0x14806401e40d00550280124088008), (1029,0xed4148064021c0f206802a81400920420110048014008), (1030,0x3c41a00cd056828011c088), (1031,0x3c41b00c906302a4110048), (1032,0xb240a3), (1033,0xaf80c3), (1034,0xad0043), (1035,0xb24043), (1036,0xad0023), (1037,0xb9c5a5), (1038,0x3da0fd), (1039,0x3d20f1), (1040,0x32515f41740a201d008803c01c), (1041,0x5bc2be836c03c01c), (1042,0xddc57d06102880b404201d008803c01c), (1043,0x2b4030c11400a), (1044,0xddc57d06d028813c09c04902280b402200f007002400a), (1045,0xb0814009e0300178080018008), (1046,0x7f83e41bc0d806b834818c056), (1047,0x7f83e41bc0d80690318186056), (1048,0x3fc1d20d806883241860580278110018008), (1049,0x29814806601a00be05c02c014009e04d0248110018008), (1050,0x2980cc061830417a07102e014008800c), (1051,0xa681a00b00500248118088008), (1052,0x17807c02000f2074034016006e035), (1053,0x17807c02000f206802c015406e035), (1054,0x5e02c00ff07c03801b00d1064030c1000680278134080008), (1055,0x3fc1e00d106603201860b505401a00c00580268110018008), (1056,0x5242000ff07e83601a20c305c02641020490200084018005), (1057,0x29212808003fc1fa0d8068830c182099043021010207903401240800370180084018005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83d04f5805e414ce0d3105bc82fac16660b2b05f9833f405020417055e841d418d606f50792831a404e20c6d037284fe424ee09d48138c27ac1e4a0bd905008299c16f20b7305bb83de417d60b330595814cc25121287064883e440aaa0cab06a981fd4094d0199852e83de402a6001102e68283404560a990157805b4052a0325013881b0c083e019909f88280417b2072e8138c2974002205cd054c83de4141a022b00a980abc02da019f05bc82dcc16ee0beb059982cac17e609bb050382f5c17be06c1050081bac21ca0a6704f5809c41956000d03fa812ac206a0c6d020a83554009e107502518273c1f260e088138c281c17be10e504f582f5c14020b79054c82ddc16660b2b041f809c41c4a0f9708d18327209570389052e83de402a60a0d05bc82dcc16660b2b04dd800340fea1143081a831b418d60d550255409c6140e0bdf0872827ac17ae0a0105bc844dc107d0199852e800440b9a0a9907bc82834045601530157805b4064a029501c482de416ee0b33059581b0c083e018b01288096c03320bd901388173c159a05c109408273c047e1097083a4173e141a041f07bc82ccc1656030d0173827540b9e023d011f841d40a5a0e9c82e7c2814141a041f07bc808ac16660b2b05e482f14107a027d04f582af40afa0c6b022a818ac0eca0d4503b3831a401b205c70242c440420e90271820f80abc16f20a9905bb83de416660b2b011d84d34107a030b013880c32034f09cf00d8827520333041f052e82a641ef201530157805b4064a029500cf82de416da0b77059982cac14020a67011d84d341a62083d013e80644234602cb0169827ac157a01a704e7841d4106a0c6b018684a1c097a0533029383caa03170a9907bc82f1c178a0a0305e681aa414020e0109a684dca00230a9907bc82ccc16560bc705e28004414060bcd05e782f4417a60a0104ff8281c1416015705338297400d2023b02e7831b415a20e530242805b4141a029501928107c0506137303548380200230b7905b982a6416ee0f7905f582ccc16560bf300cc827fc02a60a5d00348004414020bd905eb8282c140e018b05068397c083e016d037580e24052a03250417828140e5e004d03b2835140ece0c69006c803440b8e00cd06f1841d413d60f93088041cbe140e0a0b050083de416660b2b0397809fa105f0a070505828041ef20b330595809442582072f867e82a3c047a023f0185841d40e060e9c80c5c004414020bd7050382f6414160bcd00cc827fc00d20a5d07bc8054c16f20a99086d827ac0fba018b0502809440e5d018b80088280417b210db04f581f7417ae0a07050582f34033209ff0034829741ef2015305bc82a640eae004d00c581cbe02b2017300bb80704006e0cf702be82754060f0a75015bc0b9c295d003784f582de416ee0f79059982cac18d60003055e800dc0066001f029e83b9413c9018b83ab827ac0fba0a0704ff801a416f20a9905bb83de416660b2b04d38262c17920bc50768818d40d46069b015b805b4052a018b011e841d41a2e0c91087d814e426d102b785e481d5c178a0635035183b440fba0b3305958269c056e02af09398508426d1018b84f58281c16f20a9905bb82ccc165609a704c580a0c0502041b055e841d418d60d17029c83242009b0bc905e2837420023019904ff801a414ba0f7900a982a6417920bc505338004417be0a07011d8062c10960295002682afc05020e3f012d820ba009b019907bc827fc02a60a5d0533800440316084b014a81f6417be0a07011d801a416f20b73054c82ddc16660b2b04d3827ac009a0a05012880a04157a0c6b029c833dc1e4a046d02c0844bc18d1004d80c58004417be0a0705e482f140eae0dd100cc827fc00220bdf07bc8281c0476018b03ec8054c14ba0a67042580a5417b20a9900cf80644109e09eb00c6805e403820bd3003482de416e60b6d05bb82ccc16560283014080c1c14fa0abd00d7831ac21ee0713029c8210418d20e0f094481fac141e06d90397841a413aa1035016b831b42432004d04e7845ac13b9084f84f58281c00d20b7905b982a6416ee0b3305958269c13160bc905e28056403420a05014081d5c157a0635063581a8c0d3605390426c48d408d5084b83ec82f7c140e09ff003482de416e60a9907bc82ccc165609a705e482f141a6601730834805641da20a0503ab818d41bde06a30182827ac10960f9302bb84da40a721273015d8378a109709eb03ec82de416ee0b3305958269c1a1a0cf7028d84da2060b106907bc82f7c140e023b05ec82de415320abf014080a5c031a01910182806941c1e103d00d4c1c441ea9018b87bc8004417be0a07011d82f6414ce019904ff801a414ba015305bc82d9415320b7704dc82f2c16660b2b04d18269c17920bc505068062c03521069015080aa405760c6d0421805cc02b20ed105028211c157e0421041e80a6c0726029700c88060c030201a5081e82b14159609d504e783b2c0e220a0f077680ce418d200cd01bb80d3406b20cad031a8071c0d4601e100ef84da40006000d0a4682772108f0b2b0599831b417b20bdf05bc82dcc15320b7704f581f8424860c6904238167410930f93063b4211e1ef20a07011d82ccc165600d902998149418d60cab09af833ac032a084580d08064210870b2b0599831b417be0a0705bc82dcc15320b7707bc805dc033e0295041e827ac0fc20e0f092181c441f2204a102998149426bd01a9850683de400220bdf0503808ec033209ff00348297402a60a9900b680a540352083d855f8390203530f7900cc827fc02a60a67000882f7c140e023b05ec82a6414ba006900b68067c0322029501c48283416ee0b33059582f24178a09eb03f0820f4082e1075042180a0404a2025b00d483b44140a063507ba81d9c0eca0c69042284a24250e09d5056083272108b09eb050682de416ee0f79059982cac01b20375019f827740aaa052702cf8384c18d50843859982cac17be0a07020b841d413d607e100bc82a3c157a0c6b07928210c18d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc9d064880b5c0aaa10748251c066414160a9907bc80044141a022b05ef8281c17b20a01011d829740b9a015300b680a54107a09eb03f0805e4033e0a6705bc82ddc17d60b33059582fcc18da06e503fa8383c13ba071104ea84fe413ca05150791409c615320f7900088283404560199050582f7c140e0bd90500808ec14ba05cd00a9805b4052a) (ReplayFast.packedGroup 1 0x271811582a6416660b2b00b6834c402ee01e9014a820f413d607e101388398c140a04a30255832ac26be000d019f818f403b504ab84f582de416ee0b330595838940a4a))))
def a5 : List (Nat × Nat) := [(8,0xff06c0344186005), (27,0x8c03fc1f20d106182600c205802b8100010005), (38,0x3d81b00d706181840be04f), (197,0x17007f83801a20c806182000e2068030817c09c049), (204,0x3fc1f00d106181c4092005), (211,0xff07e830c1820b0050010005c02c), (212,0x1fe0f1077830c082031), (312,0x7f83e01e20e006c83441980c806181e40d006102e015409a0490220030010005), (347,0x14e06701c40bc057027812405e00e), (386,0x4001fe0f1068830c0d205e02c013c09a0470220104018008), (387,0xa703380e205e02b813c09202f), (578,0xc105f02e01600a004302100f8040), (919,0x5c02c00f0070030c10006802f01600a004c), (1054,0xb003800f206102e01600a0041), (1057,0x2920ff07883a01a20c303c81c00b805802200a0018008), (1058,0x2980cc02f81700a004f026811c08800c), (1059,0x3fc1e20d106181e40d2058027813408e04402000a0018008), (1060,0x1fe0f1061830417e0b805482200d2028), (1061,0x14807f83e41e20d8068832018604f0268110018008), (1062,0x2000da06c03041700b005002781320920450220080018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1369075d841b400d200b5005d80d3406b20e69056d83ffc0c6a0a0707fd81a6c157e0ab7068b83f9c0f060fed0655828d4067e0d8507de809d41fb20fc307e383f2c1f9e0ff100a88012420960e0f00b6841941062073c8329c2a2416560b330634831b401a20dcb005e8016c151e0f7904d380ce40c8a0ed109b483aec20da0069005a834dc1cd204170503419161ef20339059582ccc18d20c6d00688016c140a0a8f05448269c17920bc50115850241a6e0359020b8281c0d16064309b4818aa0c770a05059982cac134e0bc905e281d5c0c6a062b032484da20a570b2b0599815dc18d20581054482a540fc20f7904d382f24178a05290292814ac0a4e0a0d0636831ac26d20abd01148281c17be053d0768828140d16063f0365818ac13fe108903b380aec28120a0e829ec2af4140e0f6d059582ccc0aee0c6906368016c141a05830547829f4151209bb06ac8007c249e00b506fc802f41b95051583f0815f4273e12888079c2cac16660c6d050580034083200f3083a801bc1aca0041064e413d613d60ba102bb814541b81030586e68281a01e309eb07bc82ccc16560ba106e08167c01e204f502ae832ac04a3004709724021e152e0a0b059982cac18aa073d036e81c4418da0ac304ea400de16660b2b05e282f0c05620d9705a3831b200671065016c8283a001b0f79059982cac1532001100668089c001a003305ee82f6c179e0bd5032e81914141610db05038280c14020c6b05028094402ae0a67055e82964010e02808019c3de4002200cd011380034153209ff00a9829740066003705418299c14020bcd031d8280c052a10ce801bc00cc13fe0a5d07bc8054c002200cd0113800341532053d011b800dc02e6030500ac8192e17a60a02811bc436c157e0bdf0503400de03820177006683de4002202270006827fc02a60a5d0019814f414fa0b7904f581f74046e0bd905eb82f3414160a07050180944006e14af067b80b9c1ce502378066827ac0fba019f04ff829741ef2015300088089c001a0b79054c82ddc16660b2b0500808dc031a07f504ee814a425a2059b05078154405ae0c9c829ec2de415320b7701388282c21b609eb0182805dc033e0295031d820d41922053d029c842aa0c770a9905eb82f34140e0df5014040c1621b60a0b04ff82a6402da0173015a80564046e0bcd0501409c613fe0a9905ef82f4c140e0a0300d5c094402b202810076c0a5402e5003384ff829741ef20153000880334044e000d00d582de416e60a99059982cac140a10a7032481d5c0c760a0706358000c157a0271086d82f640fb20dfd05008299c060a0c6d036c812ac006610bd0076827740f2a0dd503a78173e0902056588188076a0957017700ca80a1c0343017300c8c0644034202808182c2af4159e00e5001984b5402ee019500b980696034a01908138c0334214e0a07059982cac00220a050324831ac157a0f79000181d5c13fe0a5d00a98089c001a0b79054c82ddc13d607dd01828299c14ca0a4905008273c17b20a0b0255831b404e202b502ce805b40a7a04bd80bb800ca095709eb03ee82ccc16560c6b07bc814d424860e250648835ec1956055d050784d5409530345066940c1613d600cd08538281c16660b2b0008828140c920c6b055e827fc14ba0f7900a98089c001a0b7905b982a6416ee03050636808dc0a6a0da705ec82f341f26057d05058280c1bc609d5083e829d4158e04a387ba805b2060b00cd04f581f74214e0a07059982cac00220a050324831ac157a0f79000181d5c14ba015301138003416f20a9905bb809c40b3a0529029e832ac05d312db0019409c6140e0b330595831ac157a0a0504d382f24178a058102bb84da418d2062b00678376419d1023784f582de416e60b77059982cac18da053506d383e4c1bc60c6f01744089e04220227032f807860c960a148006c033403be10db04f581f7400220a9905bb83de416660b2b00068281c0cb6065705e882f5c214e0f970635827fc14060a0100ac849d400060a5900a98299c02e60cab00bb81fd4228a0c6d092182792001b00cd00ef8436c13d607dd050582de416e60a9905bb83de416660b2b011e808fc04761075074e8280424ea1097083282f54216a0cab064e8054c14ba000d056682994009e10350819801fc02da0101015a832440a6a0c6c80efc3de417be0bd901388281a035700cd000882de416e60a9905bb83de40f16078d03c3808dc035609ff00a98297403c210db05ef82f64140e01df0138c08ec140101df806682ddc15320b7305bc800440f16078d03c3808dc03560f7904ff8054c14ba01e1086d82f7c140e01df041e4078613fe0b330595827ac0b3a0ee507c9815f418d20de304ea80aec02da017909fc84b2c124e04a880efc06ac13fe0a5d07bc8054c002200cd011b81e1c15320297014a805b402e602af015d8282c17a60bd905018280414ce0191042380684060901ab800880334046e0a9907bc82ccc16560bdd05ed82f3c17aa065d05058436c140e0a030500831ac083e01570533808ec157a0a59004380662019b001105bc82db415320b7707bc82ccc16560a0d01158033413fe0bdd05ed82f3c17aa0a0b05038280c1402041f00ab8299c04760199014380a6c052e028900c68468c059602d304e7841d403be10bb02b2831b4097a0ad1052d80ac4216601ab003782afc01e20c9104f54077e1ef2022b059982cac1956000d019f8076c0ca60c6b052c84d7a03330a07059982cac04fa0283055e8094418d60181832382812019b0f7900088283404560b7905b282a6413720bcb059982cac13460bc902e68054c14ba0199050582f7c17a60bd905038280c14020a67011d809c420d202a1015480aec18da084300b980564108e0a05055f820f40842029b01c980a5c0322018300c080684034a0305081e81f4c0e4e0ac505078275406720eed06348033406ee034d06568071c03c201df0001818f418d5027180cc8282c17be0a0707bc82f641402023b05338297402a6001102e6809c41419) (ReplayFast.packedGroup 3 0x5dc02d406b20635034f8280c1c2a0a0b05dd802ea04eb057d053e8160c16560b3302bb831a413aa0c6d002d82a3c151200d106e5802540112017902c5815c40b020a9107bc82fac17e6022b013a82af418d6064704ff834cc0dca0a0108588385414160bbb0178c2f6424a10275854482a541ef209a704c58281c0d16063f0851827fc1b560e7503654065e16660b2b04d38115426d100bb8505828141bfa057d04ea829f40b060b2b0599815dc18d2005b054780254011202f5038980bc401220179005e8065c06fa00d102b8816040fc20a91054482a0c134e09a304c58261c104e1007051983de413720bf905f582fcc17fa0bc905e2826ec1da2))
def a6 : List (Nat × Nat) := [(6,0x7f8344186005), (25,0x76830c0da04d), (27,0x1a00c906181e40e2069), (67,0x8003fc1d80d0064830c0e0031), (93,0x26c12e09483fc1fa0f806c035c1a40c6061830417e0b605701e40d005601f00e006e02f0148098042016), (102,0xff07c0344186005), (118,0xb083200b00500248118088008), (120,0x9a04001e20e106182f81600ad03c8100052005), (121,0x2500ff077030c1600a804081e40e006802080c0010005), (192,0xd9064830c132056), (200,0x2c014c07003300c205c02c014009e04d023811004000c), (203,0x1b20d706182d813c097), (204,0x2c00e006c832418608002e01600a004f), (208,0x1600a605201c00cc06401840b8058028013c09a0490220080018008), (210,0x2980cc02e014009e04d023811001e00c), (213,0x7003200c205c02c015c0a004f0248110040008), (239,0x78834418605d), (240,0x1f20d906401640ac048), (275,0x7c83640b2055), (283,0x1fe0f9068830c082021), (296,0x13405a01e40aa03c01c00d4052005), (312,0x1e20d1064030c0b805802b8110040008), (314,0x7f83f41f00d906b830c1820bf05401e40d0021), (372,0x4c016008803801a80a404001900a0030010005), (376,0x10007f83c41d00cd05801bc09e02f), (386,0x160070030c0b805802b814009e020), (593,0x3200d005802801240880300100038018008), (596,0xb404c01f40b005501e00e006a0240100064028008), (597,0x4641c00cc06401840b8058028013c09a0490220080018008), (606,0xa482600b00380100064028008), (634,0x7f83c41c20c305b82d4160040), (650,0x7f83c41820b505802bc140040), (661,0x3fc1e20c306082fc1720b505802b805e021), (670,0x1fe0f8078830c1820bf05802b815005701c00bc042019), (690,0x6a02100e805c02c015408802400a0030010005), (743,0x1a80b5054829410807402e01600aa04400a0030010005), (797,0x3fc1f20de06182d813c056), (802,0xff07c03641860b605402780fa079034015805e021), (805,0x78834418604e), (809,0x1fe0f8078830c16c0a804f01f40f206802b00f805e021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x368817ac2edc1ef209a706db8224c125e0969013ac4adc094d01ef854a82afc213e0d5b05034030616660b2b0635801dc0afa09d502bb831a40b160f93054482a54134e098b010680304157e109f050383b4c1b6e0d5b034483b1c192a0b8b02374030615120f93059582ccc0aee0c6902be8275400ee0c6b0106831b40b160a9507bc82f1c179202750060838ec1ca6064502cd8282c141a106903c881e3c0f8607bd03e08339c0f2e0d67030781e9c17b201df07c64030615120f93059582ccc0aee0c6902be8275400ee0c6b0106809d418da005b02c18162c151e0a7d054a8030402f2017d09fc8486401120a0d04ee8010c08da046b001283af40c5201ee8021c15f414fa0583059582ccc0aee0c6904ea831b400b60a8f00be8022401220b150544805e4243209dd003a82e0400ee058b02b881604152a09b905fc82fac130e0bf304d18269c131609bb05b982d7c16e21067086c8166c14160551064e8444c008601e500ac80bd41ffa0a3907e883f341f920fc5091384cd4201501e585e28175201830a8907c982cac166605770634815f413aa007706358083404ea0c6d002d808240b06058b054882a3c14fa0bc705e28030401120095018f84fe4243209dd00f282dcc16be0b4507278280c0bf205fb090e40796141a0b330595831ac152a046d0235800941d7a062903c9813940e8e1401050784934141500c1854483e4c16560b3302bb831a40afa09d5003b831ac041a02750636808240b06058b054a8199408da046b001283af40c5200c1062f8079401a20a0d00f7c1e4c09ca140103c18282c16f20b63086c4079608660b2b0599831a418da005b07bc8372c03ca00bd005a80d5c03de0a0d03c9813940e8e074f03c18283c210a01dc8060c2a241f260b2b0599815dc18d2057d04ea801dc18d6020d063680824195600c1090c80df40c25020987bc801a40412069f87408281a0c270b330595832ac17020c6b003b815f413aa057706348162c152a0f7901b48199408da046b0012842e41d7a061303ab825ac0f250665854882a24178a0b7305af82d1421b20e4f05058175625920a0281b4c3de416660b2b04dd828341ab2114a8106c2cac16660c6d07bc826ec0a7205270069828341956020d06ac819141a4613f8813ac269c13160c95059582ccc18da0c6b003b815dc18d2058302be82a5404ea036905bc82dc416c605d50713811b40c4a0ec681b4c2a5400ee0b2b0599831b404ea09a704c58325418d6057d04ea815dc18d2058b02c082a241ef20e19091a8154c1722046b065582d1420ce109b090c801a428c50275859982cac18d6057706348162c0b020f9304d38262c1c760e530322848d414160a0d0237841a4004a1273075e401de0b16057702c082a5416660b2b04d38281400ee0a0d0853818ec04ea0a07034d83b44157e0abd09b4849cc0a7200bb063680da41ca606db050540da6152a058102c5801dc141a02750502815dc0c76069b08538281c157e0abd059582ccc134e0ed109b4814e40176098b064a81a7c14060c6902c1815f40baa123501b48419c08d505d584ea82cac16660c6d002d82a24152a0b7105dd811ac1416042d070a8516c19550369859582ccc152a058102c5801dc141a02750502815dc0c76069b08538281c157e0abd04d383b4426d20539005d831b424e6098b064a815f413aa0c69054882a241ef21231070c848d40aa6046b0655817542136121900bc834ca017709a704c582edc241e084c803bc28140afa09d5059582ccc0aee0c6902c18162c0b020f930547829f415120a9507bc8269c13160bc905e280da404560197013a802ec176e066506358483c0c860647031e814cc140e09ff023982afc246a059b05c081a6c212a10b903158283c1c4a04e102ab81d9c0672023d020b83274094e12af09f48016c01a203d301be80e04012203b3003e801da0ccb0369013a802ec0b02057705028065c1ef2022b059582ccc18d2058b054482a5417920bc5055e82aec01aa0a070345818dc0c7e062b04ff81d9c0f82065f0500807ac0d960bdf050580abc2816065280f5c3de413fe0a0100a582af4140e0abb05db8162c15220a89054182a5416660b2b084480924141e01eb08f2827741c4a0c9d016b834c41bf202af0703407ae13fe0a91054482a0c03d201eb00b6837e4055e0e0e832fc281c0b1609a704c582f5c1a7a06ca8329c2edc1ef20b3305958455c1c3e09dd089b841d204eb0a05059982cac214e0649013a40da6140a057d04ea82cac1666057706348160c0b020f93054882a3c14fa0a89054a83de4134e0ed109b4841b40c8a06530636802ec27f2005b0068802fc214e063b005e80a24012a021f06ec81a7c016a0089050180da405ce02830505808f4047e023b07b9841d20ca70f930595815dc0b020b3304d383b4426d206450836828140afa09d506348160c0b160571054a83de413160bc705e482f14176e053305a18194c00b600d1005f8087c157e0abd02cd811ac246a0b89055681a6c1d12063503b381ef4016a066501c2818441c3e0734805fc2cac166605770634803440afa09d5002d8160c140e0d5b07348491c141600b50501802fc1c2906538595815dc0b020b3304d383b4426d20b43029982edc140a058b07c982a5417d60bf304c58378c094e065305038356c21ca10a7092482f6c0dd506538595815dc0b020b3304d383b4426d20b43029982edc140a058b054a83de413160bc705e482f14157e0abd02cd811ac246a0b89027082ab40d3610b9031a818440f7a06648322c2ccc16560e3b07368282c1d761069015d831b40a660b4306f1402ee16560b33063682814178a0bc3005d837e4057609ff06ee8191c0c7e027587ac831aa01770b2b0599815dc18d20c6d0068815f413aa005b02c181604151e0a8907bc82fac17e600bb050780ce40c8a0653050581ba4082a0df10034834da01770a89059582ccc0aee0c6902be8275418da00d106e580254017a005b05028160c0b0209a705e482f1404ea0ed109b4841b40175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf790068802fc06720931020b846da057f058b029982a54176e01ef02cd801dc04120b2b0599815dc18d20f93054882a241ef209a704dd83aec1bfa0159017a8281c018a088d0496824ac212a12b70507830cc057e06d900b78283407120d5900688105c271100c585db82a4415120b3305958129c18de0c7707a381384141a016f0655803140712) (ReplayFast.packedGroup 1 0x17ac07bc0b36007707bc82ccc165609a70446824b4087a1095071281394141e0c9d016680bd40f260a0c817ac282c1ca60077059582ccc0aee0c69054882a3c152a))))
def a7 : List (Nat × Nat) := [(33,0x14907f836c1860c105f82e015009904481a0080021), (59,0x1fe0c306082fc0ac021), (93,0x8003681b00c306082e01520a004f0264080018), (95,0x3fc1b00d7061830417e0a003c8180052016), (96,0x7f83601860c105f82a0042018), (98,0xf1061830417e0bd05c02a414c09504401600ae04902300dc050021), (242,0x1fe0f106d830c11c04e), (245,0x3fc1f00ee06e83501980c8061830417e0a903c8160042019), (247,0x3fc1b00d70618304082021), (260,0x1fe0d806182640b2057), (262,0x6c030c1820bf05c82a014c09902b80dc05e008), (314,0x35017a0b805802a414c0950490220050014), (351,0xff07883781b00d7061830417e0a904c8254110021), (378,0x4001fe0f607803601ae0c306082fc1700b0054828013809503880a4042016), (436,0x2f00f8061830417e06802c015c070035), (802,0x3601860c105302640f2069), (809,0x17807c03841860c105481e40ec06802c0100070019), (815,0x7f837819a0c306082fc140060), (847,0xd806182640c0048)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3302bb831a40b06058107c982a3c1ef209a704c5805dc02fa017b08a384e1c13ba04a509688120408f20d610507832740d1211d9032f8280203cb00c5001282af4140e0f6d05dd801dc16560b3302bb831a4003e0f79010782aec0afa09d5054882a2413760a0d06ac803540a7a0f4500ac807940ca6004301bd80e240722063f08878084602ea01f580e8807e203cb0bbb02be82754004a0077059582ccc0aee0c690506803540a7a0f45055e8281c17be001f07bc8083c1576058b054882a0c152a0bf905f581b7c055e0d67062a81f240d96065f084482804141e0247016c8052c0e0a018d07128065424c60caa8062c0094157a0a0707b682eec00ee057d04ea83e4c16660b2b04dd811a400620467032d819640a7a0a0d04ff8356400860059815d831da00870a0d055e8281c1ef2020f055d82a4415120e4f01c48194a004b0077059582ccc0aee0c6902c5816041f260a91054482a541ef20c6b00128084405ea028305dd8010c241e053307a2811cc0c0e045500f280164094e0f47036e8393c02b203890062807d402660c90836ec37f40ecd01f5859982cac13760a0d06ac82a5406d2037304ee804dc18e10059859982cac00ee09bb07c98162c18d6002501418010c0b020577017a8483c152a0533023980794141a0d59022a83de40c0e0f4505dd808440afa09d506348160c00b600d1002c830cc0dba01f501b98387c026e1075084a8166a03eb0f79010882cac16660c69054882a24070a0389005a805bc1c9e01f503b3c3db40cc5005985068034416660b2b04dd8356400b212cb01be80da406e609dd009b813840f0501e587bc8181c0a660bbb054a8196c0db20a0700f2830ca08ab0f79030383d140a660bbb054a81b7c18ee02bb0619828340cb60a0700f2c2afc0b3601bb85c48024609c210b88021c0a0c17760025059982cac18d6007702bb831a40b06058b02be82a3c14fa0c6d022a8024416e610670021841a4057611f9039d828341406071309c3806ec0d810043801282ccc16560c6b00488118c168a0b5f05b9811540aee0c6902be8275418da005b014182eec00ee0f7901088160c0b160581054882a24152a09a704c581d9c0cb60a07055f8166c0f0e121904ee8358403ca0043072741e1e13aa0a910547829f415120bc705e28025402f20089072781c4c1cad076785b98275416560b3306368016c151e0a7d0544828341d7213f9067081cea0e6b071300444024616560b33063680a0c00ee0f7900128084418d6057d04ea815dc18d20a890048814e40a4e053b0506832ac0c2613f901be80da20c271069039a4024608aa0b2b0599815dc18d2057d04ea831b400b6028302c0801dc18d60025017a8160c151e0a7d054a811cc0122008900dd8184c20d211f90360828340e6b02bb0393c27fc17ba0f428360c280c0cb610d105038398c295d061382be829f40b060b2b0599815dc18d209d506368016c151e0091004480254004a0f79030380a0c177600770108831ac0b160581054482a54134e098b084084fe40b3612350506842540cb6065d050781b04140d0091801283de40c0e0455059582ccc0aee0c6902be8275418da005b014182eec00ee021106358160c0b16057102c082a3c14fa0a89054a8269c1316071303328281c157e059b091a82e24212a10b90507815441c0e10690354819740d820091030982c541f8a060f036dc3f240d870a3907e883f320d830a910544805f4063e0e4f050181a741c6506a9859582ccc18da09bb0506835642811066585f582fcc0cb6065906b3818961aa206e48309c3de40c0e09d5059582ccc18da005b05dd82a3c14fa09a704d18262c130e08270803826e417d60bf304dd82e24212a10b902a8832741c0e1363083483f6c146e0fb907f78337c140e065b032c81b920c1f0bf905f582fcc17fa0a3b06d884f6c1ff90455859582ccc0aee0c6902be8275418da005b014182eec0b02007706358009405ea0f7901088160c0b160a8f053e82a24152a09a704c582f1c178a04550307811cc0c260089070a81c4c14060f6d07008281c0d3a0abf091a4184e1ef20607059582ccc18da02b905dd8084415120a9501468025427f2108105068166c0cb6109505038283c1cc6023d020d833f20c1f0b330595831ac18da02b90544815dc18d2057d04ea801dc1ef2002501088115400b6028305dd8160c0b160581054882a3c14fa0a9504d38262c16e60b5f05a2843640112009500be8420424320e4f02cd8277403ca0d608141c01dc1ef20025010882ccc16560c6b02be827540aee0c6902c182a3c14fa0a8905058115405060b7305af82d9c168a120f08338436418da02b5002d8022402fa031f06d5849340bab109d083a411561ef20b330595826ec0a7205270299814ec141a0cab063683564067e02b1015fc0dd406fa12188141c427c1416058102bb801dc16660b2b06358009405ea057d04ea831a40b06058b07c982a44151e0a7d054a83de408e60607015f831b400b602b90141841d4212a0c9105bc82d8c16d60bb3084e84364193a02d106978022205070a0b015c83de416660b2b04dd80a0c059e02cb07c280b3426ce0b7904e7810ce0aa20782815cc0ad4056202b9086882832050709d5002d8282c1ef20211054882a3c14fa0bc705e280a0a05eb0b2b0599831a4134e0455089740afe0a660a9505db8166c14160f7901088275415220a8f053e82ccc16560bc705e28181c17121095085c8283c1c4a04e1064e8129c186602cd002d80ae4050702bf032d8281c047a041b018580cbc063e02830044838541e1102bf850582a44151e0f790506803440672041508db4030617d60bf3032484ea2004b0b330595831ac00ee057706348162c0b020f93054882a3c152a0f7905f582f1c179209bb006082edc241e05330236811ac004a0ebd03148189403de00bb02cd82e04057e0a0b017a8378c094e107d02708354c2172055b025c815740c220a0f09b38339c1d16024703cc8079c083606cd050340bd61416058b054a82edc05e9) (ReplayFast.packedGroup 2 0x9300be8080c221e017300e88052c03fa0a0101318197a02f70077001282af4140e0f6d00f28195c13fe015905dd83de4041e0abb02c582a4415120a9504d38262c0a6a059b00bd805cc02960a01032f81acc0d120dd70141c2e341929017b801282af4140e0bdf05dd83db40b16057d04ea807940db21251054a82aec0a6a059b0062801dc1656))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbdf07b682eec00ee0b2b0599815dc18d2001f07bc8083c0afa09d502c18162c15220a8f054482a54018a01e5032b8190413fe015900bd831b400b600cf0a1e84944270e) (ReplayFast.packedGroup 0 0xbdc092c0ce2067500f18076c1402014b078983d140a7900c5801282af4140e))))
def a8 : List (Nat × Nat) := [(18,0x1fe0c306082fc042018), (33,0x7c03201860c105481d80d005702780e0042019), (44,0x7882e01520a604401e40d2049), (72,0x1a80c305e8294138095), (96,0x3c01d20d906b830c132068), (98,0x3fc1e20d9061830417e021), (189,0x2320ff07883841ba0d8061830417e0b005702740fa07402c015c0aa0380178084032014), (221,0xd406182f414a095), (250,0x2ac0d603b01600ae055023011402c015), (264,0x2ac14806b01d80d005802b81540a0049023005802a008), (321,0x7f83681820bf05e824811a08a), (348,0xc304c81c40d2029), (351,0xf805401e40ec074034016007003701a80bc052008), (378,0x3641860b604f026412e057), (537,0x4001820b505802b4132040), (746,0x34018608c04302100f804c), (775,0x1c0c18606a), (777,0x1e20c304401e40d2029), (786,0x1f00e907303901900a8), (818,0x1fe0f107703841b20c305802a0132070), (852,0x7c030c1820bf05401f40d005802b80dc05e008), (864,0x5381f20f1074036419c0c304c81b80ae00e), (865,0xe0469f), (877,0xe04677), (878,0xff07c03c41b20d4064030c0b004e), (915,0xf1074030c110048), (922,0x25c0ff07883bc15c03e01800bc04c00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8900468283413ba00ad003e81f740cba052b02d0811ac08da014b02a98151c09ca0175074481e4c02b2075707638389a0a7b0f7908808167419220a0f03ee81f940fce0ef70083828341a2a0a06822ac062c004a0a9501968343415220a8f05d9815c42202059d01ca8283c0fce0ef701854062e004a0a9501968343400860a91054783de408aa0a07029e817ac139e0bb302b8844040b3a0393050781f9c047a030b067e83a6c03160f8482f5c0094152a0d0d05488174c2202059d050781f9c22c905d3854882a3c16660b2b05bc82d8c16d60bad04ea84364249a0311083a80b442139053d822a8281c065a0043001282a24152a0f79059982cac178e0bc301e880e54064a0dab0500814f40ae20c9d016680b5420ea110105bc8374a0ae30f79059982cac1766110102ce83244141e07dd03f381544141a0cab019c820e20a7b0f7902b882ecc2202059d06488283c0fba07e702ae814f20ae30d0d07bc82ccc16560c9d0295844040b3a0c91050781f740fce0107029ec34541419052b850082fe417d60bc705e182de416d610cc822ac0094152a032d068682a44151e0beb059982cac17e607e502ce82ecc175a0bb7085f8327413aa0c6d037380b9c094a0311018d8115423960c6a8252c0b4421590455859582ccc18da0a91054480c6c064a13f9072782834084b0cf3050240cb600860025054a83de416660b2b04d38262c157e0abb084f804dc1292093b04a38281c18d607e105dd83db40b4a02d900f783b4c1b6e0b91034a81a241d8e0d61085c811ba05b30b33059582aec18d60abf050382a441512065b032182834140a0cbd0068c0e241c9d0043859982cac13fe0043055f82aec213e0a070635819641d750043802182eb416560b330131831b413fe0025054882a3c152a0f790880834340b3a0a0f03ee81f9c1dee0a0d0185803440583033908704010e04c60025054482a5417d60b33059582fcc13aa02d90160841d40086010f088083434018b06e9071c4010e04c6004300628281205b30025054a81f742106059d055f804a4140e0043085340b0616560b33063683de4141a13f900688105406720d348131c27fc004a0a91054782a541ef20bb707a28427c2202059d06488369c141e07e503f3828341dee0339050380c2c047a01eb81e8806260766015580828155c226100c584ff80094152a0beb059982cac17e60bc505e18098c18d6064706ed837741d7601ef003bc36940dd1004384ff8009416660b2b00218098c18d6007703ee819741e261083084f833da00ef09d5059582ccc18da005b0547829f415120bc705e28283406ae13f9006880df4012a0373070a80224083e0a03017583c5c140d004384ff8009415220a8f054a83de4176e0f45084f844040b3a0da7050781f940fce0a0d077b8281c06ae030b01ca8171a004b0a9507bc82ccc1656058102bb815f40b16058306348275400ee0025055e82aec041e0a0700628282c0086026305db8055405ce01eb00c480b640b3602c100d9827fc141e0f81092682834072a041508af40b661ef2020f059982cac01ae052508be814d41956037b01b440b0600ee015500ac8162c16560b3302bb831a4004a0abb07bc8083c157a0a0700628010c0afa058305058098c13aa02e700f580624176e058107c982a3c152a059b00d98283c249a1239018f817440ba6138706f1406ce140e09a704c583e7c1a2d018985db8282c15220a8f053e82a2415060a9507bc82ccc16560b6d05e882f5c17b606bd07378375c13fe017700cf80704064a014b00ac845f40366031102cd80624106901eb80aa815f40b060b2b0599815dc18d2002500628282c04c60bb7002182af4140e007707bc8083c1f260a910544841f403ca01eb05b682dcc17b606bd06eb8378c13fe014b08be805640563017700b9407ae018a0a0b083e815f413aa015501738160c16560b3302bb831a4004a026305db8010c157a0a07055d801dc0b160581053e82a541ef209a704c5807ac0d220697034480ad4141a065b07c1814d4295e059b00dc83584228e0caa80f5c0b04018a0a0b083e805540afa0583059582ccc0aee0c6900128098c00860abd0503801dc1ef2020f02c582a540d96065f030e84224141e0f9707c280ac4141a003700f540b06018a0a0b083e815f413aa015501738010c004a0abd0503801dc1ef2020f02c582a5417f20bf30391817ec0bd60f9b032f84224141e0f9707c280ac4141a02b58157800dc13fd02b1850082a4415120a8307bc8195c1f06015900a58063402af019f00b9405560afa0583059582ccc0aee0c690012803141416026305db8010c157a0a07003b8007c1ef2020f02c583e4c15220a8f054a82f1c178a0a03084582f440d220f9b038d817e40cbe108905af8283c1f2e0f8500aa80c44061e107d00f280b041bc60535050640556140209d5054882a3c14fa0a8307bc826e41796098704d182f14064e031f019680634031e008900458055c02aa014b00328019c163609ff08ad830d40c7e10b68131c2af4140e09d50547829f416660b2b06368016c03ca11cb004a838540112020381758422a03cb107d015a80ac41f060a0c8021c031414160025055e8281c0afa09d5059582ccc0aee0c6902c182a3c152a1247050180b9c00860c6d0729805ea00870043006280094157a0a07003b83de4041e0abb02c58160415120a83054a8269c13160bc705e482edc0a6a124b07c08166c17ae09ff05008052c084a0f970124805f61a2e055f095383b3419cd004380628282c0afa09d5001282af4140e0a9509238280c05ce098b0599829f4226600770595815dc18d2058302c5815c40b020a8f04d3826ec141a0e5f06ac8035402f60bb7002182d1c17b612a905bd405ee13aa0b330595831b4286a11ca8062c0094157a0a07003b83de4041e0abb02be8275416560b3302bb831a40b16057102c0829f4152a09a704c582eec17be00c5095a849240d8e0db70954844cc01ae052b084481a2416f60cab05078325408ca1147000380d1402f5) (ReplayFast.packedGroup 2 0x1c106558092c295e0345038980ecc1bda073c803ac2ccc16560025054a8343415760c6b055f8281c0cb20b45075d807bc1b6e046d049c83b1a00870025054882a3c14fa0a89054a83de416660b2b002180cb41a1a018b022a832740bd603d1018d80c7c064a053d05bc82dc416c60bad05db8275418da11cb002d8436427f20dcb090d831ac00ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9a704c58010c141607e105dd834340b4a0abf055d804dc025e0a07063583db417be007504ff80b6403de12b506db83b4c140a0695034b81a2424260e4f06b08283c078e) (ReplayFast.packedGroup 0 0x77884f82fac17e60ddb003b837c2008700250548829f415120a9507bc82ccc1656))))
def a9 : List (Nat × Nat) := [(18,0xff061830417e021), (33,0x7f830c1820b8034016006e021), (58,0x7f83c41920c306082e006e021), (59,0x3fc1e00d8061830417c0b805402800d0048), (98,0xf807803981c80c305882a00d0048), (104,0x179064030c0d005802b814009e008), (170,0x6082f40fa03d), (171,0xa683200b00500248118088008), (189,0x1860ae05401b80d004f01f00dc060019), (190,0x8003fc1fa0e106e03481940c306082f41600a004f0248114040), (196,0x17c07e030417a08003e81d00d805c), (217,0xff07e83401860c105e828013c060), (242,0xe106181c40d2029), (245,0x17107e030417a08003e81d00d805c), (257,0x3fc1c20c303881bc09c02f), (305,0xff06183041700a903881a0090021), (344,0x8c83200b00500248118088008), (346,0xd006181e40e2069), (352,0x17107c02000fa07903401600aa038), (364,0x1b20c806182000d0058027810406e021), (530,0x10007f83e41d00c305c02640f0056), (594,0xe106181c40da02d), (661,0x1e00c305882b00d804c), (670,0xbe03fc1920c306082f81700b005001c408002d), (745,0x170078030c1820b103881a005a021), (757,0x2e00ff0618304170071034010005a021)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb850554811340f3a126301d180e9403c6105f00e38077200ef0a0d054a83de406ea0373019f804dc24ca09dc8028c006414160bdf07b68010c141a00d903f08009415220a8907bc82ccc16560bf305fe80dec06fa038900288281422fa0e4f01ab8372c040209d5063581c440a320659073f81dbc1b6e096703e6401460712038301c780f4c00320a0b05ef83db400860a0d006c82eec0fc20025054882a24152a0f7904dc82f2c16660b2b04c38268c17920077050080144026e027b09328167c045a13ad06db81b2c26de0cab04ff805b402de0e4f0635818740cee0a0f019f81ca402a6015100ad8001c020a0de500ee8029c0136136100e38383415f203b4803bc0e2406fa0a8907bc842a400320a0b05ef82eec0fc20025054482a541ef20b330595818fc045a01ef079d807f40da2024d09328167c18da0dcb063582e44195609d5073f83b3c0e22095f04b382574139e0d6506fb81a0200a3037d000c8282c17be0043050680364177607e1001282a24152a0b3305958280400a2063f00f783cec24ca0c6d06e5832ac13aa0ecf03888273c00c306f7039e401460712037d000c8282c1eda004305068036417760a91054483de417d60bf304ff805b402de072900a98054402b6005103728372c1c4609d48028c28040706037b01e982f7c01b20bbb03f08009415120a9507bc82f2c16660b2b04c3814940a660cab063584d7c067e0abb000381b2c26de059f033b8283c020a00a701d98026c1c1a1360800cc010c004a0a89054a83de416660b2b003b827fc00d2006103f28006417760bdf0028814dc0a4a0533029a832ac18d60a0d019f82af41576007502cf828140042068b01e980e240d960dab0500842b40102136f033b83164141d005180308006417be0f6d03f2801dc13fe006900218009415220a8f054483de416660b2b06368034c00a2037d00bc80c6c1b560e4f0500842b4140a10a703458283401020373018b8351406a20083818081f3201030a95059982cac082a027b09c64014600860b2b0599831b401a60061000c82f7c177607e5003b80094151e0a89054a83de417d60bf304d38262c1b960f1f00388275424b2071102678135416ba0b570027832ac1e56003f04e7812b425320a0f01a2801440b3e04b702ac81d04170e06e503be81a240f12130104b8836da00a30061000c83db400ee09ff00348010c15220a89059982cac15760137016c831ac03de053905028283401a203708027c2eec152a0b330595814540a4e0f7a800cc010c151e0a89059982cac00320bb305d682edc193a09d506368174c00b600d3068e40066213e006103f2801dc13fe006900218009415220a89054a83de416660b2b05e28499419560019029a833dc214e0c6d06358451c00f2017708e58393c13aa134105014006600860b330595801840fca109f001282a5424ca0cab00638167c00ee09ff003482a44151e0a89054183de413720bcb04c38268c141a033f01ee83274094a01010042814cc18d6008300038008406f6037f01c180e24072a110f003f80204014e016f01888006400a2004f058a8026c23350021850281a2c16660b2b0635828340fca09ff003483de417920bc50329850dc22c6035903e7841d40c56079f00108421c24c6045580bb836aa010b0b2b05998327415120a83063683b3c010a115481eec28340ab6055d050783e5c1f2a041501d980cb607a603708030c01dc13fe0069002182a44151e0a8907bc826e417d60bcb059982cac130e0bf304d18281c157a0c6b029c8149c0a66053b050681b9419560c6d019f8107c06e20d3701be80e2407260395002d8017c00c20ecf06288379c1b56016f04ea8416c139e0a01016e80c341b06072f038e80f7405f701ad017d40b760fc2071105ec81bdc0e81007780218009415120a9507bc82ccc1656007703f082eec05ba0a07055f82af424ca059f0635832ac0a720533029d8283418da033f010f8107c06e203d301be83b3c139e055b02ae8283c1dee1412816ec01dc0fc20043001282a5404c60abd0100808b41409026385dd81f841ef20b330595831ac0a32052705a2819641d76094704b0825940b3e0ed306db82e442172047106ad83b1a04030bbb03f080094152a0f79059982cac157612650655807f40cb20657003a8283203fb0b33059581f8417760025054a82aec24ca0cab02cf82af417ba0a8f07bc8269c13160f3b06db81b1c18da069503448484c17220a0f05c380d14020a054900dcc19bc00fb003f064e401de00860a910547829f415120a9507bc826e417960b3305958261c13460bc7003b801a400fa0c6b055e8035c140e07e505ed808b4140a001f0041814d40cae14e90294831b4248e069706558280c228e0159003c805dc037202010891847b402ea14af00da807f420ae014b016e8070c03090083859982cac18d6004307bc8283401060075029282772045b0bdb069d4062e0c7e06c88041c283416660b2b063582af4140e07e500218035c213e0025054a83de417920bc500418499419560543003a813e409f600ad8502802360d16062a8041c2cac16660c6d054482ecc175a0c9d04ea8174c063613f8803ec01dc00d2109f002182a44151e0a89054a83de417d60b33059582fcc0a720527029982d140a760a0d0655831b40dd2033f086e8281c083e0371069b80df4072a005b07678379c061609d504e783bdc03621074803bc010c15220f7905f582fcc00ee053902998419c0a760a0d0374837c421ba0f4307c7819840c8e0a0705e782804140a023b020f834441406039300cc401de213e0043001282a0c152a0f79059982cac134e098b05e282f0c18d60abd050381f9417b6007706ed817741de606c70364849940b3e0b47085382e440d2a06890909832ac18da0b8705078451c0a9a0549077b8020c22aa0c9c803bc2ccc16560c6b07bc82fac17e6063f032b82814141a007504ee81494018a1264803ac0d5c23090043801282a541ef20b3305958010c00d209ff003a8282c04c6007701168198418d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8187bc82ccc165600690114808ac1d760c6a8028c006414160bdf00218283401b20bbb03f080094152a0f79059982cac134e098b0028801dc06a2034d01ac839a40f9e035705028190c0c6e0c6b055e82aec157206cb09328490419560a0f012583de416660b2b06358001c067e0a0f05fc82f2c130e09a305fe82f24178a062b027c8065c1706) (ReplayFast.packedGroup 1 0x27c0df40712038d01c8845f41c9e0c6d06e580804224609d506358013c0cb20e7f0655852bc02b20c5100ba807fc036a105700a58070c1ee1))))
def a10 : List (Nat × Nat) := [(12,0x3fc1860c103881a006e021), (16,0x5e01fe0f807083201860c105f02f415209803881a00ac04001c00dc06a008), (33,0x3fc1860c105c01a006e021), (39,0xbc84601fe0f107083581a00ce065030c1820b904302100ec06802f01600ae055028013c08403801b80c00440210090038014008), (40,0x1fe0f807083781860c1034016006e021), (48,0x8003c41dc0d006682c015a070), (58,0xf804c01e40d005702a80dc06a019), (59,0xbc04001f00c306082f81600760340160070021), (62,0x15808604200d4052025), (64,0xff078830c0f2059), (65,0x10007f83d81e20de05f01f80e206f), (66,0x1860ac05401c40d806801e00e006a021), (70,0x7f83d81c20d7069031812c056), (86,0x7f83d81c20d2063030c12c056), (197,0x8003841bc0d70680324140060), (220,0xb405602a010c08403a01a00aa03c01a80c0052019), (254,0x1fe0f107083601920c306081a0042019), (256,0x3fc1e20e1064830c18206802b80dc042019), (278,0x4001fe0e106b8324140060), (305,0x7f83c41c20c9061830417c0b905001c406e018), (366,0x7f83c41d00cd06082c015e0ad), (381,0x16e07701f80de06a033017c08e02e), (406,0xbe83e010007903a01a00b0038), (494,0x7c03c01c20c306082f415a07403881a00b0038), (554,0x8c83200d005802a8134092008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115703b4802b40e7a0c55038781c440e2606e504ea83bc403fa022d032682814014e001b08ac801e4012601e30621844fc1ade0adb09294006e1ef20007055c82ad413ca0a91053e826e41796098704d1836840036002300f681424227e009d06b74029e1ef20b330595832ac067e0c6b00038279417fa09a704dd8136c014e050900548008c24c500ad859582ccc18da0cab07bc80cfc151e0c6b0337800fc139e004700248283c000e0f6d004082a4415120a8304dc82f2c130e09a3037b81bec1402024700568029c078600a900cd802ac076a126300c78486c163e02088056c3de4141e0a01012380cfc16660b2b063582ae4156a0c6d054882a3c15120a8305fc82fac17e60bfd059083ffc043e03b5056e83f641f860fc707e583f3c1fe2001d08ac801e4032a121b00c782c3c2259001d84f281da417920bc5012680074003600ac8126c26e41796098704d1835bc1eae03a108714087e14020b2b0599831b418d60a91054782a2415060f7904dc82f2c130e09a301de80efc07921263090d8063c04130a5105878384204030b2b059982a54010a0a0b03f08006413ca12430636807fc140e01b5027a832ac1ef2004f050680cfc151e0f250635843ec141e01050337800fc139e0047000382ae4156a002506868147417be0f6d004082a44151209b905e58261c134603d301bd80e3c06fa038101c180e2424c6121b0053829441eae0e4f00fe81934227e0d6f056e82b6c15b201c1039e81bdc0df60a01012380ed203830a8f053e81c440e260101804582752010b01b5002782834003209e5001282a541ef20b330595804040fc201ff05038070404020d0d0792813d421f60085028e831ac1956055d00e380cfc141e0415088d80f4c07660247012583ac2040301c100808006413ca01ff050383db4009e0a0d0040806d415220a8f054483de4026e012f009980344141e033901b880f4c06fa039501d980c5c1296024701738375c13aa0b5d07a084c2a01a301b5001281f84152a001904f282ccc16560abb0635814640b4a013700ff8281c17be0f6d00278283401020a91054483de4134e098b02aa8484c03660cab06db83d4421be0659006840706003209e50080807fc140e07e100da80094152a0b330595807bc20ea04a504e78071c1abe0abb00e0407fe16660b2b055f82af41e4a0c6a80f7c3aac1f0a072b075740406036a004f000c82794004a0a9507bc82ccc165609bb084f8040424ba01c70507807bc059e0f85016583a2c1dee0f9509b382dcc13fe0a07003482af418d60c45028c8180c08e604470331407be009e0a0d054a8006413ca01b5084f80404038e0a0f020a82ccc16560025092e832ac15220a8f07bc80c2c07a2039508a1831ac0a32059d064881f94020a141305034071e0fae11268080c427c036a001904f280094152a0b33059583274020204a501668281c20ea0abd0880807060a320c6a8080c2cac16660c9d084f806d4009e0a0d000c8279415220a8f054a83de4010a07d703f281f9c141e0a07018580ce4047a0abd010f80f44072a037101d9831ac0a46010706484021616560b33064e806d4003209e5001282a540b3a1243087d849940a3a0cab008080212036b004f05068006413ca0025054882a24152a0f7905f582ccc16560bf305bc82dc416c60b6b05dd82ecc176e0a0b084f8327418da06e902e9806bc1c720395019380cbc063603250295801a402960dab00ba806d418d60abd0077846bc140e116304ee81f94236a107480dac2f0c178a05df07bc8052c15220a83086e8191c140e0a05086b8107c02b2018d067e801de12b60e268027c006413ca0025054882a2415060a9507bc82ccc16560bfd04d3826ec0fba051b03ac8013c18d60077050382afc1a1a0cf7092181684238a0a0b05bc82dc416d60bb3084183bc421ae0c9d0034814440bd60bbd019380c94035e052b00a5836ac106a065d049a811ac09be04da80d7c2ccc165602d101668175200ef0b3305958013c18d6001904f281d640a3607dd001282a4414fa0a89054a83de4134e098b05e282f0c214e065b010483a0400ee0a0b05dd834341eda0bdf02d282afc026e012f00ac839442416123709238393c17220be1034a81a5c242603c700e083584170e0a0f00d7832ac177e0345012580ee40e2603db03e8401de16660b2b0027831ac0cb6001904f281d640a3607dd001282a0c152a0077055f833dc248605a108e282dc417660c6d0778811ac193a0511026f817ac094a0cab018e8036602021154803bc2ccc16560c6b032d827940eb2051b03ee80094152a0f7905f582ff4134e098b003b8427c1292023704ac82eec1da60db703c98169417c2069509098255c018f0d6103a8401de16660b2b06358196c13ca0759028d81f741ef20cf7092181684238a0b7905b883bc42416046b028882e440c2204df085c4013e003209e5028d8009415220a89054a83de416660b2b055e82aec140e0d0d07728429c14160bb30841842fc041e0c9d00ac817ac094a032502958010e02960174800cc2a4415120f79059982cac0086001905058013c0a5205390655831ac157a0a0707b68429c041e11470100805dc1c9d004f800c8282c177607e100218009415120a95059982cac141a00d900408013c140e0abf055e849940b3e0c6b0655814640a66107b06368031c032e007701be83b3c1b9609cf04ea81c44099e04d5025b84a6a032f0bc905e280d5c06b20a0507628116c0c5500c7800c8282c0fc20bbb001282a54009e0a07055f8499400860b33059582af418d605330795831b41956059f05068020401b20a8907bc8269c131600c7003b8361406ae041705028505c20e900d383518345a018f0b2b0599831b4140e0a0b004082eec1ef2037d01c983b3c1b9609cf04ea84a7c25320e3d05078096c082e0051811e833f2009f001905058283401020043006c82eec0fc20025054882a3c14fa0a8907bc826e417960b3305958261c13460bc707b682f7c00a2068b034881a5c140a0357003b80dec009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55b02b1806e20047003f03374006e1ef2004f050682ccc1656001904f280214141601ff0503806d409ea0cab019f83c9418d60007055c82ad4152a07e10921831b4004a0d0d028e843ec17be0f6d004082a3c14fa09a704d18262c130e08270803826e417d60bcb05f9826ec141e010503378011c007e09cf02ac815241fca0fed051a83ef40402) (ReplayFast.packedGroup 1 0x1b84f280214141601ff050381f84036a004f050682a3c152a0f79059982cac1e4a04f50921843ec18d60cab063680cfc0036))))
def a11 : List (Nat × Nat) := [(12,0x1fe0c306081a006e021), (13,0x3fc1860c1034010006c021), (14,0x7f838418607d03d81e40ee07203200e806c01e00e006402e004), (17,0x2d0150074034015407803501800b4052019), (33,0x14803401600aa050026812408c008), (39,0x1fe0f906183040d0021), (40,0xb0038010007d03081780b0055), (59,0xd0066832418608e02f813809a049), (66,0x1fe0c306081c40d0021), (99,0x7e03d41e40e406d03501820bd04f0248114074), (104,0x7f83f41e20c306081a0082021), (105,0xff07e837c1b40d706082f412408a), (108,0x12c05e82b00e206c01a80b405200c), (128,0x97030c15c06e01f00c005400e), (203,0x3781860b904c81e40ee037), (215,0x1a00c304601c40da02d), (218,0x1fe0c306082c40d0021), (224,0x9703fc1e20ef06180f8054021), (227,0x7f83f41820b705802b4140040), (247,0x4001e20c305801f40e206d), (255,0x3fc1e20c306082dc0c2021), (294,0x18607d03d81e40ee07203200e806c01e00e005c00c004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x649032e8281c140a09ff05768298404b6001f01a683e44077a0bb7064880f6c141e023d01df80cbc050210af07318106c141503bf87bc8281c003601b901da8275413fe0a61000f80ef4176e0c9101ed8283c047a059d05768269c13160e59014080a541c9e0dab0501838cc1402069d05e683254171a03be81edc3de425a209dd00038030c0072007901c640efe077a0bb70648827fc14c201b901da82754003603bf01e18283c25a2038d00618277207870a07086b827fc15da001b07bc8269c13160bc705e183964050202950727836ac1c660a0109188179a077f0a07086b827fc15da0f790144805e405020dab072c8431a077b09ff05308281c15da01b901da8275400360f7905e382f14138e00cf06e4801e405120179018d84ae41a320e4f00b6836ac13ba0a0300eb82804179a0281072c81c34141e0b63096840d36173a01b901da827541e4a124307728282c138e0b79054b82d8c16d60bb300678372421b209cf018d806bc0621025b81da827940eb20577092183dda03b30b9d02348066c037203b504ea8119c08c2045f001e82fac17e6025b095f8190c13fe0a05053080d34141606eb057782b1c03b209e502bb8167416f20b6305d9842fc21b209cf072781294074b032501884076613fe0a610506806e4076a09d5000d83de401aa0357000f807641b96124301d240ed6175a057d02ce40e96141a00d501d28372a03b30357006a8298400f2037d00bc84ab406ea01d900b640e96141a00d500dc82edc0ca6059d01c28160c1f260eb681a6c118408be046702348096c257e09ff05308190c140a0a0d00cd800f4173a0b330595826ec1a1a0f6d094483c941ab20ae107278275413ca038900bc803540ca60dca812dc2834173a019b00dc8006c08d20467022f800f41ef20a07012d8343417760f1d094483c941f260c9104ea8279401aa034d01d080e8c141e055502b180e3413ba007901be802ac067e148308ab40e8e141a00d5078e8281c1ef2041708af847fc06fa0ae305768399413fd03a18506803541ef20393014480e34141e0417088d40e361b960beb059982cac0ab6055504e7827741aa6037f85608309c094d034d8503828341ef2041f018080e4c2286115f04ee81554141d0301850382bc4083e0f7907a9847fc047e023b013dc3dcc141d025b85038283400360f7905e482f141416041f0578807fc139e0acd011b809fc1ea611ff011f808ec141e1091050083a742582025b0296828140c56039503b28351401aa09e4811bc282c159a0a0d00dc83de4134e098b01c980cbc22861165018582774141e02d501688155414020e9d02d0808d60cfe020183358325203ff0a07057882834083e001b07bc82ecc1922055102ad82774141e01e3894583c2a0373001b07bc81f940fc207e703ee81f5c140e0a0b05068283c15e211ff01c980cbc2286114108b282774138e05c504e74066e08d20b9d07bc838ec032a019b00dc81b140fc2058b03f381f740fae0a0b084f82834141e0af1064880abc23fe09ff01e783bdc0a7a0e99068a406e603da019b071d811a408ce045f001e82e741ef20b330595806e403c605a502ce82344213e08df08fc8331c15c601ff05068029c138e0de306ea83d1411960663010082f6403be0a01041e8052c052e0209010f822fc1f220711093b8383c09720e28810fc27940eca050e8104c2ff4134e09bb05de822ec09ba04da8100c07fc1ef20b9d071d811a403da01e302ce823440372003d084f8119c141a00a704e383d141196066306ea822541bc608df02d28117c17d60b2b04dd81ce40e7604b90388812241f2204dd03b2822fc0a1d01ff80cd82cac166601ed05ce838ec08d201e302ce8427c11be11f9066382b8c1e3a01b900ca800f421a20649032e828141cc6015900fe81e5c0e26071104ea829d421aa029901828435c158a0a6b0327407f61ef20bd900ef828040296027080f6c41a420fa0a0a80f1c15f413aa057704f283e4c0b0601b900cd82e7408d20e3b00ca8119c007a0b3305958378c14be00a7015c8016c15860a0d09398282c21a2065d0502847e41cc60aed06638056414ea12cf092882f6403be0cef0500406e603360e3b02348119c173a065b048882364141a059d005383e4c1bc5019b871d811a408ce0461022f800f4173a0f7905f582cac13760a0703f284afc0cb609ff0506837e4014e02af06f18375414160d67071183e4c1a1a0bdf07c88169401d60895039c822fc021608db025c8122409ba055502878283c11c607bf019c810640d9603770a078351a032b0abb055e800940b3a07e505034063e183a143a809bc30942875013385dd8307a025f097b04bb8261c16920b348094c2a6c1e95010585cf839c201a3023506ce402b6189e143a804bc354424c1004f800d82ccc16560c6b004b827fc009e00370330837c2012f0b330595831ac00360e3b001282a54134e098b004b81f740a72008502d282afc213e023705038482c246e1069032d82e440d1606950344835840152046b02378483c20da0c6d022980aec1dc100a9859982cac19560f8b07bc4025e16660b2b06358006c1c7600250547829f415060a9505f5828341bf202af015d8282c18da07e102998483c0b3a05a5063b83754157e012f0094841c4140e0d67071182f7c0e2609d5062a8022409720097064e8354c090205550796801fa006f001b071d8009415220a9507bc82ccc16560b45002784374140e0abf004282834014e0c6d02998167422020c91068681f9c141e0a0b011e800dc1dee0e5f05e78280c033203cf00aa83452014f02b903098282a010b07dd067b4013e0dc60df8800dc009415220a89054a83de416660b2b04d38262c003209e5002782834036a0085050581f84010201ff050383db417be001b055d804dc026600d106358283c0a32033902d280dc40712009d072782d140cb20c650740811ac0d9206c7021f8250c111e068906b084af2013b0a05032183b62008f0a0b07bc82fac17e609ff0372836ac26920a00800dc00640035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc9904ee4096e03b2109f03f083c741776019b000d811a408be003d05ce82ff4134e09bb032d819240cba08e505038281413fe0aed012d827940eb2057702878142c0b4a0bbd045d8136c1e72055503ca8283c0db2041d0778849bc1c79025b801e8066c003601d9084f83c740cba09ff03248281403fa065b05038398c0fc20bbb046f823ac117e025b04ea81c440afa0e3d039d8358c119e077b083d84bfc069b0b5702674096e007a019b000d80764213e065b032e81924140a025b0065822fc1e3a04690233822c41b960f91044c831ba04b700cb04ff8281c15da0f1d07bc801e405120179095c838fc03af01d700b6407660336001b02348119c08be003d05ce83de4037203b504ea807640cb6) (ReplayFast.packedGroup 0 0x3bf8934834dc02860339019f8340c141e))))
def a12 : List (Nat × Nat) := [(13,0xff06183040d0021), (27,0x3fc1920c306082640b0021), (35,0xa404001f00c806182c015a0a803801a00b0008), (39,0xff0618304042018), (66,0x3fc1f20c105f02c0132040), (75,0xf807803a41900a8), (78,0x1fe0e106182dc132056), (83,0x18609904401e40d2029), (84,0xdd06182d0138095), (86,0xb005182380fe03f), (104,0xf80700164092019), (130,0x2000e106a8334132060), (148,0x8b02dc13203600f006002e006), (151,0x21810800b), (153,0xfd078830414602c), (155,0xfd05180fc06e02c), (199,0xb005181b407a035), (202,0x7f830c1820b80580280042019), (205,0x3fc1b20c306082640d2019), (220,0x8083fc1860c105001a0080019), (235,0x2900c803401740b0055028012402a008), (236,0x3fc1b20c30608264080019), (241,0xf807002000fa07903401840b005502800d4040019), (246,0x3a4186069), (254,0xf1068832018605802b8124040008), (255,0xff07c03801860c105c02b41400710340160080019), (256,0xff07e837419a0c105f827012408a), (260,0x61830417a0b30528264082019), (271,0x7f835c1860be05c02c812c036), (282,0x7f83f41ba0cd06082fc12408a), (283,0x2c20ff07c03c01860c105c0280100068028010005a019), (301,0x3fc1f20d90618304132019), (317,0xf106e030c0f804c), (384,0xb003c41c00c303c81c40b0020), (422,0x3b817c0b0057829813e02e), (447,0x2500b805802a414c0a404401a007003701a80bc05a008), (454,0x2500fd061830417a0b8058029811006801c00dc05e008), (464,0x5841f00c306082f41700b005302200d006101b80bc032008), (465,0x2c010007f83e01e20e006182c00fa07003400dc040019), (466,0xa483c00e206e03601a00a0030), (474,0x4001fe0c105c02bc140040), (478,0x3fc1f20e0064030c1820b805402800d005802b810006e019), (479,0x8003e01860c105c02dc1600af054029c14008003c81a00c205802a810407803801800a404c008), (481,0x2e010007f83801a00c806183041700b005002300fa06802c015c080008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1d0506803541ef2028701c984ae406ee0007019c8072e13ba0ebf050740716141a0f7904ff83d140cb209c7005380dcc1912039307b08070e047e0cfc8095c00a414260253000082834080a0abd000f80d4401aa04690233800f41ef209bb0578804ac13fe00c503238196425da0d9906448271c07e60393014b80a7403da11ab01bb807ec1f1e09d5019f8073c03960a0108d184d6202570af1055e8007c01aa046902338118408be003d053080abc06e60c8901bd80e24072212bf032184ae402da01d100fd4000600de00290509811a408ce003d05ce83de416660b2b04d38262c0cb60649032e8281c140a09ff05768094c003e0363053080004019e00c304e382774176e12d10507808f4281a03ff01f980a5c053a032f072a8280c02560a0b06f4846ac13aa0b5b00cd82f34194a137904e7806b6159a030e80cdc271c13fe0a07057683de413760a0109f88052c03da016188d184d6a025709c70a02831bc1c7a00b9828283e420003065d04ff8298400520a130324828140cb60a07012982bb4157a006f0234800f4173a0f79000080ffc08160a0f0505831e40aaa09dd000384ae4050e0281011f808ec1ee50001832e827fc14c20029050981924140a0363000f8196c140e0253057682af400de04690233800f4173a0f7904dc82f2c130e09a30723809fc02be016100ac80fcc050e0291014a80a74257201fb000180004000e01d100e18071420b609dd00b6838ec25a20a0f009080f8c07be00b9058980e7411860c3506b780a9c15521045053880bf2024309b905e58261c1346011d808e804841add00b980f68284c1796098701f180f7c016e00b5058983a34055a13608037c00a41426003d07bc826e41796098704d182aec117e00cb0088801bc141a065b032481974140e0a0504ff82bb408220253000f80d8c14c20e47013f8058407e60287014880f8c257200b7056e82c8c00060007045d8028620a600a08037c00a4142601110065822fc157604690233800f41ef208e501a88101c017208d3000f801bc0cb208cb05038094c018a012b00f68029c1e860e8d054c802d405220fa28095c007c01960abb01b98322406f6039101c982a34257201fb00e6833f2018b0beb05f982eec176e0e3b0062401be0172001f00148284c06a200cb045f827fc14c2006f05d682edc1c7609d5005ec4624138d006f84ff8298411ca0f790468802e411a6003d03318007c00520a13020380d44022200cb045f82aec08d204670230802f406e6038701bd80df4070a0389095c849ec016e0dab00038225c117609dd008982b3c1132006f009f82254021604f28089c280417d60bf306f183e640dd609cf02f7803e4141e010d83788421a017b08e507bc82344017208d3001e8198c13fe001f00148284c080e035100888032c117e0469023382ccc17e609bb00f68029c055e0e8d06f18282c093600b506b4838f407d208dd073d402e617fa0029050982fcc117e08e5089d8101c06a20111006582aec08d20467022f800f41ef209b905e58268c17920bc505028190c0c8e062b0503827fc11ae0aed013f8322407e603930148838ec03da00a7015080aa407c603df01bb83a3416260331019f802e4193608bb056e8028200530469022f800f4173a0f7900cd8006c03b2109f046f82eec1e3a07e1012d82834005200bd0388804ac140a064303238281c13fe04210086836ac1402011305ec80e4c0e7a03a303788283a025701d9084f82e7408d200bd07ce815f40e220029045f8096c141a07e105dd8237c11d60f790468800f417f20bf305fe8234c06ae076f03e681f44177e08e705f181e741c3a079f034a81cf4021f0bdd0331402f603b20029045f8096c141a00eb084f83c740336001b04ea8043c025609c706e58016c017a01ad0502807e6003e01d381ab802d2035b00eb078e827541b96017901448043c158a003d03218191c1bfa0a0704ff82b8402f6042109354061e035a016e8095c076413aa0ac50014822fc1f22025b0506803ac213e0f1d07bc823440336001b02348117c007a0b9d044c83d141e8e06dd0570829d40082064304698281c0842010d06d58280417b2011301c9840ec107a0a6b086b4044e14020a0d00758427c0fc20bbb07bc8269c13160bc905e28437c22360d4504ee8283c0c56055507b9819fc0d360c968086c076404b60a0d03218281c084208d300758066c0036045f001e82f24178a0389014a83514293e08d703154010615c20a0d07bc8281402b20e4f000f80d5c02ee03890103807e4257201d301ba400a613ca0029002083c1417fa046900ec8427c177607e105ce827940aee05a5001e8066c00360f1d012d800a41e8a08cb07bc823440dba0ae1002e8283c0aaa0beb050682774067e0753080683ec41f5e0fad023383e9408c200070808840541f4e055b04e78042c01d609a704c582f1c178a0bc30562829d42036101f0086804ac08421021050382f7c013a102f0909805641c9e136f0813840ac1eea0a0100c384092021b0a75056283de4000e0ae10506803ac2286038701bd80e242076013f001c81ca41c9e0a65008983d5a00bb0a0d007583de40832111b01c480e4c1c9e009d08ff8281a008301d900148226408d2109f05dd81f84173a09e502bb8169408ce045f028980824094d002980ec811a4213e0bbb03f082e7413ca057702d28042c04b60a0d007583c741ef208d100cd8006c08be003d04dc82f2c1666098705f98268c17fa09a704dd8271c159e03bf04ea83bbc0a26050b05de822ec11c60765026d828140aa2055504e78283c08320339088d834dc070e03d301c780df40722118f002e804fc1e3e010d0089801041ade01c3011c844fc0772002901edc2bd403f503bf823480764213e0bbb03f082e7413ca057702d28237c08be0bf904c5826ec0e2208b101df8144c099e04d505de84a6c115204b7025a40efe03b2025b05068427c177608df038881994140e042104e382b3c08d207e105ce815dc0b4a010b007583c740336003d07bc8225c077d) (ReplayFast.packedGroup 2 0xb9850582eec03da00a706b48378c099200b880e8c282c17be0bbb04ff8284c1ef20bc705e280fdc0712039101ef807dc1d66015906b48280c20d20e0102fb836ac0d6601cd85ae8375a02570029050980004141a0351006a801bc08d20467001e82e741ef20abd02028094c02560a0b00e282bb4039a0c11014281afc039f023b011e809ea039b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x115701c4836ac021b010d050040746140e0a0b05ef81ffc13fe0a0d050983de4134e098b01b980e2403a20dab01308099c14020a0303658389c0cce067500ecc2d64170d) (ReplayFast.packedGroup 0 0xfdc155413ba))))
def a13 : List (Nat × Nat) := [(0,0x3e41b20c3060826406e019), (20,0x1fe0d90618304132019), (32,0xf806b032018606802c013c09203801b8080032008), (46,0x3fc1f00c806182dc13207d03401600a004f0208080032008), (55,0x3641860c104c810406e019), (80,0x2c80e404201d00d0066022009002800c004), (92,0x3841860c105f82e013208803c81c00d2037), (94,0x30c16c0a803f81d80d003801b80bc02c008), (98,0xf80618304162048), (134,0xfd078838418604c), (135,0x7c03c41c00d906b03501a2058), (137,0x5001f00e1064030c1700b5058029811008003f81a009804101c00dc050020), (142,0x1fc0b404201f80dc04401c009002800c004), (144,0x6181fc0b403f01b807000c004), (149,0x6c830c182099030815c06e019), (176,0xa603a01980b805802a414408803881700a004d02200d005c028), (195,0x2900c803781a00be058028013c092008), (205,0x14c07003301900c305c02c011008003881780b805801a00b8050008), (214,0xb803c010007103701b00a002d), (225,0xb003801ba08003081780b0055), (226,0x1f00f106c830c13208804001d80c205e02c0120070020), (229,0x78830c1820b805001f0080034), (230,0xe106e030c11e04c), (231,0x1e20dc06181840ba055), (232,0x7f03e01b20d6064030c1820ba05002000ec07003401800b005701f00e002c008), (233,0x13605b01e40ae03e01c00dc04c016), (236,0x36819e0ba04e024811e08a), (252,0x13605b01e40ae03e01c00dc04c019), (253,0x7e83e01e20e1064030c1820bd03c81d80d005802a8124032008), (493,0x15606b01ec0ec05b02c015c0a4016)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7904dc82f2c130e09a3050580abc141a065b032e8281c06a609ff01298102c15e203f3014480a54065e0a61010480d940ef2077b01d480f5c13aa0bad08e282b4c07d202b9044c803942446016d00b783d0400e2015300af8447207d309c702458378a07af0a0b05098444405c60e3b01ef80f56022a059c81d4c284c0af2057306f040826055e0a0d032e827fc14c2003d00148284c00060a0b032d80d4c065e028d014c80fcc140e0af102058094c157a064900008279408d20467022f82e7413720bf905e582cac17e603d5071d807b4054e02b9014f808240af2057302ba8275405c60ac709f380e440e4a11ef01ef837a41622035b07528023c20e20de28047c2754158e0a13017182f1c178a0e1500478380415be06af055682f8c075103d5819780a5414160a0705788102c04a609ff04f283de4178e0bc50937834cc22220a0305008275416b60bcd05d683c3c16f605f704e3829ac05ca0ad102d4840f204130001022f8279408d2050f001e800a414260003050580abc141a065b01a980cbc05320a0705788094c0cba09ff023382e741c7601ed015c8271c1baa0f0f078382754158e13e701c8837a4141e07ed0880808240b490391859982cac287102af85058000c000209e500148284c08d20467022f800f4173a0b3305958100c077e0391071d8029c055e02b5017e8271c20e209ff054c82f6c179e0f0f01a98331c13aa028d01978385405c20ac7008a80494181e039d88808283a07230029000180efc14160a1302018000413ca0469022f800f4073a03a3050380d4c15e2032f0888827540ae60f0f02858271c14be039081dfc284c069e0bf305fe81dfc0c42077281d1c11a408ce0461022f83de4257e065b04ff836bc229200eb07868283a073b0a0b00148284c0806000301a78000413ca046902338118408be003d07bc82fcc17fa038901c980e5406a612bf03218196c13fe0773053082bbc1b56111108568275406160f0f05688271a06a70a07055e803fe15e20d988001c00a41426003d07bc828140c920643032382834140e09ff055e8101415da000301c980e5423fe027d0a118283c047e023b050183a74212e0a0107b982f340e0609cf050580ad4159a030a8001c28140c860a070323827fc15da06490506800a414260405055e8000408d20467022f800f4173a0beb05f98000c141602af0375803fc16f20b6b05d68435c13aa00b9013e403fe141a0a0b01578281c15da0a61020282af4140a09e507bc82f24178a00ff01bd80e44182211ff06ec8283c0c56110101a98529a07230a0b014480cbc222209d502458125c138e0ad108e340dee14160a07050282f24178a057902b98140c13aa0ef103158444405c60ac70248837640697031f02d48022201ff0a0d050580abc140e0aed020282af4140a09e505e482f141bc600ef01b981dac0c56050b06ec815cc293e09d5005cc0cbc2221000385028191c13fe0a6103248283400520a1303218281c080a0abd00008279408d2046702308117c007a0b9d07bc8269c13160bc905e282eec017200ff050781fc4000608e1019f827740aaa05a50277813f409fe062b046b8527c052a02fd06d580cc614020f730335819fc19a902fd80f68029c1bc50003850282eec017200ff050781fc411be06490506803ac0c860a070323827fc15da0029050981014157a063d00008279408d20467022f800f41ef209b905e582ccc1656098704d182f24178a037101bb807b4014e02a101548238c0696142506ea8378c138e0f0f031582804112e09d5046b808ec02960ac5008a84e0c293e0ca301468000c000e12f700eec382c13b900ff83248283401d6064305038191c13fe0aed00148284c080a0abd00008279408d20467022f800f41ef2033908ff8446c06ee029300f68029c11c60dd504e383c3c21860f4c805cc28140c860a070323827fc15da0a6103248283400520a13020282af40c7a000104f28117c007a0f7904dc82f2c13460bc905e2802e4141e0339011e847fc079e029b014a803fc22360dab00b6805bc06f2002f0500805440ed60b0d01a58077417b2062b009581be4020f03bb01cd80e64252100ff85028190c140e064704ff82bb4157a0f7903248283400520a130202802e4141e11ff014580f3c17fa063d05f580ce40eaa0bbb05308000413ca046902338118408be003d05ce807b4014e02af015080aa4138e0dd506f18122c13aa00ff04ee83c0c090209cf05608096c0a8e010702a983d941a2a119308ec809ee13aa0f7905038283c047a0a1305fc82fcc178e0bc905e282f0c14020bd9037c81cfc1d3a05e5009583acc0e420683053582d74105612d2812dc3cf40b45023981ea8072e07ae00888095c28041ef20a070507808f4178e0bc3074e8179417c20b4f0341403fe140e0aed055e83de4141a04050507847fc053603cf011e80ce4140a09b905e58268c17920bc500038038c198201dd016280ddc0296076b0500818ac025609cf007f845a4232602c70948404ae17b20b3304c5820341c0a0a770a01402e6177606490506800a4142606430503810140c8e09ff02348119c173a0f7905f582ccc16561287063c8155413ba0d5308a184abc00df00a704e34000600520a1302348117c007a0b9d07bc801bc00020a0d006a80d4401720a0503218191c140e09ff020282bb40256039301b980ddc055e0339019f8072c1415012b85068284c140e0405055e828141ef20bf305fe82f24178a0c1108ff809f41bb20a0f011f808ec0c561097074e83dcc1402113b0381814ac0a0e1100805cc00a414260001050680d4401aa046902338118408be003d07bc82ccc165609a704c5804ac140e12bf04ff8298401720403057780abc06e6038901ca839bc1b560e4f085680744061603150568807ee26f209c680e8c3c641c7a0e17018b402e608c2045f0233811a402560a07095f827fc14c20643000f800a414260001050680d4401aa006f001e82e741ef20a0b05dd837040ffe012302cd833d4017201d101fd807ec141d) (ReplayFast.packedGroup 2 0x663055e8094c15e20c890479803bc08370f4504e3410660806046902338118408be003d07bc84afc074609ff01c480e5415de03d786d5842b4062d02af803883de41206000304858237c1776000104f2811a408ce003d05ce82f141786057308e283704280a0733039b8198c041308f302ed401c60006000104f2800a4142604690233800f4173a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b903ca83754123e04e307b181d42089b09ff07bc826e41796098704d180c5c2446016d058884fd208330f79048183a8c12160f1d001e82834069e0403079481064140e) (ReplayFast.packedGroup 0 0x8b7076101ad8113403da))))
def a14 : List (Nat × Nat) := [(0,0x1b20c3060826406e019), (1,0x1b20c306082640ac019), (55,0x1860a804c82200f2069), (56,0x1e00d90618304132019), (71,0x2f412e07f03b81c00d6067830c15c09e03e01ec0e4071035017807c026), (92,0xb083c010007f03881a00a002f), (127,0xb003800fe07103081600ae020), (131,0x17c07e034810007f03e81d00e406c03301900b80560298108044012), (149,0x7e03b01c00df06a034018604c), (229,0x25c0ae03f81ec0ee06e01800bc04c00e), (232,0x2e00f1070830c10007103601a00a004e), (238,0xc3054829406802c), (253,0x1a00c3049022810c08403f81c40de028), (260,0x1e20e8068032418c0c404c82200e2019), (284,0x12e05701fc0f607701800bc04c00e), (301,0x7a03041780b805b82d41600a70500250080034), (317,0xb083f81f80fa07883a01c00d406182c015c09c03801b40b405002600c0040008), (343,0x3641860c105782640e2019), (382,0x6182e01600a604c82200f2069), (408,0xfd078830c1820bf05b824811404c), (421,0xb883c01c00ae04001c40dc06803081780b005001f00c005e026), (425,0xb0038018607f03881600ae019), (445,0x1e00e0061830417e0b7053825810007f03401600ac050), (456,0xa7033818606e02f015c09202f), (462,0x61830417c0b805802800f8040), (465,0xbc03841b20c305b826410007f03c81a00ae019), (468,0x2fc0fe061830417e0b704001d80e205e), (479,0x1fc0f706c830c0f2057), (490,0x10006082f81700b005001fc07e02f), (491,0x5c02900e1064030c10007103701a00b00550280124060008), (500,0x74030c1700b705802bc110028), (524,0x3e01e20d906182dc13207f038815c060019), (525,0x78830c090028), (550,0xb805201900c304001ec0e407103701a00cc05802b8140060008), (557,0x1700a404001f20f207883901a80c8061830417a0b805b82c0132088043021010007f03d81e00ee07103701980b005702800c0032008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b904c38268c0b4a059b02bc82aec01d60ac501bb80e1c07ee0381009f8464423de008b007c803ec20ba03990454801ea00df0bfd00b58281c0ca20beb00158005c141a0f79050780ce40eaa0029050980fec00e207ff02308117c08ce0469095f8000c069e0bbb000082794007a0b9d059982cac17e6006f02d28166c0af20573055d803ac13aa0377056280e1c07ee013f01ef83c9c270610690372401be00520a13000b8283400560a0f01fd83de40672016b05038000c077e034f003883c741776000104f2811a408ce045f001e82e7417fa09a704dd80b5c1b82050b028782aec01d6010b05de822ec06ee04db01c380df40aa209cf0565804fc022a09d50787801bc1e8102d780148284c002e0a0d00158283c07f60f79019c8118408be04670234805ac140e12bf04ff801c417be07ff03288000c069e000104f2800f4173a057902b9815d413aa02d703598503c17220f310773847ac0cce03f101fb8280406ee014b00178076a05af0a0f050383de4134e098b036583d7c1bd60d6102ac82e340ac209dd04e78375c000e02d700a58091c267d002b82308117c08ce046900b58281c257e09ff003882f7c0ffe06430001800a414260017050680d3c1776000104f2800f4173a0b3305958125c07460489096c8101c0056057302ba815b418f209d508528387424b60cc7017b84952092f0a0701308099c140606cb0713819a40cf20b59077383d6a09130461022f8119c08d2016b050384afc13fe0071008682b9c0ffe0017050682eec0006000104f2800a414260b9d059982cac074612d90203815cc0aea056d063c84a1c13aa0e1d08528273c24b60ac105348331c14ea02f7032740e8e00e2016b050380434173a0469000b8283408de0461022f8119c257e09ff05ef81ffc00060029050980d3c055e0f1d05dd8000413ca003d07bc82fac16660b2b01cd807b4014e02fd0978849fc1baa0eb306a98155419160c9902d2822f407be04fd01fb813bc0683034101bb40e6e08c2045f0233811a4257e09ff001e83de4281603a280b5c000c00520a13000b82834069e0071078e811a4007a0b9d07bc82af404a6040500b5841a407360aed02e8811b4141e046f06d783224071206bf069983dca08df00eb007183b0208db04050129808f41966114881cdc2af4141a0467001e83d141dfe01c480b5c01c408ce0727055e801c41e3a0003001e805ac030b0bdd00fe405ae15da00170506800a41426040500018094c157a03bf01a78403c1f620faf01578119c00e20f1d07d282eec000209e502348118408be003d05ce83de413720beb05e582ccc1656098704d182f1c08d60a0f019c808f4050a03f3014d80e4c051612a308a480ddc138e0de306ea841c407d202a10154803ac01c6002d001783c441aa609d508098273c09020ac107998405c0732039701cd83ea420c6101d07d5811b4030a046f00a9805ac186a04738536840e208df0f79011e82f1c17860cbf08118180c205210190816411b6029611d9065f8181404b5046b857682eec1ef207f10a1281ce4140206f50379808ec029609cf014280dae14d20365814b80632002f02af003883c741776000300008279400520a1302348119c007a0b9d07bc82fac16660b2b032d819740fee0a0704ff82af404a60aed00fe8005c07fe0411050785004238a128709688158c13aa09cf04ee8354c158200df098981ce41baa0a01037a800fc04760a69014080d7e0516007e806fc3de413ba000704ff8281c15da0abd078e841a40db209c708d78037c007e02890055805e40146028100eac075402d9029d85dd84b4413ba128704e7827fc0fee0f1d07bc82ccc165609a704c584e0c1e621069036c848c4138e0f7300dbc518c235d0017801e801c41e3a065d04ff8000c0cb60a07055e807f415da002905098094c055e0bbb07bc826e41796098704d1809fc079e0295000b83acc0f2e0567083484fc424de122300b6805bc14020e3d00a98054402be06f1037c82754141e02ef011e846c418690017832e827fc0cb60a070576800a414260003012982af4007a027f014e80a54053203f301e7801c41e3a01fd03fb819540c9202af05dd8000413ca0469023382e741ef209b905e58261c1346001704ea838f40ae611c50937805640b4a08e50467807b402e60d9b00db843540e7203e900a982c2414de045b0152830d40f2a0b170093c0d9407cd0017832e827fc0cb60a070576800a414260003012982af4007a027f014a80fcc00e20f1d00fe81fdc055e0bbb00008279408d2045f07bc826e417960b3304c382fcc134609a704c5826ec011203e101ef81d8406b6001701af84fc424de122300b6828041c7a015300a8830d407320a0f084e83dcc284a0b4f033581b6419aa09c707778142a002f000104f2800a41426065d04ff8196c140e0aed00018094c157a003d013f80fcc00e2008901ef81d84182a03cf078e807f40fee0655015782eec08d201ed039c8005c0f2a0ac5022d8500201130115009285012002f02af00388000c0cba09ff00148284c0cb60a07012982bb4157a003d013f80a6407220bbb03fb807b426ba0f1d00fe81ce4051a03f301e781954000209e502348119c173a036b058581d840f2a045b0a0081694024e03e1004480ab4002d045b87bc82fac17fa07a50507808f41bda034701d98155c0ea10017832e827fc0cb60a070576800a414260003012982af4007a027f0149801c41e3a000104f2811a408be09b905e582ccc130e0bf304d182ff4134e09bb044c803941dde013f0285814340aea056d045d8136c0e8e0a0f007d835b4002e1391020cc29c4208d008985dd82e741ef20beb059982cac138e0de306ea841c401120a7705bd812ec1aa60747027181d3c141e1401011e837b4218603b28157c01c41e3a0bbb00018000413ca00290509811a408ce003d07bc82fac16660b2b05fe8237c1d460903015782754158e0419032d81974124207f70a0085014140e035302bc8094c08160af101f980a54065e03e101d48476c08b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d05c8801ec0cce0cd505c38097e177a050e803dc283c07f60bdf078e811a408ce0bf905f582804073601ed005381ce41baa0ded025c81c12007b00290509801c4178a000300378099c04c20bc70501838041d66016b050382f7c1c4e0a77071e8275404ca025f000b8283400560a0f01fd83de4067207ff01a782eec000209e50234800f4173a) (ReplayFast.packedGroup 0 0x15c2834077e016b050381ffc17be002b00378098404ce0a03071381b2c16b2))))
def a15 : List (Nat × Nat) := [(11,0x1f20d90618304132019), (21,0x3f81f00f106c830c1820b805b82c014009904b024811407f038015c06c019), (68,0x3e41e20c104c81fc07e02f), (111,0x7c83c41d20e0064030c16805e02c00f005a019), (147,0x17e07f03dc10007f03d01b80bc057), (194,0x78834418605802b8124040008), (219,0x6402a00d005802a813409203501680a4032008), (234,0x2900c803a81a00ba05802a8140092008), (303,0x7b02f817a0bb05c02dc12c036), (334,0x1fa0f907883201860c105c02800fe06f02c010005e019), (343,0x1b20c306082640e2019), (416,0x17807c03d410007903b01600aa038), (431,0xb082b00d803c01800b404800c), (434,0xb083300d805c028013408800c), (437,0xb083300d805c028013408802d), (524,0x2780bc05001f00c005e02000f8058018008), (557,0x2f80f507883b41a80c306082f4100061), (565,0xfd07883a01a00c306082000e006102f0160092020), (566,0x3e00fe07d03c81a00c205802b81540a0020), (567,0xfd078830c1820b805001e4072019), (569,0xb0821808c02f0130058010007), (587,0x10007e83401860c105c02dc1600a003f81800be057)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c7053c80a9422e902d7800083aec173a05190001828340fee0bbb00e6804941196010b046f83de411a20ed305c882354140e0bdf06db83c741dbe020f05f582ccc16560bfd04d38262c05ae078f039c823840f4e08db03a88283c0766054701e3845fc069d02d7800083aec173a05190001828340fee0bbb00e6804941196010b047582aec1da60a0706db82f8417220edf076a83c741ef2020f059982cac0db209c7056780394055e0089009f8050c02fe02d701a7c331c05ef0ae1072740b5e138e09a704c581a4c22fe0d6102a482774235e09ce8157c1b64138e00e50567800041d7608cb02c683b7c11a608bf078e82eec1ef2020f028c82fe417fa09a704c5826ec13aa0e3d00ac82b84119e126d03558225c17060b9305cb8144c09ae08bb04548136c0aa204b480e6c3c7400020ebb07bc8000c141a0edf010782af4030a01cd008582af400020ebb057683de400060a0d076f8083c04a601cf014280f3c05260f1d028c82f1417860e5100e68234411be08d9014e841a40db2126f04e3838f4159e00e504ea80224027d029d850681fdc1776078f0132c116c0e7101cd85e182f1400020e51055e83aec15da0f79076f8083c04a601cf014280fcc0fee0f1d028c82e741e4a140508e2815e40aea09d501328073403da007a80e7c3de4047e01ce80e6c2eec19ea0253057683de413720b3305958261c134609a704c582f1c178a09bb01f980a541b5612230727805b402de0a0300a98054402be100b090a83f0c1f8e0fcb00b583acc1e6205f709188073204cb0bbb03fb833d404a60aed055e83c741ef2020f04dc82ccc1656098704d18269c13160bc705e282f0c1376149f01f980a5400f6106909f8849bc2446016d00b7828041406015300a88057c2016121507e183f1c1f96016b0130c3acc1e6205f7091883da202d70a0104dc82fac1796098705f98268c17fa03df01f080d6c1ffe0c3507fa80e64074e0a39050783f5c01df066b07b9401ee16660b2b08f084e6a00070519000082e741ef20229000183b7c118e08e50037801ec1d760f1d03fb8501411ea11c502bc82754024a0abd020282bb403fa00ee8092c269c1316129505034046600020ebb047a81fdc1e3a006f047283de4120a022905ce8269c13160119007782bb424920a06808cc2f7c03be13ed0503403be0fee006f047280004173a09a704c5803bc123212488077c00041d7608f503fb8248400de08e5049283de404520b9d050382af41f4603cf01f9830541d66029d039e8283c123a0d14803dc01bc11ca0001076f83de40452051905ce8282c1cce0e6d0201801c4222209d502b98471423ce110103c28281c06a60a0f0868808f4079e0295019c8298411ea0f7e8038c00041cda0e670037823941ef2022905ce8269c1316032f019280d4c1d02091903fc829841cde12488037c3de40452000105bc82a5c16d60bad05dd82ecc1c760ddb04ea8282c139e0a61047a80b8c1cce040300d780c34007f052b000bc0c941b55000387bc808a400020f1b000182eb417760bb7071d82754141609c707338100c01de11f48001c3de404520001078d81464173a09a704c58000c20d6059502b58283c06720155000b800fc1d760f1d03ff8281c157a0aed011e847fc079e039308c9834540772037709f480de41bda039f00718271c1cda01ed0322827741686048b02a98151c0aa20dd504ea8273c09c20ac107b3811d414020e9d013d810fc21e9003f87bc8283c06720b3305958269c13160a0b040384dec1f2a0f9706a380de2002f000105ce83c9403720e6d05054000e0a320b9d0001823ac18e5000387bc808a400020f1b028c82e7417d60b3305958269c13160bc905e28000c140a044703178005c141e056302ad81554139e0d5304ee80cfc01c6007101c1801bc22de0a0b001f84dec1cce040304e3847d4168610f304ea401c61e36051905ce80dd406ee0645028184b6200df0f1d075d83de413ba033f0003808a41656038301c4845bc007e09c705a184abc08ea122b09b2836ac1ee5001780018281400020bc905e28111c0c5e0ee907bc808a41e36051905ce80ce407f60017003780de406ee0645007583b8a00df0001075d80554088e051905ce8269c131603d301fb80e4c00de0071050383b4c17be11250a07848c40f5e0b91005480ecc08ea08db075c81ce200e30f79055e82bb41bb213a08037c1464173a08df048680ea40b39001781fd83c6c0a320b9d07bc82ccc165609a704c58282c26f60e6708b080e54222209d508e282b4c1db90003800083c6c0a320f79059982cac134e098b00018282c26f60e6702018005c140e006f050783e5c0672114907ca80f4c0311006f850583de40ab6055504e782774159a04a5019f8038c236d001785058100c1ef20229055e8094c08da0a0f02ad81554139e09dd056680cfc01c611b702528322200070001078d81464173a0b33059583aec00060a07055e8094c080a149f01f980e4c002e01ed015d81914138e048b04ea84e0c07be003d808a800ae024a059c800bc3de41b5e114902378283a00070001078d81464173a09a704c582f7c002e0003045f823042491001785ef800041d760f79011482e74134e098b0237804340aaa014b04ee8001c067e0017092483104190a04070014c48fc03b5001787bc800041d76010d00a582f7c04520abd01298244c080a09010235808ec20d20cb88001c00041d760f79011481464173a0b3305958283c07f60003055e8094c15da08d9011e811b4238a059d0142807b413aa057901f984e5200070a0f01fd83de406720bdf000083aec04520f1b028c82e74102609b905f58261c17e609a305fe8269c13160bc705e1826ec1da61249036483b54281e0b9104688237c11a608cb00758042c17c2077301bb81a0407a608cd08c980ee407660399037c8183c0e72073d02f2828e420d20eb305a884e740dca09cf008a80464231e09d5041482e4c1e1d000185ce8269c1316045f0234800a41426000104f28000c00e20bbb01578005c0055) (ReplayFast.packedGroup 2 0x1075d83de41dbe020f028c82e7413720beb05e582ccc1656098704d182ff4134e098b00e68281c1da60ed506db8049417be08d505c882f8411a208eb046f8234c021602d700f6847841ad2078f039c83acc11c207a7046d81d44141e03b302a3815441ac204e501e080f2c079a03f908bf8273c1726047501f38331c1686039701cc852bc2332))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x13500a5829a4198e078f083481fbc055d038185dd80ffc0802012481adc3c741ef2020f05ef83d64030902d785dd80004173a08df020580492039b0003050681fdc1776) (ReplayFast.packedGroup 0 0x4d6134e098b050383b4c1daa0db700928484c021a117f03d382f841576))))
def a16 : List (Nat × Nat) := [(0,0xd90618304132019), (1,0x61830417a0b704c81fc0f2019), (11,0xb883200d005802a8134092008), (20,0x7c035010007903b01d00b805802a8110070014), (21,0x10006082e01600a003f810007e02f), (30,0x8003041700b005001fc07e02f), (31,0xb883c01900c305882b00d806802c0154092008), (55,0x7c830c1820b104c81fc0f2019), (56,0x5c41f20c306082e013207f03c81c40ae019), (61,0x5f82000fe07c83a01b00c306082e010007f02f015c07c02f), (119,0x1fa0f106d833418604c), (140,0x3e41e20c306082e013208003f81e40d005701f00f005e019), (146,0x2000f106c030c1820b805802800c0040), (154,0x10007e83e41e20d8068030c1820bd05d02e016e0b0050027013208604202040fe07803001600ae05502480b4032008), (181,0x36285f81fc0f106182000fe06e03301900bc05702600f800c004), (230,0xf1061830417a0b704c82000fe019), (231,0x78830c0c205d), (304,0x100078834019e0cd06503181880c306082e01600a004902280fe06f027013008002f), (306,0x2f810007a83c41d00d4068030c1820bd05802000e0061), (334,0x2f80f107403601a80d0061830417a0b804001e00e0061), (363,0x2000f1061830417009904081fc0e2019), (379,0x148064030c0d005802b813c092008), (423,0x52019c0c8061821810806802c015c092008), (429,0x1e20d1061815c092019), (448,0x2000f106c030c1820b805002040fe07d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57302d240f060002007f001f80ee407e6040b07bc80884157a0003028c82e7416660b2b04d38262c140a0edf076c83ba4141a137b06ec83c6c07520c890075816820773040b07bc80884157a03530790809fa05970a0b054b82dac1c76030b086b8321a007f0f79003f8088400060519000082e741d0208d907248298415da059b05bc82dac17760bb705d9838ec141609c704e7806bc007e0e8e803fc000c0a32000105ce83de4140e0e810112801fc14020bd7018e8283c048e0a0b07ca80b2c0ff200e505d9814aa05970a0b01fe8399c1ef20b3305958269c13160a0d09bd83c6c22c201fb81ca80c541d1e01fa8072c281c17ae09a704c580392048f0a0705eb8269c13160bbb03ff803960d8e05a5033a844e200ff0001050383a040006051905ce83de413720bf905e582ccc16560bf305e382b9c0296007f05078091c05960a0b05dd836dc0ffe0bdf009280e0411ae06c702d2823ac119a0be102bc815cc1dce09d505c78039403da0d69039c84e0c0e4205f100198470c119e122f050282d0c138e02bb015280ab4141a078f003d80d1c074f03f901f780eec2362135700c9403960a320bbb000182e740b4a057302b680e9c13aa0ac502bc8232c11d60abb000080e041ef202250530836ac02fe03ed01c4805e407460edf003d81b64138e00e5009f83c7c112a00f902618273a074f0bf904c5826ec115204b281d1c3de4141a032b80758446a0597007f050780004140e0e8105738000c0a320b9d07bc80ff41f2a030f016580ca4065605a302d082a5c176e07f9016b8271c141a039f81ca8450206570f9501fe83de4048e000107408052c15ce022504658233415a60d77016b40ca61c760e5f03fc81692061f0a07000082e74177607ff046f804920597057304ea80b8c158e0579050783e541ef20247000083a0402960ae70112829840006051905fc82fac1dfa0327018f80c94059602ff06d5823b40e1211a300c68273c14d60a7905d9812fc1156008a817fc38ec251e0e5e8165c0c9c06560f7905078091c02960ae7011282fe417d608d10465823340b1e11e506bb81c242346018d04ee80ae4139e0a6b07c48271a00ff0001050383a0415ce0f7901128000c0a320b9d003f8232c026a0a0b020680bfc11d202ca817fc282c140e031d03f983de402960ae702d28357c16f20b6b05d6838ec139e0c8500d7827541aee11108165c2e74000205190001801fc026a0a0b05698103411d60a0703f983de41d020225059982cac134e098b05e482f140af2057302ba815b413aa10a5017181b340d8e08d705b682f4405960aa705c0811dc0d56045702168234c0c5e09dd076f8238c01ba0a0d09bd84e720597057304ea82cac16660cc7053a815d4140e056d08528282c0fe609a704c5833541926118103d98281420ca14af0107c0ca4061d0135850381fcc0a320b9d04d38262c17760ed30a38846cc0b49007f850381fcc0b3605a105bc815d40ada10a503634000e0a32000105ce83de417d60b3305958000c141a0edf0107804d414160e6701658281c1d0207f90530801fc081a03fd017f84714141e09d502b18156c0aaa0ac704e7827741aa604a5018e82804029603a3074780c44138e01ed05a1848b2063b0bd708bd401fe059600010001828341dbe0b9d050381fe41daa0e81009a8282c1cce051907bc82fe417d60bf304d38262c178e0bc301cf82804215a0bd70363845ec0cee0a0f00aa80e9c139e052b038382b34072e124902f280f44063a109f0465829ac16ce03b3003f80d1c112a078f08ee841f40dce14c7044c84c8c13a903a7850780554140e0a0b07bc8269c13160bb302a88492413ba0ad301a2839e405ad039f80008281c1d020a0b073383de4041e014b01cf8273c0aa2055b02ae82774141e0f97000383e54068a03b3099f80f2407a208f9016b82a141069039f87bc80004140e0e8100a582984141a07f905058399c041e0beb059982cac134e098b056680b44073e056302a58157c0ab6055504ee8354c0746120701878280c22fe0e8281d1c29a405a20a07019380c74064a10c108aa8482c16e60b790737807b41ba9039f850580b44159a0f79000083a0402960a61050681fe41cce0a0f07cb8055405ae03d1019380c94076611a301a3823b40f1e107d06d540b5e14160bc705e28481c061e0efd073540b2e0002013505058399c1ef20003050683b7c041e0abd01298102c05ae0a0f00aa808f4050a03cf019780e7c05961413077e83a3c13ba09d504e381544175a057304e783c1c0359039f809a8282c08160abd00008399c1ef20003050683b7c041e0253016b8283c047a0285019780a54053203cf00aa8146416660b2b05e382f0c14020e87053080e5c139e0bb302a882d4413ba07ad0a09817941dee0de905b98331c02b20e4f08c1807b4057203e904ea40e5e14160bc705e282b34059a1207077e80c3c140609d5017282d6c1df102d7809a8282c081600010001828341dbe0253055e8399c1ef2020f028c81fb40ab6055504e782774000e02d7083e80e6c14020e8707bc8000400060a0d076f8083c026a0a0b073382af404a6040b02ad8273c0a3207ed02aa82774000e02d7083e80e6c14020acd05ce80e5c0f2611dd03ac80e7c0e06052d029580fd4065e03a901a9823640b39039f85008282c0ab609cf05668102c157a0bc705e28421c1d3a149f033580cbc1c3a111106dc80c3413aa0a03017283bea07370acd0168808ec1dae030a81cbc282c159a0f7903a281e9c0f4a0749074e8052c05a2023b00ed80cac061502d7850683de421a2078f086981e9c0f4a0749074e8052c047601db00e6c0a6c0509013587bc8000400060a0d076f8083c0a320b9d05e282f0c1d760bbb03fb8073405ae035b072880e04141e056302ad81554139e0135012980abc07070f6b03c740abe13ba0f1d07bc841a40db200df04e3806dc0219013585ce800040a320003050681fdc039a038105078156c139e055f02a583b7c1d76035b078e82eec1ef2020f059982cac0269) (ReplayFast.packedGroup 2 0x122309f8805b402de0a0100a98054402be100b090a83f0c1f8e0fcb00b583acc05de073d061a81bc411b603d188d88283a079b0253059982cac2706007b060a828320783007f0000839fc15da0b9d028c8000c079609d5001f8282c081603b901f980cbc07820253056384f9c22220f85071d807b41cbe0a0f02d2847840c3603a881e5c2eb40793))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb9d0001814641776059b0208809f4052a03f301e7816940ada057501e582754022a08df0465823ac14c209b905e582ccc1656098704d18269c131609bb012980f3420d2) (ReplayFast.packedGroup 0 0x5ae0c8a037280afc01fc157a0001073f82bb4007e0f79011080f04039e))))
def a17 : List (Nat × Nat) := [(1,0x30c1820bd05b82640fe019), (31,0x8003841860c105b82640fe019), (63,0x30c1820b704c81fc0c0019), (114,0x4001b00cd06183041780b805b82c0140060), (154,0xfd07883601860c105e02dc132060), (175,0x100068030c1820b704c81fc0ae019), (181,0xbc03e01b00c3060829813208003c81d80b0038), (230,0xaa82000c205e02e01600a0020), (253,0x5e41e00d8068030c12408a043021010007f03881b00d0050), (263,0xa783c010007103701b00a0030), (291,0x1e20d8066830c1820bc05c02dc140060), (343,0xfd07c83c41d20c806182d00bc05802480f005a019), (357,0x7803801a00c306082c410006c03081600a0020), (363,0x2e00f0070830c10007f03e81b00a0030), (383,0xe106c030c1820bc05c01c40d2040), (391,0x78830c1820b804c81c40c0019), (398,0x1fa0e106c0334182060), (404,0x1c20d8061830417c0bc05c02800e2069), (405,0x17807c02000fa0790340154082019), (449,0x8003f41f20f107403601a00bd05c02c00f0070), (459,0x170078033418608003f81f40a002d), (461,0x7802000e206803081780b0055028013405a020), (463,0x17107c02000fa0790340154052019), (465,0xbc03e018608003e81a0082019), (467,0x5fc1f80cc06502000fe07d03a01b00cc06402e01540a004e0268110084022), (476,0x5801c00d806182dc13207f03881840a0019), (480,0x10007803401860c105b82640fe019), (484,0x8003041780b805b82c015e0a0), (485,0x4001820bc05c02dc15e0a0), (486,0x2fc10007f03a01b00c306082e010007f030815c07c02f), (488,0x17c07e030c10007f03981b00b8055)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbad0250831f4245a0e6705ce83de4137602a1050780ff41f2a03470154813a409c604e709ad8166c08ea0acd006580444004e02d70156c0c84016902a9850783de416660b2b04dd82774000e00c306aa839dc1d2502a185038000c13ca01ed0000800fc1cbe0e6d03c880d9c0f1e02b904e382d0c245a0f7906f880894173a0beb059982cac17e60bfd018e84acc21a607490500827741aa6014b0003847a41abe01db047580444081a057b02b780fc40eda10a508e181b34198e08d706534066e000209d5001f839b41cbe01ed03c780ae4138e0b43091682eb4173a0f7905f582ccc16560bfd014c8066c120208d9048a8166c09c60d5308f481d4205330f7905f582ccc1656023f011d808f414020e9d050781c0425660d5280cdc2754007e040b055e8000c13ca01ed00008397c1cda079101b381e3c057209c705a182eb409420e6707bc837c4044a0a6105ce82fcc17fa09a704c582f1c178a0f53014980a6c052e0183050182d6c0326057d0264815ec0eda05f302fb81a640c460bcd05e7811d414020013091a8052c11ae040b04e382d0c13aa0bad07bc805cc1d2a019b021780d2403b50193820582af40b4a059d00858032c02220ad3009f4060e08160abd05d682e7405c2025700b9816940b3a010b04758032c02220dbe80b9c15f402460c28807dc0004007e0e5f0736807b4000609e501878244c1c7a08df018483a8c124607f7055e8073c04ae136d0a0281e4407e608c909d2400fe1ef2000100f6837c4044a000304f28282c1c7a003f040181ffc0fe207f705038283c141a0abd00e784db4067200e381a8803541d91003f800182794165601ed001f8271c16860bad0250831f4245a000106f88282c1c7a0ae107bc8089414c20b9d04dc82f2c130e09a304dd8038c157a01cf012b803ec050203cf01f980a6c052e028f014a80a2c06a20405015080aa401aa0299039d8480417b20bdd05008052c0066017307078064c02ba0a6905338060c139e1359061a811e408fa0007019f80a96013600a4814cc38f404ae01cf05d682794166609bb038883acc25d20c290146c04440b3900fb850582e74166609bb046c835a425d20dc08071c282c175a0b9d05998262c13760a070769835a417be12e9026681ce40b4a0b7b05358178c2599003f85058000403da0df105d68000c13ca0bf305fe80aec054a02ad050681fdc0f22078f01b3800fc01c603cf01f980a6c052a028b0503803ec1c46076c8145c000c13ca0a0b050681fdc0002079101b3837c41c7a0ae107bc8089414c20abd00e78095c02d608eb00888232c082203df07598370c24020bd9046d828040296108d00b9405ae14160e3d012b8073c000609e5050681fdc0002079101b381e3c1ef20df1011282eb4173a059b01da8501402460115039c8480417b20eb30500847ac02960a0f09688434c0e92117104ee40456039e0f7903d28283c07fe0ded01a38062201c7000106f88282c1c7a0ae107bc80894175a0b9d008a8049401c60abd00e78095c0e720bdf014040456000609e501b3838f417e60bfd055d823ac0eda00fb012b8045201f70bad000082e741ef20b2b04d38262c140e0db7076981a1c0c460475000982e2c26ca0dc5089281692007f000304f280d9c141607f70000837c41c7a0ae107bc80894175a0b9d04dc82f2c130e0bf304d182ff417920bc505b9811640e720dc303cb837fc0eda003f01fc80fcc01c60abb00888238411b608d303198235c02be0a07076981a3411aa07a3050780e04076603bb007d835b4002a0a7308214057e15760115820882364293d00e382cd804940f4a0abd00e78095c141e007f81ff80a12007f07f7071e82eb4000609e5000082e74007e059b0a02804940f4a0123012b847ac141d003f80018279400020bc905e28044411a60633046b8357423d60411050781e8c1da50003800081464007e0115071d807b41be2000304ea800b41ca602bb050581fdc1419002d84e382d0c07d10003803f8000c0a320b9d0016822c40781007f808a801fc007e041307bc80884157a000100b58282c02be07f9072f400b600fe0001008a807b41be20aed001f80a64065e002d050582b1c05c613e7072f83b7c0fda025301c8837a4141d002d814680a2c0726029b01e7801fc0002011500f6837c415da0a61071d800fc08260f79011082af40006051905ce826e417960b3305958261c134609a704c581ffc0fe201cf03fb81f84141e0a0d09bd80ce41e3602a1015480aec0c8a037704e38124401d600e30016800bc168612af02d1827740902047902bc815d40ada050104e783d9408ea0ac10218810b4197e0cd500a98052c155a027b08d880eec233e12f706b680f6406f30a7108224045600fe003f020983de404420003028c80004173a011501dc80e4c065e03c104ea80f9c0fe207f705078283406720f1b01bc40f9e14160e6701b940f06175a10fe81dcc01fc007e041307bc80884157a000100b58282c1cce015f03fc81fcc0d760a0d0507811b41dd1016b875d81ffc02d50115803f800fc08260f79011082af4000208d9008a8057c14160ebb00b5c073c15da027c80afc399c07710115801f816640b22007f0209800040726028901978045414160ad306178280c1cce037301868057c13aa02e50783837c416b609c705308499c099d015f8505830bc14060beb05f982f1c178a037304ea80c3405ca0f07037382d6c179e05f6808ac1fc40fee03a30507400fe1ef2007f011082af400060519000082e74007e03cb04ea8057c15320b7902cd823ac0822011500b58094c04fe03f3019780f3403da037301ad83aea06e71111050540bbe141a00eb0885405ae00fe0b9d00018146402be0b7902cd810440b4a0a99001f83de40442000105e482f14140a0edf07748111c141a0dd9031783c6c182200eb028180e4c02d5015f801f83de400fe0221055e8000c0a32000105ce82f24178a0e7f057680f04177601cf02cd816940822027d01c98057c140a0edf0223828340c5e0f1b00758140c02d5) (ReplayFast.packedGroup 3 0x693032f0150811e4139e030981cb8280405a7014b08d140a861ef20a0f011e82af413720bcb059982cac130e09a304dd82774000e00c306aa80d14014a003900518447c015e009b000a802c40206112106b68093e049e03e280cdc275401f601ed001f80ae4138e0b43091682eb409420001072f839b4000609e505ce82fac16660b2b03c880d9c03360a07015083e5c063a0c850959819ec14020b6d05e88354c0d9a0cc708f48156c1abe08d703e280b840222040d0569822b4098a03df025f80fd405a612068150c066c140e000304f2807b4000209d5001f8397c1cda079101b381e3c01f60b2b015c8271c1686))
def a18 : List (Nat × Nat) := [(1,0x1860c105b82640fe019), (22,0x74030c1700b705802bc132028), (31,0xc306082e015e09903f81c00d2019), (63,0x16003f81f40c205e02e01600a0020), (113,0x16107c02000fe07903a016006e019), (125,0xf106183041700af04c81fc0d2019), (138,0x17c07a83c41da0c306082f40fe061), (175,0x16006082640fe06102f0124082019), (181,0x5f82f8154074030c1820b805782640fe0780380184080019), (185,0x1c00c105f82bc10007f03b01b80c205e02e016006e020), (193,0x4001c00c105c02bc13207f03b01c40c205c02c013c06e019), (201,0xa004001820be05c02c014007f038818406e019), (205,0x100061830417009903f81a405c019), (295,0x17e07f02000fe07a03b01840b603e), (325,0x5f82f81540a403a01860c105c02bc13207f03c01c00c2019), (326,0x10006082f81700b005001fc07e037), (332,0x2000f907403601860a905281e00c205d), (336,0xbf05f026811807f03f01860b4054829410007f03881980c806102c00dc032008), (338,0x13405a01d00e603801b80d4048014), (340,0x4001f80c306082e01680a90528280100074036017006e019), (342,0xb882d80ec03e01c00dc04c016), (361,0x14c06601c40b8055028013409202d), (375,0x17807c030c10007f034015c082019), (388,0x1700a603c018608003f81f40e205c02a814009202d), (420,0x5f82f81610a604d02300fe07e03c01860a905282000fe07d03881980c806102e01600aa05002480dc032008), (441,0xb803c018608003f81a00a002f), (444,0xb082780bc03e017808003e016), (480,0x3041780b805b82bc140040), (499,0x170078036018609904001fc0d002f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1507bc80884157a0bad00018279400020b9d04d38262c17920bc5012e8048c01be123105f08234411d601110208833f407e6018d050083a1c14c20aed046580a5c14160e3d05ec8233c24de06ad035882df4088206830317817a406ce0d5d039e40a5e000200a5006f8269c1316001505ce82eb42462018d050083a1c15da025d07bc80884157a01230208833f4065e0293047582f84000609e505e382f0c032608df0569815ec1b8a030b035682d3c11b6028b85e681792031b025d07bc8088400020abd00918104419fa032f014a823ac11a20be105e382f1415d208cd00c681a1414160b7d056981ab4061a0c2f05ad81c7c0bee0bcf04ff829841a6500df800082af41ef202210052809740246001505d68000c13ca0b9d016782ba405020293014a8037c0066028b050583aec1e3a029701c0836ac080a0a0f05ee8328414190297878e83aec157a0f7901108048c178a0bc309f882f741e6e0e51008140a2e00660bad000182794173a0bf905fe8064c1d1602d102be815bc141e09cf02ad8166c0f6608e70096c2f8c0f3500df855e83de4044200a500008048c15d20281019780054175a0b9d00968283c01be09cf02ad8166c0822018d06da8282a031b0f790110800041d760f1d046584fc201bf012d050782af41ef2022100528000402460ae9014080a54053603f301e780054175a0b9d00c68101408160411050680a2c1416059b096881b5c0ac600de80c6c29a415d20f79011082af4031a039b050540636157a0f79011082ba405020297075d83c74029613f1047680632025b0abd07bc80884014a0001009182ba40502032f014a80a5c079e0293000a82eb407fe012d01708273c03360a6901768282c11f60f87075d40b86173a031502ad823a40b35012d81ff82af41ef2022100528000402460ae9014080cbc0726001505d682e7402aa059b01d182394025a02e1046f80c2a05c30abd07bc80884014a0001009182ba405020295014d80fcc079e0a0b014583aec1e3a02e0818ac0ffc15d20abd00018279400020b9d07bc8345407661413050680d1c13ba078f02a88166c0196011106bf804fc14160a8b075d80bce0dae0d328176c0ffc157a0f7901108029400020123057480a04065e0295014d80fcc079e001505d682e74033600f90505834541d760f1d050680a2c05c306d709f840b3e00020abd07bc80884014a0123000a82eb4173a09b905e58261c13460a01084d83a741d0e0dfb053080a04079e03f3014d80a54065e01e9050780ffc047e0a0b071e83ac41bda09cf08d8803e41a2a03b301db828340516034301cc81b5c02da016f03948054c0593015b061a403e602aa00f902cd409fe14160a6107bc8088413720bcb04c38268c05e602ed06e18040c0dae016d039484fd2047f01e9050783a7414020b33059582f1c17860e8b00cd8273c16a206f702f380c54179a14d080f4c3a74212e0f7308328273c1416016b8566835f202470f79011f808ec047a01cf05008426c1d3a0a0f0505837ec0e02106502058273c04fe0acd065b40296002a0bad00018279400020b9d07bc8240411b2059b02ce815ec014a023f011d808f41402109b050782f5c1c3a1095036881a1c1d8e04748052c000c13ca0b9d05d68005411b2059d0091815ec0b3608c5067a800041d020aed05308392412360f7901108269c13160057048c802940d6e025d00b5836ac04da0dd7050182e3422fd016b857683de404420abd05ce80f1c07da01e9014a80a14081603ff0505805ac141e128702aa80b0e055e09ce8136c3de4134e098b06d58393c1bae0a0505c683132014b0e8105308392412360f79011082af40136026d00528245c06c60ec48136c102c07fe0a0b050782f7c214a06d08052c095c15da0f7904dc82f2c130e09a3014280fcc052a03df06d5805b40e5202f301768280402a60151061a82f5c0ce613bf05074026e14060bd105ad8389a00af0f79011082af413ca0bf305fe8283422760405087480e4c050a026d012983b12002b0f79011082af4000609e5000082fcc17fa0057000a83a04123607f903f981aec15da0a0d089d8283c08da0ec4802bc104c1ef20221011f808ec047a01cf05008426c1d3a0a0f0505837ec0e02106503f68273c141a0acd069c843a2002b041307bc80884157a0bad00018279400020015008181bb41b9e07ed050583d4c141e03cf01f980a1c051e029501978015c13fe0ef7037083a3c138d005786e781bb408260a0b03f68283c22ca09cf03ee83de4044209b905f582f2c16660b2b04c382fcc13460a61017080b241f0a02cf06f480b0c1dee00a305b68331c02da016f037382b440e52015300ad83e24209e0c3504ee80a8400ae009b019a8001c018600a48170c282c1ef20b3305958269c13160e8f018a8271c05c2137903708280c1b5602df85e68280202070f79011082af4141a0eb90874837ec0163039307a94005608260f79011082af4000609e50000837c415da0f5301c980054141e07ed0057c43a414190015855e83de4044204130000837c415da0f5301e780fcc05360393014a80d24065e001504e382b4401460d7d075180c5a01470b33059583e141bd2073709c540056157a0f7901108104c00020df1057683d4c079e03f3014d80e4c052a0349019782eb41686001506ea82b4411420edb074740056168604130000837c415da0abd07bc808841ea6032f01e780fcc05360393014a80d24033609cf014780a1c05260a6105d68000c13ca0b9d04dc82fac17960b2b04c38268c17920bc5023c811f413ba0007006180d141d2200a5095c800e4014601b9005782814002a00b10224805540206047503198168c26ca0dd90745805cc07c602df06b680dde02a2104881a4c104c1ef202210001827941416028b03fb843a203371165056683a8c2441003f84ea8000c13ca000107bc807b41be20a610112800fc1cce0e5f015380ae4053e09c705a1848b401f6019b020781fe40fda07dd05038283c157a023d07a980f3c07e60287014b80a3c0691) (ReplayFast.packedGroup 3 0xa6e1ea60a03071e80a54065e0b5b07008282c1c4e071f018682f3c15160d3304ff4063601be0a0100c68095c1406027f85ad838c2031b0a01000a82e74134e098b01678063407fe04110507819ac2391018d855e83de4044200a5000083a1c15da0123014080a5407e603cf00018279401be0297000a82eb4173a029b07418282c1c7a0bd907598063404fe073d02cd81eac0df203d0814dc2af4175a0b9d00b98167411d60e5a814bc2f24178a036301b383b0a031b0abd07bc8088415da0001009180a04052a029101f982984000609e505e482f1411d600cb00888232c24de0a05031a818cc06ce002701f1830a4016e0b23013f4037e014a))
def a19 : List (Nat × Nat) := [(10,0x2020c306082e015e09903f81a00c2019), (31,0x61830417009903f81a405c019), (43,0x7f03e01c20d806182d80fe06803081700a0019), (77,0xe106f030c15e04e), (81,0x2e010106182000fe07d03881b40d0030), (82,0x1c20c306082e015e09903f81a00c2019), (87,0x17807c030c10007f034016006e019), (88,0xbc838018608002e01600a0020), (111,0x1be0c306082e015e09903f81a00c2019), (124,0x8003041700b005001f407a02d), (129,0xf807483801b00c304c82000fe068030817006e019), (145,0x1c00d806181fc0d006102f01740b0020), (150,0x3f81f60f2075037c17407a), (181,0xb803c00fe07103601a00a002d), (198,0x1860c105c02bc13207f0340184098019), (205,0x17006182000fe07d03881a00a002d), (244,0xb803f41b80c303f81a00a004c), (287,0x17006e030c10007f03881a00a004c), (310,0x5201c20df06e03201860bd05d02780d0058028013c092008), (319,0x1bc0cf066830c15e04e), (325,0x3b019e0cd065031011804c), (331,0x1bc0d806181fc0ee037), (333,0x7003781940c606182bc10006803081700b0055028013809a020), (353,0xfd07c83c41d20c806182d015805e02c0124078019), (356,0x3901a80c804f024811c084022009002800c004), (367,0x68833c18604c), (377,0x5201f20f107481a00c20550280134092008), (443,0x16107201d00d80680328154092024)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2703fb814e41776003f008f80004173a0f7905f982ff4280a1401067a81f1c0b12076d05be811041bbe0475047f81394217100b780018279406ce0f91001381fdc0a720bbb001f8047c00020b9d05f982ff416860de30453822640eda1405067a8227c015f0ddf02c4401be004e003f00018000411660e5f072983e440a72006787978271a004f003f0001827940002003105ce83de413760a0b073382b1c004e0e3b00f68397c1ca60df1029c8271c14c202a7014f82d0c093e0de307c8822dc116204cb02ce84404117207f905078281c157a023d013e80f3c07e60287014780cbc054213e7045780b3426b1003187bc80884044a069e8013c000414160e67001f83de4004e0e8107438281c14020abd011d8102c04fa032f01b94009e007e0a0b0563800041cce0b9d0530801bc141a0539001380c9407ce0fa106be8102c07fa0a0705078129423d209ce8013c298400de0a0d029c800fc14160ac700008399c173a0f79001381ff4081603fd02068281c141e031d08f482804139e0dab016882f6c1afa120b0017c0c9c23ed00278530801bc141a0539006f800fc141602e30563800041cce000304f28047c1ef20bf9059982cac17e60bc705e280dcc0636031f00138472c00b608a709c38226c1c5607250501836ac14ee02df02fb4009e00020a0b0733800fc06e6032f00018298400de0a0d029c8037c1f2209e505ce83de417f20beb04d38262c138e0b4305db8129c1bc606e1096b836ac02da0a0100a980544004e00cb0061800bc006209dd07cc84b44139e0a0f016681c1c1d3a024b07a981fe4251e066d033384adc248a04748013c0c7c063603f5000183e44141a003f04f280004015e00650013807c400ce02968032c0b8c158e011f08d580f8406ba036301b08022c00ca00b58536808e2011709b905e58261c13460bc50045402be138e0bb70506814e4168604a7001f8000c13ca000105ce83de417d60bfd0483823ac03720da7064881f1c071a0793050780296068e123a8013c009c04ce0067812e845dc140d0027819780fd4007e02e305638000c13ca011f000082f24178a00670502818d4004e075701f24019e00020e67012980d4c1cde00a48013c0c7c064209e504dc82f2c130e09a305e482f1403e606330013802d4016e0065003382c8c01170d41061a805a416320071853a8022a00df003f050580b8c00020e67000182794023e0bc905e280d4401aa040301b9847d407ea031b029c801bc116a0071049280f7c1b960f9105028243c168608a509c08378a007f000304f2800041ef20beb05f982f1c178a09d5001f8035c08ca05390293814cc141a09dd04e3808a406a2033f052f8029c06ea038901ca802bc141606e907338100c15a20df10186845cc05ca0a0305ad817dc02ff0bcd05e7805be1b560a008057c00fc0a6609c7052f8000c13ca00d70293827740a720a0d02328029c1ef2022901a880cfc06ea037d07678273c0726038901c78275400020ebb071e82b84015e0a07055e849e2015f0001075d83de4067e022903ff82f7c033e014b06d5823c411de11c10769400fe13aa0bad00018279400020b9d07bc826e41796098704d1800fc002a0a07074082984044a00af050082f5c063a0a0f006f838f40ffe012506db83b4c07020ae1013482aec11d600cb00888232c17c208d5033a837140b4a010b00cf8273c0bde017f01e280fac02da016f039484efc02a6015100ad830d4058e01fb81cc80eda033f0a0105e382f0c0dee0c0c806fc0004002a0a07005782804063a0a0f05eb83de41d02022505d68000c13ca0b9d04d38262c14160e67085680ff4014a00df03638492417c20675055d8032c02220ad306e2835f40b4a0323007bc042c1afd00df835a8037c072a023e8057c3de400020015050383a04044a0a6105d682e7416660b2b04d38262c15ce019f00578201401ee0a0b01fe81034031a0a0f02cd8167419ea124909188273c2422057b05ed81294159a0cc70136804fe064a0d7c807bc281c100a0f79000083a04044a0bad05ce838f4024a0ed301c0809a4080e0131046582f84141e0a0d0a38837140b4a0d5f02aa81e9c139e02af03c7402be033e0f79000080054140e0e8100a582b9c044a0a6105d68000c13ca0b9d00fd8282c0ffe0bdf009283b4c022208cb04668092417c20dab00bf80e2402f200f7054282b3c1a6209c700198364c015d00f784f28032c15760001074082984175a0b9d009f8042c0b4a057b02b783714214a0b8b0507803dc13ba026b02798225421860f1e8135c2ff4134e09bb0938407ee033e0001000a8281c1d020ae707bc8089414c20bad000182794173a0bc705e280c3c03f608cb0569836ac064a030d061780b941de901fb857383de4044a0a6105038269c131601fb04e781294159a030b01ca80c9401be141f06d5407ee15ce0f7901128281c16660b2b04d38262c19060a0f07ca809ac01be06b900fd409ae140e0c83050783de4134e098b02cd8492402aa055105ed83df41ae9019f87bc80004002a0a0707408052c15ce0225053082eb4000609e505ce836dc01360a0b005282f6c17ae0dab01c48067c064a00df06de80924234609cf00c6836e4150a0ad3041a8166a031b03fd02068320c141d01838506805ce080610e8806fc1fe4100a00ae8052c0004140e0db7050583a0c1ef20e8101128000c13ca0b9d0364848dc0fe6080505068283c21d20f9506dd40056000609e5000082e741ef20abd011080054014a00df014b8063404760ae9013580a0405260295014d839fc14c2014b0699805d403060a0305ad805ca03070001073f823dc000609e5014b83de404420bf305fe82f24178a0bc300c18056414160a05031a839442275029b855e83de4031a023b01108029415d200df013580a04052a029300008000c13ca0297000a82e7416ca017300c18282c1d760f1d00c9c2f741a65017387bc80884157a0bad05e382f1414060e3d02f98282c0e3e040b00b98064a04d70ae907bc808ec178e0bc501358095c0535) (ReplayFast.packedGroup 3 0xdf0b2b05f982ff403da006f00a8828340a7207f7006f803ec2706079105ef835a406ce0dff039081db4238608d904848501419ea00ae80a8c0004004e0ebb000180aec0c8a09c707c8814cc01f500df8037807b4004e0bbb000182794007e011f000082e7417f20b33059582fcc17fa053903fb803ec27060f91032281e3c0f220367005b8271c01be1405067a8035c0f8e058905b982d7c0eda0b9906ef81e5c1c4e08fd03904037e000609e5006780d9c00020027075d8281c15da01cf055e800fc023e003105f982ff417920bc50475810440eda027d06148234c0522025d0883811240c6500d780018279406ce))
def a20 : List (Nat × Nat) := [(10,0xc306082e015e09903f81a00c2019), (19,0x1e00c306082640fe019), (23,0x2e20fd07083740f807102a813409202d), (24,0xd806182640b2019), (31,0x1860c104c81fc05c019), (50,0x2fc12e07f030c15c08003f81c40c805e02380dc05e004), (51,0x3e41e20c305c0298132028), (55,0x7883a81b00c306082d81600a004c82180fe06901f00dc05e019), (56,0x9702b80dc04f01f00c005e02a), (69,0x4b81860ae03d81c80dc066032015808e03e01800bc00c004), (82,0xfc07a83c81c80d405e82940fa055), (90,0x12e05701fc0f607701800bc04c007), (91,0x1f20f7074030c1820ae05482640fe019), (107,0x3e41ee0f5061830415c09904401fc080019), (123,0x14006082f40fe07102080f8070020), (159,0xa483c00fe07103601a00a0030), (183,0x148066032018606802c0154092008), (185,0x17807c01fc0f2071034016006e019), (191,0x148068833c18606802c0154092008), (193,0x17807c030c0fe071034016006e019), (198,0xe106183041700b005682040fe071), (201,0x2900f106881a00c20550280134092008), (207,0xf1068030c15a04c), (253,0x17c07e02000fe07d03601ac0b803c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af029580c440296032500b683cdc11ea06e8802ec009c173a001500018284c076a09d5053083de40b36059d02bb83e4c13ca00d5002e815540ab600eb02b182774139e0007019f82b04018e0b4301c68129c0156125e8063c277419a209c6802ec000c14260b9d000a816740aee09e5006a8009c003603b504ea829840002003107bc8283c067200c7006b8017415da041704e38372c1586005b0144834dc123211fe8063c3de4141e033900018284c173a001502ce815dc13ca00d502cd8009c0002003105058399c082a00c708d48273c07ba01fe8063c283c1416041500008399c1ef2033905ce800540b36015500018284c004e001b01da82754006209a704c5823d41aea0a0100638281c17ae12488063c283c14160415056383de416660b2b011e82464215e03cf019783454061a0de90a0a4017616860003050982e74002a059d07c982984000200d7057680174114a0c6e802ec283c173a0001000a8035c082e01cf02cd8055400060a1302ce815dc13ca0f9300138006c076a09d5001883de422be03a101e980a1404fa0d15073181a5c17be091306f683b140f82073c8013c005400060a13000082e741c76064507c981672002b000305098000400620b9d07bc82aec213e08df075d82eec1e3a07e1046580054039e0aed046c8009c00ba0b430063828340842083d01e780e4c052a00dd00f680bf4255e0f9302d28042c01d60a0f068a837b40e72127700c283b641f2100eb85f582ccc1656108e806ec2834213e07e1078e82eec1ef209a704c580e8c21be0dab0507827741402109907b94031e00ba089905a18009c00060a13084f81f8400020ebb046f82ccc16560bf304dd823940db20c6f093981e4420de0a0503ac8126c06b6071103cb40176004e0015046c8000400060a13084f83aec15da01cf046581f84177608df055d800c4173a005d00638107402620a0f006e807b401d60a05076f83a140c7608d7034d80a041c3a0289005b403ae03da0aed084f8073c15760e63071f80a24016e055502ad80b0a01bb0015006381074141e000100188000c1426109f046f83aec177607e104658236400ba08e505768073c1e3a0abb07bc82ccc1656127308fc85094140a0cc70500838fc02b200cb80a5803b2018f000100188000c1426109f046f83aec177607e104658005411b2005d04728009c15da01cf078e83de411a20abb05ce842bc079e00c700f6849cc00de018505024031e00060a13055d800040062109f046f83aec177607e104658005411b2005d05768073c215e032f014a80a24138e0027078e82e741ef209a704c5836ac14020bd900cf8273c235e09dd005b815540aa60547050783a2424de0a03071981a740d4e0d60805bc271c0fc20bbb02d283e740aee09d508e58279200df07e105dd81e44053a0ce503cb40176138e0aed00e783c741ef20beb05f9828340842083d015d80e4c052a06e508a08015e1b560a0f001fc509414010027800a823640002000305098427c1d760aed00e783c7400620f79022e814e40a4e0533028c83b44141a09dd04e3827940842001f02a7400560002000305098427c1d7608cb078e82aec00620b9d050383db41ab60015001d811940a720533028c82834138e09e5005380102002b000305098427c00020b9d05038356c140a0ebb07b682b841b6e0695046b81f841da60be1095a82f7c177608df055d83de4166609a704c58005403da0e2306b48275405f207c90562829d4072205a502158193c037a0e1d06b082e4414d60a0f04ee83a9c16f6000701a280374139e0b430a188271a002b000305098427c140e0f6d000083aec173a0d5b05028056415c20db7034a8235c0fc20ed305f08232c1e3a0abb001883de4134e098b0727805dc02f20207000a8009c13ca00cb000f84ae403ee00070961827740db20d6106e583e7413a9002784728000c14260a07084f800041b6e069503f083b4c17c20bbb07bc82344173a0beb05fe8269c1316075902bb81e4c0b4a08e1070e8031a002b000100018284c213e0ebb050383db415c20db7034a81f841da60be105ce8356c11960f1d05dd82aec00620a0d00758010413ca0577002e816941c3a0a0e8001c000400620b9d07bc82fac16660b2b000182794007e0027075d82eec1e3a006f005b8283406a200d5007d800541f220119005e82d0c023e0de307a38129c028610e901c380e241b560a0105ec8067c1aa6005705038035c15760112802bc3aec13ca01cf05768040c12360056806bc2eec01ad014385dd810140812040700924047e0006003f001383c7400de09e5005b8283406a200d5000080464017a0031044c8441c070a10e9032981014140d00bd805e82792023309e5059582fcc17fa0bc905e28007c20da0a050768844ec0c5d00fb800182794016e0a0d006a801bc004e0f1d001f83de40a4e053304ee8372c01bf037d0a1b40056007e08b100378009c1776000105ce8005401af0a0703ff80492016f006f001382eec007e000105ce814e40fee00b7045880054024900b7801381fdc0a72006f05dd8000c13ca003f008f80004173a00d700928501428020cf5005b8231c080a0925008c83ad40b1100d7800183e440a72002705dd8035c168606d9044c8378a01af0001001383aec1196003f05628000c13ca00cb055d81fdc0a72006f078e8047c00620b9d07bc8372c0286028900bc836ac14020bd900cf8273c01ae08d700af8281c063a0a0f01c0833ea01af09c705628032c1e3a011f0798805ec230e0a770713402be023e0b9905ca83cc4015d00b7801381fdc0a72006f05dd800041d76000304f2800fc023e003105ce80494280a0cf5005b8162411ee091b03e381f2c0f220ec5036c80ef2016f00270a02801bc000609e5001f8047c17320b950798802dc0db209c70561805ec1e9d00b7801f8009c280a0b99079882e540fee053900378000c13ca011f000081e3c0f2200b7006b8271c16e60ac30057c05ec1c4d006f801382eec000609e5001f8047c00020b9d05fc82ccc00dd) (ReplayFast.packedGroup 2 0xbc705e180c4421b210b105ae8432a01570a0b018d80b4414d20311066c829dc21b1005d84e78000c1426001b056180004178e0bc505bc82d8c16d60bbb05058399c21b201af029580c440b660a75071a4009e173a001500018284c076a09d505308000400620f7905f582fcc004e005d05bc82a5c16c60b6b05dd82edc17660a0b04e78399c21b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x179004a8275414c2000305098000400620f7905058399c1c2a0a0300bf8282c063609cf000d802ac140200d5016680b54141e0e9d03358387201ab0a01050582fe417d6) (ReplayFast.packedGroup 0 0xfb850082f640bce0e5109188393c0c7500dd80e7837f41eda0a05073180a02012b))))
def a21 : List (Nat × Nat) := [(1,0xc306082640fe019), (10,0xc30608264082019), (19,0x80030c1820b804c81e4092019), (31,0x8003f41e20e806182c00e004c), (43,0x29010007883a01900c305801f00e006802c0154092008), (46,0x1860c105882b013206801780a4032008), (55,0xbe03fc1f20f107403601a80d006183041700a004001e00e0061), (74,0x4a41e00c306082f415c0ac04f02640d004901f00c004c019), (85,0x9483c01a00c3034014009a03001780b4040008), (87,0xf1068030c17e0ae054027c0fe06801b80c005e019), (91,0x4a01fe0f106183041780b805402800d0019), (94,0x1860b605401fc0ec06801c00bc02c008), (99,0x30c1680a803a01a007803801800b4028008), (101,0x16106401600aa050026812408c008), (106,0x17007f83c01a00c305601b00d0050027013006002f), (107,0x7883601860c105c02800c0040), (110,0x16007f83c418606102c014009c020), (111,0x9483e00fe079034015406a019), (117,0xfd061830417a0a5), (125,0x5202000ff07c83c41b00ca06303101860c105c02d81600a004f026412408c04501a00b00500278130080008), (161,0xf106c030c1820b805002040fe079)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x138503814e4141a053304e38001c08c600a707bc808ac0a4e09dd019f8146413ca053b05f582fcc1776001304ea82b0c00b600a305028191c13fe06e50531837241a6e017908358107c082e00568051c281c039e09c7050680d5c1cc6037501be80e4c1b920a89054680a0200270a0700e782eec0a720a0d02998271c000e0463005383de40456052704ee80cfc0a3209e5029d80004173a0e3d05718004c1426004f03f0815f4002a041f02108105c0b3e0a0f02ad8273c014609ff03238281406ae030501c980dd20147071103f082eec141a0f7901158271c14c6001f0a1281cec24ee0a0102e68419402960a6906984007e17d60bf302e881b92002b0a0d07bc802c41b09001381a88101404ae03750005c0e4c19f9000782998146420f609e504e38149c1e5609dd029c828340a760b9d07bc8191400060a6301118007c000e001301be80e2407260dc90767827541c7a0ae1000a8002c140e01cf07a9833f400320eac8005c14e40a660519083d828340c8a0003000f814ec138e0a6304f28004c06fa0dc904ea838f415c2052704ee83b3c139e038901c78001c17760f79011180cfc00020b9d05f982ff40ffe0bdf07348011c033e0b4500a5805d402b20a0500518073c128a095f00ed82244001604710220802fc1d8a077102be81c4409aa059f025b81cf2017f09a704c581adc0d0e0d7105c381524241100a3800f814ec0a6609c7029c8146420f60a0d03228000c14c609e5000980df41b9209d5071e80e241ef2022305708149c13ba0ecf04e782f7c033e014b00ba80564140a015d00ad839a40ffe0b9d07958001c002a038b01fb80f4c067e09b905f582f2c130e09a304d38262c1da60db706ad82f840492068d03478284c22a2005f05078028c1bda134f090f80eec236200e1088b4028e1776073d0a3483574098e011102cf4017e139e10a50379800ee095a1468800ac27541c7a0ae104e782eec1ef20a0d01118271c14c609a704c5841ac008e0bdd00cf8052c02ea0159050280054140e0d5b050980fec080e11cd050740056139e09d505dd81084080a041705098283c253e12988009c007c1ef205390506814cc0a32107b03228000c044609c705318149c13ba033f04f2814ec0002037101ba841ac1cd2035101ac8065c06ae0a070509828141d0a01cf057681084082e004f035281a6c141e0281070d80a241b9209d48003c3de40a720a0d02998146420f6064500018088c0a4e09dd019f827940a760007000980dc2000f053b029c814cc0a3209e507bc828340a4e09dd019f841ec0c8a09c700018298c0446001504ea82b441cce001f079582e7406fa038901ca83b3c000e0a130201800ea000f053304e3814e40a32107b05068191400060a63029d8149c13ba037d07678273c07260389000f83de4044609e5000082e74009e000701808098c17be005d86d58067a00770bbb04f282fcc17fa0a13089d83a8c062e003b0051807ba007709cf071e82eec1ef20a0d011182774067e0beb05fe8269c13160bc905e28283c0fe2055b094c832ec169a0a0100a5836ac02ea094704b0805640b3e120903a9828140c6a003786498009e17c207b4800fc3de40a720a0d02998146420f6064500018088c138e0a63029382774067e09e5029d826e417960b3305958261c13460bc705e28282c1cce0ad1000a82754003e0a1301a88100c06ea0d3701be80e24072a005f007083c7c1d9e030d06c180c2c2466105900248273c05ca1377050182d6c1bd205f7016d82f3c1b55001f829d814e40a66051904f283de4141a052704ee80cfc20f6064504e38000c14c6022305058005413aa0bad073380004173a004f084f8001c003e05ff02cf8283c0fca07e7060984a2c140d001f85058271c141a0f79000f8281c083e0d8501be80e4c1d9e11ff04e78156c141d001f850583de4141a033f04e3839a407ba037508c68273a002b09c705688283400b60dc9069b80df40027041f01ba839a4140d000782998271c15a20f79029c828340a32107b03228000c04460a63029382774067e09e5029d82e741656057d04ea8083400b60a050768834dc18ea041f005f4000e17d60bf306f883aec0dd1000185f582fcc000200030232814e40a66000705068271c1be20ebb005381ba200070b9d00008000c14260015000f800c41ef20b3305958004c076a09ff06f883a041d760e7f07438376c13aa003700f68281c14160a9905e7828040b3a023b05638331c0aee058301738279402f606e10506807fc083e09cf011b83d4a003f01b903f081f741cbe0a0a8003c298400060a130000800c41ef2003b022e814e40a4e0533028c83b44141a09dd04e38279406ae001f000380aec22ae001b07304004e14c2001500018284c0002003105ce82ccc134e002705068017416860bb706d38490c032a059b067a83e4c0b0209e500098129c01d60a0f00aa8024c1d12001f00618138409c6047503c9818a408a500c387bc82ccc165609bb04ee8001c1aaa00c3004ac0d1400730ccf001c4024e17d60b3305958154c0ab20d528009c283400060a1305db82e74002a0da707c98490c13ca0095036c8282c0b020583067a8166c032a03b5000083de417d60bfd044e8004c140a0e8903ab8157c0aa60793045181d42002709d504f28016c019e0f79044e82d0c141a0031059982cac134e089f000f8114c08ea001305c4800e4087a00930272838541cba0792804ac2edc168604a10963830ca00bb002705068005400060a13000082e74138e005d071d807b40572059d0772833cc0f220a0b04f2828141c6e035b03cb40176138e0027050682e74002a0003050980ed413aa0a610000800c41ef2001b002e82ecc0b360cf50772815440ab209e504ee83a24019e0dcb00038007c00f30079001c4017600060a13000d82e74002a03b504ea8271c158600270506829840002003104d38262c178e0bc505e18273c00ba059b02ce83b940b06058104f28033c1b96005b0144805e4012a00d705768037414ea0cd90535829a401f5) (ReplayFast.packedGroup 2 0xa0b057882b44083e0d8501be80e240726039500708448c061a0d8301858416400ae005b076783c7c139e004909bb802c400320a13075083a0c04ba072e8058c3de4141a0d8501c98281c002a11ff011d80b6a00b70a07057882a2414c60e4d00c0827fa00af0a0b04e382ccc16560bc705e28275423e60dc9017580b9c14260a89050184dd41c01))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5e5050782d6c14161377020a8331c15ca0e208009c14e4141a053304e38001c08c600a707bc808ac0a3209e50293827740a7609b905e582ccc1656098704d18281c0026) (ReplayFast.packedGroup 0 0x330bd7090682dec033e))))
def a22 : List (Nat × Nat) := [(0,0x618304132019), (1,0x3e01b00c305402640d0048), (3,0xd80618304172099), (5,0x5e41c008003081780b8058), (9,0xe00618304172099), (10,0x3e01c00c304001a00b805802800d4052020), (12,0x2e00e106683281880c305802bc15a0a0046022010c08403c81a0098029), (15,0x3e01d20d906182a00d0049), (19,0x8003f41f40f406f836c17807c), (27,0x4001fa0f406f836c17e0bc04e024811407c), (28,0x5a01d00b003c01c00d404802000c8058028008), (29,0x3b01780bb05782b414802c), (46,0x5201e20d0064030c15a06802c0154092008), (47,0x1fa0f107083741860bc057829013c02c), (60,0x94816007002000c8058028008), (73,0xc306082f414a09d), (74,0xb403e81600aa03c01c00d404802000c8058028008), (81,0x7c03c41c00c305401d00d005802b80e006e02f), (97,0x6182d01520a503e8160078037010006402c008)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x24c27fc00330a05053180d5c06ea037d01c480e541b920ecf06d582754139e0a0105d682d440031
def a23 : List (Nat × Nat) := [(12,0x3e01c20d606503201880c306082a014008804302100f207403401600aa04901c00dc06a029), (36,0x1f00e106b03281900c406183041500a0044021810807903a01a00b005501c00dc06a029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2696 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2696 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2696 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2696 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2696 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2696 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2696 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 ∧ outRef (448+i.val)/2<2696 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 52, outRef (512+i.val)%2≠0 ∧ outRef (512+i.val)/2<2696 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<564) : outRef i%2≠0 ∧ outRef i/2<2696 ∧ newAt (outRef i/2)=i := by
  by_cases he0_4 : i<256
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<564 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<564 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<564 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<564 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<564 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<564 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<564 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<564 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<564 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<564 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<564 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<564 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<564 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<564 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<564 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<564 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<564 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<564 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<564 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<564 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<564 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<564 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<564 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<564 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<564 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<564 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<564 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<564 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<564 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<564 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<564 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<564 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<564 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<564 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<564 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<564 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<564 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<564 → wantedMask (newAt (2368+i.val))=get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<564 → wantedMask (newAt (2432+i.val))=get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<564 → wantedMask (newAt (2496+i.val))=get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<564 → wantedMask (newAt (2560+i.val))=get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val)<564 → wantedMask (newAt (2624+i.val))=get4 s24 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 8, newAt (2688+i.val)<564 → wantedMask (newAt (2688+i.val))=get4 s24 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2696) : newAt i<564 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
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
  · by_cases he21_32 : i<2048
    · by_cases he21_26 : i<1664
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
          · by_cases he24_25 : i<1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
      · by_cases he26_29 : i<1856
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases he27_28 : i<1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases he30_31 : i<1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
    · by_cases he32_37 : i<2368
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases he37_40 : i<2560
        · by_cases he37_38 : i<2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases he40_41 : i<2624
          · have h := newPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
