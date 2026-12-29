import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x99426a099049f09a04f93630d770524434052043310c010a134010913280ba02e442c02e042b02dc422108446501bc06e117806d117443710bc2df091832909342d935d01fb0c343050c100fd0a8c064018c0610a64298018014004f813a04e40e703940b402c00aa02a40460114044 else (if page < 2 then 0xbc076a1af027909f06b509f82771adc27b1b90dc83648d7d37c468104506ca04441101b1c6b919f468d01dc0761a4c0731a30de53770dc536e8daa363cd7a18a43710dd85370de45390dec53b17146060cc45050cb032b181032f3638315134c2e912bc2e20b842e512b4d8d0aac469 else 0x258095e256c95a240c90023f865519807b319847b4218ce20387ce173840e0237dcdec3788dcd365c7fc37d861a1e4884d219860a183060d3854d951df085017385d11dbc5d21f4cd891510549152c5091bb84b23830dff37ccd9335f87240e0c3390cd06ea0cdc7821ba42ee0bc82ed)) else (if page < 5 then (if page < 4 then 0x2b44c4a2abcba92aa4ba72aa0c342ab4ba62a1ca572968bce28cca302db09d62da89d52da0b672d94bba2eecbb62680bb525acb642d889692d80b5d2d6c9292e149282dec9252de84462928ae42a00aca266c99a2664ac42b0c998247ca7929e091b27309d1272c9c927209862614984 else 0x3188c643494d523544c3e3594bd92f74cf02eb0baa3340d2a2bd4af92bd0ced2bdcd223464ab32ad8ab23334ccb2990a672988a69298ccc52998ce533089ad26b09a93354cd424c092f24b0caf311cb0a2c38beb2c2cb0f2fb0b112fb8c352bb0af12f54aeb2f50aea3168aef2f4cc59) else (if page < 6 then 0x15004d0124e3938d080220007ff1e7875b1bd80001a985f616cc52213a848e0d5022c10e8c062d6842021f486721948521ff47f21f847b51e4c78a1df873b1c786d21a6c630188060e17b4571154c4d912e44700f6c38d0c6c2b20a1c20f054c1160308c903258c7131c8d5b31d4d5a else 0x2b9c9d02b20ac5259c9662a9896429f096129e8aa12678995264498d262898724889172450911241090123f48df24204d513607e81f9046c11bc6991f304441b307810ab876d1a543fb0cc8146051432a0ca01430c243080c180b602d42e002cc29a04340fa03e00f503b40eb0390067))) else (if page < 10 then (if page < 8 then 0x33d8b162c54d0a22f08be23208b430701f707cc8bf00a0a0c22d4a0d2cecbc119c8b1f2c805c32d305a201e090727aca1921f897a27fc97b30dcc2832648a12f0cbc63388ce12f10d55354cb8d2e3ccbd2e38d493528ad72b64cde2b60d233484a912a4ccba343cb4e2bc89d32748ae9 else (if page < 9 then 0x1da078038dce3238cce3138c058e38b0e29357c5901d54e2600cc0d52124d63301cc9f3294a430e40398193c8ad22ac8c422ec894225ca0526c09c108082f306bca492bd81fa2ae4c680db098f24f4c182ce8b060b7081b04c449b3110e36270c20922888a722808d4080ce3b22948a4 else 0x13181352de4a0327b4a732514b212c98b2331a8cfc2c949b62ae863f11644572bf4649193864b3230d373224a992c34c30342ca9e2604979238c8f423dcbe42b80ae13480be92ecc74f1d204be130c4520bfc3030bec300047c11e022408702280d900e07fe1f8c7cb1ee43f80c8c2d7)) else (if page < 12 then (if page < 11 then 0xbdc2f9061c07b020407a025c098060828818906250ed43b60ed03b2046407d0a2c28a162c9f327d093224286472838982326894f2ec80cc27b0abc2b7cadd29c0ade24d8b012f7cadc192064a2b009c0326c032252c9bc24cc8fb2818a01280009b32fccc125349c4270893424d4b37 else 0x56024822483af222823c22749e60d7088703bc0681e748902244adb01fc89a222c8af22708b308e8c1709245c902688b022c4c14243810f22e888c22dca6c0e949b72174642242c52926d009318445d90e9858a0ea83ac0e90555184828c0e8c1d104a01be07a41e807ac674188c1bb) else (if page < 13 then 0xe2824a27907161e5c28d0e301840e645c424e46050d8411c0c9c950190c1cc072ca5011e047f0f683630e4c1c926f419e06841a20f207c935a81750f30161076c8c5210ca520f3c16f11047f318e415618d8231225806908741b70eb48981bf089f020008306b81ad08cc69d2218176 else 0xe3f1fd8281046c48d0a009fd27f87ae0f142dd090c71d12302512524283055c2440d88804173c80309d42db))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x2074644398008439809513980e602a34e603980e603980e603980e603980e603980e603980e603980e603980e60398015c39809143980e603980638095c18b128039f3980e603980e60398000007dc19229ec4a1064c3722cf8c192caca1b0f2864318e436f0db83c12cc83cb0f24833 else (if page < 2 then 0x398015e2768e603980e603980e603980e603980e603980e6008883a33980e603980e603980e600940e603980e603980e6039803343980e603980e603980e602034e603980e603980e603980e603980e60398018a3980953398015d19142591860a1709681d239801630c04e603980e60 else 0x3980e603980e60398096d3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e601598e603980e603980e603980e603980e600b94e603980e603980e6039806373980e60)) else (if page < 5 then (if page < 4 then 0x3980e603980e603980e6004a4e603980e603980e603980e603980e603980e603980e603980e603980a133980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e6039802453980166 else 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60) else (if page < 6 then 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60 else 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60))) else (if page < 10 then (if page < 8 then 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60 else (if page < 9 then 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60 else 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60)) else (if page < 12 then (if page < 11 then 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60 else 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60) else (if page < 13 then 0x3980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60 else 0xe600958e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e603980e60))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x2080c4052011820310168047101780a40230406202f014e202f0168046080c405e02d97847e5e111f405a025006ed01880b404b880b404a00df406202d012e202d0158097580bc05600bd603b01780afb01780ac017d80bc05a02bd2029012802790148094013a4062029012e20290128027901880a404b4809c04a009e4052027012e20290138097380dc05e027dc05e027003ee029013801f380bc052027bc052027003ee02f014809e940ca02d012d28194052025c2041010806608084032011c204101080760808403a0118202100f80663e111f806c02e00fb603b00f806ed807c03a01bec03e01d00dfc03a01b005d701b807c02f5c03e017003ee01f00b801f700c805c00f5c03e01900bee01f00c805fe01900b801e8813402200dc405a011006cd00e804401b6807402200d9a011006802fa011006802e480a403200992029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xb160ae80aba0a8d0a5f0a320a0409ee09d809ab097d0950092308f608c8089a086d0840081207e507b7078a075d0730070306d606a8067b064e062005f305c605970568053a050c04de04b00482046c0440041203e403b7038b035d032f030202d502a7027a024e022001f301c50198016a013e011000e200b400870059002c0000) else (if page < 2 then (0x6102c815c033e40c205902be102c815c093840a2049008e10288134023840a204d024e1028813c0234409e049008e1028813c0934409e04d008e1028813c09b4f097d3c23f4f088d34283b40ba04d022eb027812c017ac0b604f025db026812c0173c09a04b005eb0278134097840b2051024e902c812408b640a2049023e7027811c00f5c09e047003e702b813c08f3c092047003e7027812408f4109dd0426f41097d0425b41094d0423f41088c081fc08203ffe03f017807ff80fc06e01ffe03f01b80bff80fc07601ffe03f01d80bff810407e01ffe04101f80bff810407e037fe04101f80efe810407a01dfa04101e80b6080f405a01df407602d00efd02080f40770407a03b00ecec23fec07603300dfb01d80cc057e408203900cf902080e40530407202900cf20370148066080e406e0198203901b80a66e11fee037019805fb80dc066027,0xa470a1909eb09bd098f09610933090508d708a9087b084d08370821080b07f507c70799076b073d070f06e106b306850657062905fb05cd059f0571055b0545052f0519050304ed04d704a8047a044c041e03f003c2039403660338030a02dc02ae02800253022501f701e101b301850157012900fb00ce00a00072005c002e0000) else (0xd10648244113920a9048822724132091044d48264122089c904c822410f92091044821e64122089043c081fc0c20418103f81e40830207f03c8186040fe07d020c081fc0fa0618103f81f40f37f0bedfc2f37f0b0dfc29f7f0a4dfc2837f09ddfc26f7f097dfc23f0207f03d81befa141fa07502e80f6040fa07502ec081f40f60758103f81f40f7fc0f605b01dff03d81ac077fc0fa07b01dde42c37908fc081e40ea0598103f81e40effc0ee05701bff03b819c06ffc0ee06702bff03c81dc06ffc0f2077033dd4237fc0de04f017ff037819c05ffc0de06b017fd036813405bf40da06b026f90348124053610a7d84293610a0d8423f61088c081840ba051fe05f027807fe81840ba01dc205d0268077e81740b604dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c806708164092019,0x9cc099d096e093f091008e108b208830854082507f607c7079807690753073d0727071106fb06e506cf06b906a3068d065e0648061a05eb05bc058d055f0531050304ed04d704a80479044b041d03ef03c10393037d034f032102f302c5029702690253023d0227021101fb01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x17a0bb059826e020f906082e7e41820b904cfc83041720a9c105c82a4133f20b905b82a6e416e0a904cfc83041720b7c105c82dc133820b905b82a6dc1660a704be082c4152091c105882b4123820b105782b7bc17e0af047df82bc15608fed05e82b414b7a0ad0528237b41620ad052d882b414a08dbd05882b414bda0ad0558296c415a0ab052df82ec15e0abeb05d82bc157d60af05682aebc15a0ab045dd82bc15a0abe90548294113d20b90548297a41620a9052d882a414a089b905882a414bd20a90538296c41520a7052f382bc14e087e705b82bc14f6e0af053821f9c15e0a9053d782a414e087b705782a414f5a0a905280968413e099048e0828413e09dbf04f826c12f7e0bb04f826f6c13e09b045dd827c13608bbb04e826c117b609f04e826eec13e09d04dcf827413608bd704f825c10fae09f04c825edc13e09904bcf826412e087d1066824411b9a0ad04e82373415a091046e6827412208dad04e824411b9a091046822eb412208d045ce824411a08b,0xbc10b920b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xfd07d836c177fa0fb07582eff41f60eb06dc041f20f5074fc83dc1ea0e9f907b839c16f0107e83e41ebfa0ed06682b7f41da0eb056fe83b41d60cdf90748324153d20e706482a7e41d20e7064c041fa0e106efe837419a09dfd070837413bc20dd0668277f41c20dd066f083741b609dfd07083741b70107c83841b3f20d90648267e41c20d904cf08364192099f90708364193c20d906b8327841a20c9048f0834419a091d10668324123c20d106782474419e0c9048f0834419e0c9d10678334123c20d106783374419e0cd064f5833c19608bdb067832c1179e0cd065822fac19e0cd065ed833c19a0cbe7067831c10fae0cf063821f3c1920c7043eb833c1920c7c105f82f41737e0bb057827efc1760b704fdf82ec16e0afc105f82bc13f820bf05b827f0417e0b7057e082fc17609fc105f82ec15f820bf05d82dff417a0ad04efe830417a09dfd06082f415b820bd0568277f417a0bb056de82ec15a09dfd06082f4177820bd05d82770417a0bb056e082fc17a0bb,0xbc40b950b660b370b070ad80aa90a790a4a0a1b09ec09bd098e095f092f090008d108a208730844081507e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x17007801e3802400f3802400fc08ddfac0d3bfc0f003f01c3f01e007c0387c03c00f0070f007001c00c1e007002af803380e004ef006601c0099e00c80380123c017407001d7802d80e0036f005701c005de00ac03800b3c01500700147802780e001ef004801c0021ea0b305281d4066025d982cb4a0a4d2809202081fb03dfc81e7dc0efde06fed036f481a7840c3ba05ddb02dec8167440a39e04fcb025e3811efc07f7a03dbb01ddc80e6c40635e02fab015d480a69c04f420219f00fcd806e5c02f220118f007c680362c017120098083e41c20c18083f41f20c1fd07a837417bfa0f507682f6020fd07a83b7f41f60f505efe83ec1ea0ed,0x7d107b20791077107590741071206e306b4068506630634060505d605a705780549051a04eb04bc048d0444042e0418040203ec03d703c203ad03980383036e03590344032f031a030502f002db02c602b1029c02870272025d02480233021e020901f401df01ca01b501a0018b01760161014c011c00ec00bd008e005e002f0000) else (0x5e828413b4209d046ee82741374209d04dec826411372099044ec828413342099044dc826412f32097044d0826412f3a099cb04d822f2c11e08b9b047822f2c11a08bab046822e6c11a08bc704b821f1c11e087a7047821e5c11e087a7044821e5c1120878f044821e9410b16087d604b015fb03580afd81bc0d7bc0da06bce047013f7033809f7819c08fbc0d2067ea065012dd02d812ef81740b75c08e017ee05f02bd902b811e5011dd01e8076e807401be807401b7404201df404201d8403a00dba01d00dfa01d00dc201d00dd900c8027900c8026c8084033080640130806402f2c05600b9600f005d600f005ec01e00b9600d005d600d005f80340171c02e007,0x81707f507d307b1078f076d074b0729070706e506c306a1068c066a06480626060405e205c0059e057c055a0538051604f404d204bd04a80487046604450424040303e203c103a0037f035e033d031c02fb02da02c702a60285026502440224020401e301c301a30182016201410121010100e000bf009f0080005f003f00210000)))) else (if page < 10 then (if page < 8 then (0x70837c19fc20df04fef833c13fb40d6b404e0260109820b4050827c109c20c105a0284109820b40508244109f80f807a839016955005e011007d5400f804401fc20b4050827c109550014006e1068033c1940c60477082d014209104277034019e0ca063023bbc1c80cf057828b681980cb055e941820418003841b80d70680282000f7070835c1a00a0d980ec06fd40e6072028b4a035a701b80bc050027812800fdc0d00678328112087be050027c1340960476b0278130097047d1022810c084da04f027013608abe05802bc1540a60476d02e813809b0456cc1760b7d282d7a01b00d006483181895e0a2048823c109d60cb055fd83ac157f60eb065f783ac197da0eb055fd83b41d7de0ed075f3831c14fde0e7053f7839c18fd20e7053fb83a41cfd60e7db065826f7c1b609bdf06d832f741b609bfb06e836f7c1ba0dbd7063825f7c1ae097df06b831f6c1af4a0a3dd05e82777413a08dbd04e82377414209d,0xb1b0af90ad70ab50aa00a710a3509f909bd0981094f091d08e108bc0873083707ee07b207830760071606cc06a9067a0664060d05c4057b053f051004d4048b044f042c041603cd0391036f034d032b030902e702c502a30281025f023d021b01f901e401c201a0017e015c013a011800f600d400b2009d00880066004400220000) else (if page < 9 then (0x1bb8d8a0d602b6ee36283680b5bb0d8ba70cbfa68ce7978c479c8c43888bf20b401a5f82e8da62bfe901e1880168034d8869b02a57e2aad54043021000d5501140840056c834a074d906941e9740b605a02cf901900c5e40660317c01800b10570242d3050018008001f00ec0600290105a60a0030010003e01b80c005a020c00206802d01600a9051027c122084b4050827c1220848003d41c80e106f03401680a004270837419a0b404f825c109c20be05d82d014409f0470213b81c80be05b82c015e0a20470213b816e0b005782a811da00a9052828012208e04676037019a0ca0620232aa00bc03e00fe105f02f016e0b404f826811808400cdd82d814009f04882340fe07b02d813c07e0200076c02dc1520a004c82581230007083781b00d004ed54027804401f7c0bc05d82c815409afd07d03d01d80dc05e5a6030808403fdc0c105d82c015e08e045fc83841700a004c82581110107a83901c20c105a6941c80c105882bc145a5067830415e0a204fcbc1c00c004001840bc05002080f806002000ce941e00e50386803301600ac050027012208804200331102a00510007c83d81d00d805c6ee358fe83b01c20d0066831011955009e02f007e7828812208f0426782bc14408f04251027c12208f0427083741b20cd05a0212aa013c03e00fe80703cf051027c11e084af051027c11e084,0xfb10f7f0f4d0f350f1d0f050eed0ed50ea30e8b0e730e5d0e380e130dfb0dc90d970d740d510d220d000cde0ca20c2f0bbc0ba70b440b080a970a4109de096e092508cf0886085407d7073306dd06930661061805cf059d054704f104a7045d0413037b034b02ce02a9025f024701f101bf01830147010b00c200900078003c0000) else (0x7502e81580ab04500ab3015809c0468228019ec0ee074039c18c0a6ee05f02c015e0a60476f02f813e09a04b023bd817c0b805b829812dd00b805802a414c088e106f03701b00d00504001c20de06e03601410007083781b00d00504001fa0fa07603701790007083781b80d80684001c20de06e0340141b80bc050027413408cfa05e02ec1640aa04d40017c0b80580274081cc0b6054029c10c026b605702a014e0860137f02fc1740b6057027a000bc05c02c01400408002f81780b80580102000be05e02c01400408083f81f80f80780302020fe07e03e01e00e08083f81f00f00700303e01720b605a02a0131820bf05a02cc13ffc0f807b835816dfc0f807b83981adf00d906b0320131d40da067032c1157409e04e026c115900a804c022410dac0ce064031c10dcc0d6064031c10dfc0f0077833815dc00dd06d0330139f80dd06d0330139fc0fc07d83a81b5820bf05a02cc15f960ba05602aeea07202d01580a94703901680ac054a783a80f406e03601ac09402abf83a80f406e03601ac09402aa783980ec06e034019c08c026a783680f405e02e016c09401abf83680f405e02e016c09401a8f83680f405e02e016c09401ab083680f405e02e016c09401aa082700b803c010007403400c8f82700b803c010007403400ca082600b0038010006402c0088f82600b0038010006402c008b082600b0038010006402c0088f822809402a00d003801800b8f821808c02600b0038010007e820f003901c3a01c5c1d406ae80717073019b8b1bb41c8064ba05a7051008ad30270039698130018,0x122311da1191114810ff10b6106d10240fdb0f910f470efd0eb30e690e200dd70d8d0d440cfb0cb20c680c1e0bd40b8a0b400af60aad0a710a3509f909bd09810945090908cd08910855081907dd07a10765073606f906bc065805f40590052c04c804640400039c033802d40270020c01a80144011200e000ae007c004a00250000))) else (if page < 12 then (if page < 11 then (0x27407a01f00f007602a00d4e80f403e01e00ec06401a8f017807c02000f806801d10028008002200e006002220050018008002200e0044400600200088038018008a401a00b005002481100114803401600a004902300223c05e01f008003e0160074780bc03e010007c034016bf02000fe076037017807d7e04001fc0f406e02f00fac008003081780b805001058010006102f01700b0020b002000c205e02c01400416003081780b8058028008220050018008002200e0064400a003001000440180089b01d807c03801b809802d3603b00f806e032013005ae80f403c01d40e406401a6f036413e09a04c823b7816e0a004f826811da00b00500244116088d0058028012208c043c001780b70580280081dc0de067832818c08eca055026811c08c045f403601a00c90630313a01b00d00648318111f40ee07603ac1940aa8d016807401e00d802b7814009f04d025811df40be05e02ec15409afc06002f41740b404e7e02f41740b40560272f81700b7059029812df80c005e82d015809cd0058028012208c0447f030017e0ba05b027bf81800bf05d02d815d800bd05d02d015809cbe05e02e01600a002040017c0b80580280081f40de06e036c19409aec06803341940c40467603701a00cd06503128c06602b013808e006e8068032418c0c40447602f01600ad0550232c014009104702301118c0a604b0238110087ee05f02c015e0aa0477702f815e0aa053023bb81600af055029811d50098048022410c008f0070034419c0cc0647c03c01d20e60720323a01b00d00648310111d80dc068033419408cec06e034019a0c404668028012208e0460223401600910470230111c80b405602a014a0a2,0x136a131312bc1265120e11b71160110910b2105b10040fad0f560eff0ea80e510dfa0da30d4c0cf50c9e0c470bfe0bb50b6c0b230ad90a900a4709fe09b5096c092208d90890084707fe07b5076c072306da0691064805ff05b5056c052304da0490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x155022005001800b4040019008803aaa044012006102780c005a019008e941c20b705a02bc14409f0470212000fe06e030816c0a004b01f0083901a00b405802941400910470213401680b005682881400910470043b81da0e8068033c1920c60470213401600a9052828814009d048823b3c16e0a9051027c13a091042007b8419e0b0054828813a09104702137017809e04d015006802200e005ee02f014009e03e013808003e0078003c01bc0cf06482800e0060d2837817c0a2050027c11c084ee068033c1440a004f82381090007e03841b00d0066028013910030813c0600190088038011dc0de068033c1920a20470213b81bc0cf064828812208e0426f02f816e0b4051027c122084ee06f034019e0cd0510238109a00b405782b41440a00488213401600a2050027c12208c0086cc34a0fd07d03b01b80bc05a55408f017807c01f00e80680237804001e40ec06802c010406f4803c81a00ae0500278124011a507082f814409f0488213b81c20cf051027c1220848003f41d80dc05f82ec167dc0ea06f036819e08e043d380dc05e028013c08c00be105f02d013e09a04b02138416e0b404f826811c084e405a02c415e0a50488213841920b80548280132096a003000fa03e01c00c0041fa0cd060828013a09a0464001f20e706c02dc1520788002f81780a905282800819e0c9053025812208e043f703041760af056823805da00b005782881400910464a00d003801800a404c008be02000fa07403601700797804001e40ec06802c00e2800c004000f80700300105d00f807803a81c80c8034a0030010003e01e00c004140060020007c03c01c0082800c004000f007003001050018008001f00f0070030be02000fa07a03601700793603b00f8070037019005a800c001f00f00700300104b80dc03e01800bc05400e9601b007803001680a80192e03700f806002f013003a9c06e02f014009e0460075380dc05e027812808c00ea701b80bc050027812801d4c03601700a004d0250112fc07f03d01d80dc05e01f4b80dc03e01780a804c00e,0x17a5173216bf164e15de156e14fe148e141e13ae133e12cf126011fc1198113510d1106d100a0fa70f440ee10e7e0e1b0db70d510ced0c890c320bdc0b850b2f0ad80a820a2c09d60980092908d3087c082507cf0779072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 13 then (0x5381e00e106882440e006e02f007fa01c5cd8a55404001fc0dc03e01b808003e01d008e9417c0b7054827c1320910476ee36281fc0be04fddc6c503f81840bfbb8d8a17f06b01fc0bc058027812406e016ddc6c503f817c03fbb8d8a55408f017807c02000f806401dd00e2e6c506002000fe06e02f00f80760300168083a01c5cd8a17e04001fc0dc05e01f00dff81e00e405d82e016e0b005782a411c088e8071736285f810007f037017807c03bddc6c52aa02000fe06e030814009e03e010007e7010006102f01700a003c010007403400cddc6c50a082000fe06e03081780a003e0100077a01c80d806483181110005f02e015a0a50500103661a509703900dc03e01800bc05200ed284b81c80ba03700f806002f014803b4a10007083781920a0048e220d280b0051a7034a0e806082440980480145d00d28278120021b002000fa06102d814004001fb4c14006002000fa03e01800a4041d00e2e5540a704b80dc05002780f806002f014803bf41d80eb05d82c015a08cb4c0c004802000dc03e01800bc052025010003b0010006e01f00dc06002f014808001dbb8aa81a5067030013c08003700f806002f014808001d74034a08f0208087a01c5c0d4066d906941fa0f9b4c140088030010005001f00c00400110075a6048010404369822004101e80e406002d012808002200ee807172aa04b80dc03e01800bc05a00e8003e41c20de06802d0140084d281ce000fd070837819a0a0048dd00d28278082021b4c554088014006002d010004401d0007f03f41f40f807603981c80e106e03401740b805b82d014c0a505002640f80760300097c01de0e4070833c1960b705a02b414409f048823810806e8003f41f20e406e02f01680b0052828814009d04201f008155015c090037017807c03001780b404a01f00c804401d0007e83e41b00bd05a02b01520a205002100f80780206783301920b405802b41440a1048823811008400872034019e0c905d02bc1580ab05102381094808f01a00bc058028012407c02000f801fb81da0d005802bc15a0a5048821c05c010a703380e406e02f015009e04d024808801d0007f03701840bc05b028013407c03b0107703901bc0d006782c015e0a204702134a0ee06782f81680a2050027c10804ee106803241600ad051026412208f0425a62aa04400a0030014807402200e0045a62aa04400c205001800a402200e0044001fc0dc06102d814009e03e010003a000fe06e030815c0a004f01f008001dc80d005a02bc14a0a004882381080108003841bc0d005a028010804c0245f02dc15e0ad052824411c08d0425a62aa04400a0049018008002200e,0x1e331dc21d1b1cb71c781c391bac1b6d1aed1a4619c6193c18bc1822179816fe16b5165e15e01562150b14d91473143413d0135d12b6126011c611491095105610240ff40f670f350ea80e280dc40dae0d570d180ca50b7e0ac00a01094d089b07f7076d06e2065805cd054304c6044803cb034b02cb024e01d1015400e300730000) else (0xe807173771b14b4c5540d283f81e00ee072038419e0cc06002d01600af054829414409c04c824011c08403f81c00de050027012408203e01e00b404001dfe07803901800b105782a413208e03801bfc01dc0de06782380e00610288047771b14aa814103f80f806002000f807402200cfe078039015e09804701c0051e00e406782e815e0ac05582380e00610288047b81c80d0067832417c0b005782b01520a50477703901820b705802bc14a08ed903c010207f0380187c019e0b0054826011c0700208086c00f0068833c12208003801840bc02000ceee362969818008003f80f806002d012808003e019008f4038b81fc0de04ffe078039015e08e03801b8051d00e2e55405782a414e08402f012407c037010007c0230007f03e41c80d806482e016c0a90444001e00e8072038419c0b805b82a411008603c01c00a2011a004402000fe07c83c01d00e407083001700b604401c007c03001680800320110074001f20f0070837014007002f00f806002d010007c032011f007203841600a9050026012208e03801b80bc03e010007ff81e00e406082f815e0a904c8238102070bf03d41e00e406082e01600a9050027410207f03a81c00dc05e01bf8030417c0b0054827410207f0387802f814009f04702000fe070037014009e03e008dfc1e00d104882000fe07003700f803e019,0xf8c0da00d160ca60c0c0ba90b120a7b0a1809ce095e08d3081f07e0077d06c9064b058c047f03c003020278019f012f008b0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<857 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3647 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000008000000000400000000020000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000004001401200009001001182241201401080018000000142025000200120000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3648 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3648 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3648 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3648 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3648 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3648 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3648 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3648 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3648 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3648 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3648 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3648 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3648 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 25, refAt (832+i.val)<3648 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<857) : refAt i<3648 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<3648, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<857) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3648, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<857
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45d0117c1a84045f002b0117c0274045f02ef0117c0fcc045f03ff0117c1124045f05e70117c0914045f02e70117c0b64045f06950117c173c045f05130117c025c045f02a502bf400b608d6002d8169800b60712002d8168800b6065a002d81de800b607a2002d8319800b6091a002d8202800b605f2002d820a800b605ee002d823c800b608ea002d8238800b608de002d8242800b606d2002d8241800b605ea002d8234800b608e6002d823b800b605da002d8233800b608f6002d80d6800b605be002d8020800b6090e002d834c800b605d6002d8163800b6069a002d8227800b60d5e002d80de800b6005a022f8317808be0c76022f801c808be0b8e02ee80dec11ac037b02d300dec0e24037b034d00dec0ac4037b00a700dec110c05c5002d8357800b608d6002d8169800b60712002d8168800b6065a002d81de800b607a2002d8319800b6091a002d8202800b605f2002d820a800b605ee002d823c800b608ea002d8238800b608de002d8242800b606d2002d8241800b6035a002d816f800b6089e002d804f800b605ea002d8234800b608e6002d823b800b605da002d8233800b608f6002d8020800b6090e002d834c800b605d6002d8163800b6069a002d8358800b605de002d80b8800b60cee002d8016806f605b601bd81fd806f60c2a01bd8062806f6023601bd82cf806f600fa01bd8035806f605b201bd80d5806f602f201bd82ed806f6047e01bd828d806f609fa01bd81ae806f6069601bd81af806f606c201bd829f806f60a2601bd82a5806f6032a01bd80d9812ea018b02b90062c11ac018b06330062c1234018b04050062c0be4018b03bd0062c0f44018b04690062c11cc018b04770062c0bb4018b04670062c159c018b05630062c042c018b010f0062c11f4018b02e90062c0e2c018b023b0062c11fc018b00fb0173400b605ea002d8235800b6077a002d81e8800b608d2002d8239800b608ee002d8176800b608ce002d8319800b6091a002d8202800b605f2002d8358800b605de002d833b800b6089e002d80b8800b60d5e002d8169800b60712002d8168800b6065a002d820a800b605ee002d823c800b608ea002d8238800b608de002d8242800b606d2002d8241800b6035a002d816f800b6013e002d823d800b60082002d8243800b60d32002d8175800b6058e002d8236800b608ca002d81a6800b6053a002d8359800b605b2002d80bc800b6018a002d82ce800b60b3e002d8155800b600d6002d8033800b6045e002d80e8800b6037a002d80d9800b60362002d8244800b608c6002d80c2800b60676002d815c800b6047e002d8121800b605d2002d8173800b6021e002d8332800b60ace002d801680c7e0232031f808e80c7e08fa031f830e80c7e0716031f807d811fa045f02f50117c11ac045f03bd0117c0f44045f04690117c11cc045f04770117c0bb4045f04670117c18cc045f048d0117c1014045f02f90117c19dc045f02d30117c0e24045f02d10117c0cb4045f04150117c0bdc045f04790117c11d4045f04710117c11bc045f04850117c120c045f01ad0117c1104045f066b0117c0b94045f002b0117c07cc045f02b90117c08fc045f06650117c043c05d101f38257807ce071201f381a6807ce0c2a01f38281807ce0c3e01f381f0807ce06be01f3822c807ce071a01f3827f807ce09fa01f381fc807ce075e01f381c98148a018b02f50062c11ac018b03bd0062c0f44018b04690062c11cc018b04770062c0bb4018b04670062c0b44018b02d30062c06b4018b02df0062c18cc018b048d0062c1014018b02f90062c0e24018b032d0062c1054018b02f70062c11e4018b04750062c11c4018b046f0062c1214018b046d0062c1194018b03690062c120c018b044f0062c1ac4018b02ef0062c05c4018b06b30062c0b64018b01790062c0a74018b06770062c1abc018b047b0062c0104018b04870062c1a64018b02eb0062c0b1c018b034d0062c046c018b00bb0062c031403e702e300f9c074403e701bd00f9c06cc03e701b100f9c118c03e7002300f9c15b403e7018500f9c0c7c03e702b902b34061605a6018581c480616069a018581e38061607a60185811c80616077a01858303806160c2a018582818061606e6018580c2807ce07c201f3822b807ce071a01f38285812ea03a304f900e8c144c03a301d102984031608d600c581de8031607a200c582348031608e600c5823b8031605da00c58233803160c6600c5824680316080a00c5817c8031605a600c581c48031605a200c5819680316082a00c5817b8031608f200c5823a8031608e200c5823780316090a00c582368031608ca00c581b480316090600c5817a803160d6200c58177803160cee00c5805d80316004a00c58062807ce035a01f3816f807ce089e01f380b8807ce0d6601f3816c807ce02f201f38357807ce013e01f3823d807ce008201f38243807ce0d3201f38175807ce058e01f381a6807ce035e01f380f9808be0882022f8279808be0cd6022f8152808be05ca022f8296808be0056022f82b6808be0afe022f814c808be05fe022f8166808be068a022f80a0808be08c6022f81f3808be0916022f8179808be0a32022f8117814360b5e050d818181436075e050d8286815be0936056f831f815be057e05d08012c15bc004b057b0012c00a4004b002d0012c0f9c004b047d0012c00940d6b038b023f41ace089e06b3804f81ace00fa06b3800981ace0d56059e8358c1abc0d63046b0358c0b4c0d6303890358c0b440d63032d0358c0ef40d6303d10358c18cc0d63048d0358c10140d6302f90358c10540d6302f70358c11e40d6304750358c11c40d63046f0358c12140d6303690358c120c0d6301ad0358c0b7c0d63044f0358c027c0d6302f50358c11a40d6304730358c11dc0d6302ed0358c119c0d63047b0358c01040d6304870358c1a640d6302eb0358c0b1c0d63046d0358c11940d63034d0358c0ffc0d6306150358c0ae40d6302410358c08f40d6302450358c1ac405cd) (ReplayFast.packedGroup 4 0x1608d6000581de8001607a2000582348001608e60005823b8001605da00058233800160c660005824680016080a0005817c8001605a6000581c48001605a20005819680016082a0005817b8001608f20005823a8001608e20005823780016090a000582368001608ca000582418001608420005816d8001607d600058012800160066000580d68001605be00058009800160846000583518001605c60005823d8001600820005824380016069a000581ff800160c2a0005815c8001604820005811e800160c5a000582bc8001605ce000581748001600d20005803380016000a00db834a8036e08c600db81f38036e09f200db82898036e069600db80148036e092200db810b8036e095e00db82608036e09fe00db824c8036e01b6022f81da808be057e022f8293811f202a302f500a8c11ac02a302d300a8c0e2402a3063300a8c123402a303bd00a8c0f4402a3046900a8c11cc02a3047700a8c0bb402a3046700a8c11ec02a302d100a8c06b402a302df00a8c010402a3048700a8c1a6402a302eb00a8c00b402a3042100a8c0b6c02a302c700a8c108c02a306a300a8c0b8c02a300b300a8c101402a302f900a8c19cc02a3032d00a8c105402a302f700a8c11e402a3047500a8c11c402a3046f00a8c121402a3036900a8c120c02a3046d00a8c119402a3034d00a8c0b3c02a301510117c1a24045f04b10117c085c045f02d50117c0b94045f))
def a0 : List (Nat × Nat) := [(2,0x3c01dc0e4070833c1820af054827011c07002f00f8040011), (18,0xddc6c52aa04780bc03e010007c03a00e), (22,0x1fc0f0072030015e0a904c82380e006f), (98,0x2c00f0068833c100070030817804001d), (168,0x3f81e00e405782a413208e04081c00de020), (194,0x6941dc0e807303901a00cf05802bc132091047022010c010), (222,0x1e00ee07202c015e08e03f81c008203f), (232,0xfe077030016c0b0057829813c08e), (249,0x7703901a00cf05d02c015e0ac0558294138091047022005400c), (857,0x3771b14aa80c004001fc07c02d010007c03a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb820a8036e05ee00db823c8036e08ea00db82388036e08de00db82428036e08da00db82328036e054600db832b8036e083a00db823d8036e008200db82438036e089e00db803a8036e015200db80168036e05b600db81a68036e05d600db82088036e0cf200db831b8036e00e200db80608036e014200db82268036e01fa00db815c8036e05de00db80b88107a0143044f0050c11ac014302d30050c0e24014302d10050c0cb4014303bd0050c0f44014306330050c1234014304050050c0be4014304150050c0bdc014304790050c11d4014304710050c11bc014304850050c11b4014304650050c0d34014302d90050c17f40143062d0050c0bbc014302b90050c03c4014300ed0050c0ff4014303e90050c1814014302cf0050c168c0143063902cf4024608d60091831980246091a009181de8024607a2009182348024608e60091823b8024605da009182338024605a6009181c48024605a20091819680246080a0091817c80246082a0091817b8024608f20091823a8024608e20091823780246090a009182368024608ca0091817a80246090200918151802460cae0091820e8024608f60091802080246090e009180028024605c2009182278024600ea0091805480246005a0091816d8024608aa0091806d8024605d600918208802460cf20091831b8024601820091807e8024605de009180b8802460cde00918228802460b46009182cf8024605ca0091817180246012200a1805080546077e01518178805460c7e02f2807ec11ac01fb041d007ec0ef401fb03d1007ec11a401fb0473007ec11dc01fb02ed007ec119c01fb047b007ec0b4c01fb02d1007ec010401fb0487007ec18cc01fb048d007ec113c01fb00a9007ec01d401fb0389007ec0cb401fb0405007ec0be401fb0415007ec0bdc01fb0479007ec11d401fb0471007ec11bc01fb0485007ec11b401fb0465007ec0bac01fb0411007ec18dc01fb00e9007ec030401fb0679007ec0d3401fb044b007ec172401fb03fd007ec03ec01fb066f007ec114401fb02e5007ec088c05c500fb8235803ee077a00fb81e8803ee08d200fb8239803ee08ee00fb8176803ee08ce00fb8319803ee091a00fb8202803ee05f200fb8175803ee0cf200fb8168803ee065a00fb8167803ee02d600fb832c803ee05e600fb8173803ee0c6200fb830c80ba201b7046b006dc0ef401b702d3006dc0d3401b7041d006dc0a8c01b70005006dc115401b70633006dc123401b703d1006dc11a401b70473006dc11dc01b702ed006dc119c01b70389006dc0b4401b7032d006dc101401b702f9006dc105401b702f7006dc11e401b70475006dc11c401b7046f006dc121401b7046d006dc119401b702f5006dc120401b70657006dc11ec01b70041006dc121c01b702e1006dc113c01b70075006dc02a401b7002d006dc0b6c01b7044b006dc070c01b701c1006dc0fdc01b705ef006dc0fec01b702e3006dc179401b7052f006dc066c01b7053f006dc027401b702ef006dc05c401b70677006dc114401b7015b03364027607f6009d81c480276069a009d812280276087e009d80c0802760312009d81c280276078e009d822b8027609ce009d82788027606b6009d80cb8027604ae009d828f81312005b04050016c0be4005b043b0016c19cc005b06710016c01cc0c6d000582358001605a6000581c48001605a20005819680016077a000581e8800160c660005824680016080a0005817c80016082a0005817b8001608f20005823a8001608e20005823780016090a000582348001608e60005823b8001605da000582338001608f60005816e80016035a0005816f800160082000582438001605ea000581a6800160d2e0005834c8001605d60005835480016005a000582118001608420005816d80016000a009d814f802760ca6009d8215802760bee009d812280bba000b02f50002c11ac000b02d30002c0e24000b06330002c1234000b03bd0002c0f44000b04690002c11cc000b04770002c0bb4000b04670002c11ec000b02d10002c06b4000b02df0002c0104000b04870002c1a64000b02eb0002c00b4000b04210002c0b6c000b02c70002c108c000b06a30002c0b8c000b00b30002c1014000b02f90002c19cc000b01f70002c0cb4000b04150002c0bdc000b04790002c11d4000b04710002c11bc000b04850002c0da4000b04830002c11b4000b04650002c0d34000b01510002c0014013b02d9004ec0fc4013b0179004ec17dc013b051b004ec0914013b023f004ec0a4c013b04fd004ec0bbc013b0291004ec10a4013b00c5004ec0f9c013b02e5004ec0464013b0023004ec00ac0ad90005817a8001608d600058169800160712000582108001605b600058211800160d4600058171800160166000581de8001607a2000582348001608e60005823b8001605da00058233800160c660005824680016080a0005817c800160ce60005816880016065a0005820a8001605ee0005823c8001608ea000582388001608de00058242800160906000582368001608ca000580d68001605be000580098001607d6000580128001602320005801980016000a009d817780276018a009d804e8036e0ace00db82bc8036e0ac600db80888036e021600db81478036e057600db81798036e08fa00db81c58036e08fe00db807d8036e01fa00db81738036e05e200db814581a4a013b046b004ec0b4c013b0389004ec0b44013b032d004ec0ef4013b03d1004ec18cc013b048d004ec1014013b02f9004ec1054013b02f7004ec11e4013b0475004ec11c4013b046f004ec1214013b0483004ec06b4013b02df004ec004c013b0421004ec0b6c013b0423004ec11a4013b0473004ec11dc013b02ed004ec119c013b034d004ec03dc013b00f9004ec0ba4013b02e7004ec1a94013b0217004ec0b94013b06a7004ec00ac013b009d006dc144c01b70499006dc06cc01b701b1006dc044401b7010b006dc0f4c01b703c7006dc0bcc01b7047d006dc08e401b7026d006dc09ec0a85) (ReplayFast.packedGroup 4 0x91817a80246089e0091823580246083a0091815180246000a009181708024601520091831980246091a009182028024605f20091820a8024605ee0091823c8024608ea0091832b8024600ea009181de8024607a2009182348024608e60091823b8024605da009182338024608f6009181698024605a20091802080246090e009181c480246065a009182388024608de00918242802460902009181a68024607ee009182368024608ca009180168024605b6009180488065e01b6019781fd8065e03120197816c8065e0bda019782f78065e05de019781718065e02e20197833b8065e08a2019780ad819b20313044f00c4c02a40313007500c4c11ac0313041d00c4c0ef4031303d100c4c11a40313047300c4c11dc031302ed00c4c119c0313047b00c4c0b4c031302d100c4c01040313048700c4c0e240313032d00c4c18cc0313048d00c4c1014031302f900c4c1054031302f700c4c11e40313047500c4c11c40313046f00c4c12140313046d00c4c11940313034d00c4c0fb40313063700c4c01c4031300c100c4c18b4031302b900c4c06040313017100c4c0bbc031303e900a840606089e018182d1806060c72059e80a8c11ac02a302d300a8c0d3402a303bd00a8c0b3c02a3016f00a8c18d405e100db82358036e0c6600db82468036e077a00db81e88036e08d200db82398036e08ee00db81768036e08ce00db81698036e071200db81688036e065a00db82028036e05f2))
def a1 : List (Nat × Nat) := [(2,0x3f81e00e405782380e0028), (22,0x74038b9b14aa807f03700f806002f016808003e019), (72,0xfe078030015209804701c00dc020), (78,0x1d00e4070833c1520a5050027c13a09804b824411c088), (80,0x280110078030013e090038013c07c030016808003200e), (109,0x3c019c0c005802a40fe07003700bc040019), (125,0x14e07803841bc0ce050024410207f03801b808200e), (126,0x78038419c0c004f82440fe07003700bc05a020), (168,0xf007083781a00a004081fc0e0041), (192,0x2d305002200c004000f806002d012808002200e), (196,0x3c01bc0c004f81fc0e006e01780b4040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3581fb800d6042600358019800d60aee003582ba800d601da00358149800d605d200358138800d2011302eb0044c113c0113046b0044c0b4c011303890044c0b440113032d0044c0ef4011303d10044c18cc0113048d0044c1014011302f90044c1054011302f70044c11e4011304750044c11c40113046f0044c1214011304810044c10640113008d0044c11b4011304650044c10740113034d0044c0aa4011305bb0044c0b64011300070044c10c4011300890048c0bbc012301710048c177c012300b902d14022608d6008981698022607120089816880226065a008981de8022607a20089831980226091a008982028022605f20089820a8022605ee0089823c8022608ea008982388022608de008982428022608da008982328022605d6008981a680226083a008982dd8022605b200898218802260a02008980ec8022603ae008980ed802260552008982348022608e60089823b8022605da00898233802260cf20089823d8022608320089801f80226090e008982278022609020089804680226006a008983388022605b6008981fe8022607d2008982fd802260bca0089817180226044a008981728022607aa00898037802260b46008980ad819a200df046b0037c05bc00df016b0037c0bc400df063f0179400d608d600358169800d6071200358168800d6065a003581de800d607a200358319800d6091a00358202800d605f20035820a800d605ee0035823c800d608ea00358238800d608de00358242800d608da00358232800d605d60035816c800d608620035820c800d6090200358003800d608d200358239800d608ee00358176800d608ce0035833c800d6089e00358046800d6069a003581fb800d6083a00358019800d6017600358073800d60aee003582d1800d60b6e0035815c800d601e200358076800d6059e003580b7800d605e600358173800d605d200358178800d604c200358275800d6049e00358284800d608660035815a800d60732003581d9800d60b1200358261800d607a600358159800d6069600358133800d60a2206608000c11ac000302d30000c0e24000302d10000c0cb4000303bd0000c0f44000306330000c1234000304050000c0be4000304150000c0bdc000304790000c11d4000304710000c11bc000304850000c1204000302f50000c11a4000304730000c11dc000302ed0000c119c0003047b0000c1074000302a30000c195c000300410000c121c000300350000c000400df02e10037c049c00df044f0037c0b8400df00a90037c11ac00df06330037c123400df04050037c0be400df04150037c0bdc00df04790037c11d400df02a30037c195c00df00750037c0ef400df03d10037c11c400df046f0037c190c00df041d0037c11a400df04730037c11dc00df02ed0037c119c00df047b0037c0b4c00df02d10037c010400df04870037c0e2400df032d0037c121400df046d0037c119400df034d0037c00b400df02db0037c100c00df040b0037c115401b5000182278000608d6000181de8000607a20001831980006091a000182028000605f20001820a8000605ee0001823c8000608ea000182388000608de0001801a800060c860001814a8000605460001832b8000605a6000181c48000605a20001819680006090a0001824080006069a000181fb8000605ea000182368000608ca000182348000608e60001823b8000605da0001823380006083a000181dc80006081a000182008000605b2000181758000605b60001803e80006022600018055800060d360001833880006059e000180b78000602e2000180b58000600660001805d8000605e2000181778000605e6000183168000604c20001815c8000601e200018076800060d1a000181738000605d2000181be8000604d600018127800060122000180cb8000605c600018044800060b2600018037800060aea0001814780006000201b182a2806c606b2046280cbc0e24032f034d00cbc06bc032f01f500cbc16cc032f04f300cbc0f4c032f034f00cbc09b4032f03c700cbc0d940a110091817a80246089e009182358024605a2009181de8024607a2009182348024608e60091823b8024605da00918233802460c660091824680246080a0091817c80246082a0091817b8024608f20091823a8024605460091832b8024605a6009181c480246065a009182388024608de0091824280246069a009181dc8024605b2009183218024600fa009182008024605b600918055802460d36009180b88024605de009180b78024605e2009182068024605d60091814a8024608da0091823280246022600918338802460066009183168024601e20091817380246049e009181358024605720091805d80246059e0091820e80246037e009180e0802460d1e009182a28024606b20690801ac11ac006b041d001ac0ef4006b03d1001ac11a4006b0473001ac11dc006b02ed001ac119c006b047b001ac0b4c006b02d1001ac18cc006b048d001ac1014006b02f9001ac1054006b02f7001ac11e4006b0475001ac0a8c006b0657001ac0104006b0487001ac0e24006b032d001ac11c4006b046f001ac1214006b0481001ac0d34006b03f7001ac113c006b02f5001ac0014006b02e1001ac049c006b0091001ac0a7c006b062f001ac18ec006b003d001ac00d4032f02ef00cbc1724032f03fd00cbc04a4032f069f00cbc17bc032f01c100cbc070c032f052f00cbc0274032f019b029f404a607fa01298235804a605a6012981c4804a6069a012982e4804a60c6601298246804a6083a012981de804a607a201298234804a608e60129823b804a605da01298233804a608f601298168804a6008201298243804a6024e01298054804a600ea01298196804a6080a0129817c804a6082a0129817b804a608f20129823a804a608e201298237804a6090a01298236804a608ca01298175804a608220129833c804a60c6e01298074804a602aa0129807d804a60cda01298334804a605c60129811180b92024f01290093c049c0c81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3d1006dc11a401b70473006dc11dc01b702ed006dc119c01b70633006dc123401b70405006dc0be401b702eb006dc19e401b7041d006dc11ec01b702d3006dc0b4401b70415006dc0bdc01b70479006dc11d401b70419006dc00fc01b70487006dc113c01b70389006dc0cb401b70471006dc11bc01b70485006dc120401b7008d006dc11b401b70465006dc0d3401b700db0089c168c022700bb0089c056c0227066d0089c0b8c022705fb0089c0b6c0227040703384036e011200db82358036e077a00db81e88036e08d200db82398036e08ee00db81768036e08ce00db83198036e091a00db82028036e05f200db81758036e0cf200db820e8036e05a600db81c48036e0a0200db81688036e065a00db820a8036e05ee00db823c8036e08ea00db82388036e08de00db82428036e090200db82278036e08da00db82328036e069a00db80b58036e00de00db81798036e05aa00db80488036e05b600db82038036e0ce200db80738036e006a00db814b8036e07c600db833f817d2012302d30048c0e240123034d0048c0ef4012303fd0048c0fa4012305fb0048c179401230225022d400d608d600358169800d6071200358168800d6065a003581de800d607a200358319800d6091a00358202800d605f20035820a800d605ee0035823c800d608ea00358238800d608de00358242800d608da00358232800d605d60035816c800d608620035820c800d6090200358003800d6083a00358280800d6069a) (ReplayFast.packedGroup 0 0x1b7046b006dc0ef401b7))))
def a2 : List (Nat × Nat) := [(0,0x1fc0f006002a4130070), (26,0x47c1fa0f007083381800a804c02400fe07003700f8060020), (55,0x3640f004081fc0e0041), (68,0xf006703001620af054026011c07f03801b807c020), (72,0x34a0e105982bc13e08e), (109,0x1e00e1067030015e0a804c02380fe07003700f8060020), (147,0x74038b81fc0de02f), (148,0x3c01c20ce050027c12207f038010405e02d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89820e80226077a008981e88022608d2008982398022608ee008981768022608ce0089823d8022605a600898168802260c660089824680226080a0089817c80226082a0089817b8022608f20089823a8022608320089801f80226090e00898227802260712008981968022608e20089823780226090a0089824080226011a0089828080226069a008981fb802260112012381ef8048e0246016381778058e02e20163833b8058e02c6019780b08065e02b6019782d18065e0b3a019781548065e009e0197803f8065e055e0197816c8065e030e0197834e8065e0baa0197830a8065e0a06019781c08065e02ea019782208065e0a260197828e8065e06a60197826f8065e07460197825f8065e075205f280bac0e2402eb03df00bac0d3402eb01d500bac072c02eb03c700bac05d4032f03cd00cbc1164032f039900cbc141c07b9016382358058e077a016381e88058e08d2016382398058e08ee016381768058e08ce016383198058e091a016381698058e0712016381a68058e0cda016383348058e0ad2016380828058e05c6016381728058e059a016380e98058e03ae016381108058e0a7a0163828a8058e033e016380da80f1a0247046b0091c0b4c024703890091c1074024703df0091c0adc024703bd0091c0f44024704690091c11cc024704770091c0bb4024704670091c11ec024702d10091c00fc024704870091c113c0247032d0091c18cc0247048d0091c1014024702f90091c1054024702f70091c11e4024704750091c11c40247046f0091c1214024704810091c02340247034d0091c0fdc0247046d0091c1194024700db0091c0b6c024703e90091c17ec024700910091c184c024705e30091c171c024702e30091c0b54024702250091c0ae4024702410091c08f4024702d90091c01bc024702e50091c0b9c024702e90091c01fc024700070091c114c024700e30091c02e4024700bd0091c056c024705770091c15740247066d0091c0a4c024703030091c1184024703e70091c0664024701cb0091c1524024700490091c0084024702b50091c08dc024702390091c16a4024704970091c11f40247048b0091c0484024700d30091c0cd4024702f10091c16140247063f0091c048c05e500db81ff8036e08d600db81698036e071200db820e8036e07be00db81688036e065a00db81de8036e07a200db83198036e091a00db82028036e05f200db820a8036e05ee00db823c8036e08ea00db82388036e08de00db82428036e08da00db82328036e08d200db82398036e08ee00db81768036e08ce00db81a68036e0ce600db806d8058e0c2a0163815c8058e048a0163816c8058e00fe016380038058e07d6016382bb8058e00660670806dc11ac01b702d3006dc0e2401b7041d006dc0f7c01b702d1006dc0cb401b703bd006dc0f4401b70633006dc123401b70405006dc0be401b70415006dc0bdc01b70479006dc11d401b70471006dc11bc01b70485006dc11b401b70465006dc11a401b70473006dc11dc01b702ed006dc119c01b7034d006dc0aa401b705bb006dc0b6401b70007006dc0fac01b70671006dc00cc01b70577006dc15d401b702b9006dc006401b705d701744022608d60089820e80226077a008981e88022608d2008982398022608ee008981768022608ce0089823d8022605a600898168802260c660089824680226080a0089817c80226082a0089817b8022608f20089823a8022608320089801f80226090e00898227802260712008981968022608e20089823780226090a0089824080226011a0089828080226069a008981fb8022608da008982328022605d60089833c80226011200db806d8058e05de016380b88058e020a016380b08058e02a6016380ad8058e0b460163803f8058e05b2016380c38058e02260163816d8058e0896016382e98058e0a360163815c8058e02fe016382b18058e020202e68089c101c0ce10105823580416077a010581e88041608d2010582398041608ee010581768041608ce0105831980416091a01058169804160712010581a6804160cda01058334804160ad2010581718041605ca01058166804160392010581108041604120105829e804160786010580cf80416036a03c6806dc022401b7046b006dc0ef401b703d1006dc11a401b70473006dc11dc01b702ed006dc119c01b70633006dc123401b70405006dc0be401b702eb006dc19e401b7041d006dc11ec01b702d3006dc0b4401b70415006dc0bdc01b70479006dc11d401b70419006dc00fc01b70487006dc0e2401b70501006dc0cb401b70471006dc11bc01b70485006dc120401b7034d006dc0fdc01b7044f006dc11b401b70465006dc036c020b00590082c01fc020b02d90082c061c020b03e30082c146c020b05ab0082c05fc020b02490082c0b9c020b04bf0082c0ba4020b034b0082c0d44020b04610082c0364020b01130082c065c020b02db0082c0ff4020b05fb0082c0244020b05c90082c14fc020b02e30082c0b54020b02250082c0a6c020b019d0082c19b4020b02e50082c11f4020b01630082c0514020b04a10082c0434020b02f30082c18fc020b02f10082c04c4020b010502e64065e08d6019781698065e0712019781688065e065a019781de8065e07a2019783198065e091a019782028065e05f20197820a8065e05ee0197823c8065e08ea019782388065e08de019782428065e08da019782328065e08d2019782398065e08ee019781768065e08ce019782038065e0cfe01978073819c20227046b0089c0b4c0227034d0089c0ef4022703e30089c061c022703d10089c11a4022704730089c11dc022702ed0089c119c022706330089c1234022704050089c0be4022706790089c0e24022702d10089c0cb4022704150089c0bdc022704790089c11d4022704710089c11bc022704850089c11b4022704650089c05ac0227006f0089c0bcc022702d50089c084c022702610089c0244022704e50089c0b6c0227029b0089c101c0227067f0089c039c0af5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4690044c11cc011304770044c0bb4011304670044c0224016f02b1005bc02ac016f00b70091c0294024700a70091c0b6c024702e50091c0b8c0247019b0091c0724024703bf0091c0824024704450091c10bc0247045f0091c0bbc024706770091c0534024702d90091c01fc0247012300b1c0bac02c703df00b1c0fec02c7051500b1c07ac09ed014d816980536069a014d81de805360b76014d8225805360786014d80f580f2a0247044f0091c0234024702d30091c0b440247003f0091c18cc024703d10091c001c024704310091c177c024700f30091c045c024700b90091c0394024705670091c158c0247059b0091c161c0247014d0091c040c024700ff0091c0cdc024704ad02d04022608d6) (ReplayFast.packedGroup 2 0x44c11ac011303bd0044c1074011302d30044c0e24011305010044c18cc0113048d0044c1014011302f90044c1054011302f70044c11e4011304750044c1064011302d10044c0cb4011303d10044c11c40113046f0044c1214011304810044c0d34011303f70044c113c0113046d0044c11940113))))
def a3 : List (Nat × Nat) := [(68,0x1e00c005782a013008e03f81c00dc020), (109,0xf0070833c15e08e03f81c008203e014808003e019), (130,0xe2e17e07802c015e0ad04e823810007f03801b80bc03e), (137,0xddc6c52aa04780bc04f01f008003e019), (186,0x72037c1b80d006782bc15a0ab0528244118089)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x790018c10740063047b0018c00fc006304870018c049c006300a90018c01bc0063065d0018c01cc006300e90018c044c006300fb0018c0ff405b50021823580086077a002181e88008608d2002182398008608ee002181768008608ce0021831980086091a002182028008605f200218175800860cf2002181698008607120021816880086065a0021820a8008605ee0021823c8008608ea002182388008608de002182428008608da0021823280086003e0021820880086089e0021820c8008600f20021820e8008608f60021801f80086090e002180938008601520021824080086069a0021816c800860c920021800380086059e002180b78008602d6002180378008605e200218179800860cba0021801a8008600e200218089800860aee0021816d800860572002181fe8008607d20634800fc11ac003f041d000fc0ef4003f03d1000fc11a4003f0473000fc11dc003f02ed000fc119c003f047b000fc0b4c003f02d1000fc18cc003f048d000fc1014003f02f9000fc1054003f02f7000fc11e4003f0475000fc1064003f003f000fc121c003f044f000fc0e24003f032d000fc11c4003f046f000fc1214003f0481000fc0234003f046d000fc1194003f034d000fc0b84003f001f0010c0a54004303b90010c1034004304010010c0b64004302eb0010c0b6c0043007f0010c001c004306790010c1a64004300ab0010c044c004300330010c02ec004305df0010c16dc004302ef0010c00d405e5001f81708007e08d6001f820e8007e077a001f81e88007e08d2001f82398007e08ee001f81768007e08ce001f823d8007e05a6001f81688007e0c66001f82468007e080a001f817c8007e082a001f817b8007e08f2001f823a8007e0832001f801f8007e090e001f81c48007e0a02001f81a68007e07ee001f82278007e0112001f81638007e0d32001f81758007e003e002181588008601560021805280086014e002180de8008605b6002181728008605c6002180e98008603ae002181fd8008603360021828a80086085e002180f5813da003f046b000fc18cc003f048d000fc1074003f03bd000fc0f44003f0469000fc11cc003f0477000fc0bb4003f0467000fc11ec003f02d3000fc0b44003f0405000fc0be4003f0415000fc0bdc003f0479000fc11d4003f0419000fc00fc003f0487000fc0b84003f0089000fc1a64003f02eb000fc0b1c003f044f000fc0e24003f032d000fc11c4003f046f000fc1214003f0481000fc0234003f046d000fc1194003f034d000fc02dc003f0021000fc0aa4003f0057000fc0164003f004f000fc01fc003f02d9000fc036c003f02ef000fc19dc003f00e3000fc0ae4003f023f000fc090c003f069d000fc0ba4003f02e7000fc0474003f0101000fc124c003f0571000fc0cf4003f0489000fc1904003f039f000fc0d14003f001f0018c0c04006303330018c0b6c006304630018c11fc006303fb0018c0e2c0b85001f80808007e023a001f808c8007e0ce2001f830e8007e07ce001f800f800c60062010782908041e061a0107823f8041e0956010781c58041e020e049c8071c0ef401c702d30071c0e2401c705010071c0d3401c703f70071c061c01c705d50071c185401c705030071c0dfc01c703810071c05d401c7051d0071c110401c705130071c186c01c704df0071c0e8c01c704bf0071c0ea40be500db81c48036e069a00db81ff8036e048a06148010c113c0043046b0010c0b4c004303890010c0b440043032d0010c0ef4004303d10010c18cc0043048d0010c1014004302f90010c1054004302f70010c11e4004304750010c11c40043046f0010c1214004304810010c1064004302e10010c1074004304690010c11cc004304770010c0bb4004304670010c11ec0043003f0010c121c004300890010c1a64004302eb0010c02dc004302c70010c0234004305010010c168c0043011b0010c02ec00430021006dc0bbc01b70677006dc0b8401b7046b006dc0ef401b7041d006dc0b4c01b70389006dc140401b702d1006dc0cb401b703d1006dc18cc01b7048d006dc101401b702f9006dc105401b702f7006dc11e401b70475006dc11c401b7046f006dc121401b70481006dc0d3401b703f7006dc036c01c702d90071c16ec01c701870071c1a7401c705d50071c185401c705030071c0dfc01c703810071c05d401c7051d0071c110401c705130071c186c01c702a10071c137c01c703a30071c12fc01c703a902f94036e08d600db81698036e071200db81688036e065a00db81de8036e07a200db83198036e091a00db82028036e05f200db820a8036e05ee00db823c8036e08ea00db82388036e08de00db82428036e08da00db82328036e08d200db82398036e08ee00db81768036e08ce00db81a68036e01a600db816d8036e07f600db83568036e0ace00db82b18036e01fe00db80808036e08fe00db81738036e071600db82ee8036e08fa00db811d8036e020e02e88069c0fac0ce10021805e800860172002180718008608d60021831980086091a0021820e80086077a002181e88008608d2002182398008608ee002181768008608ce0021823d8008605a60021816880086007e00218243800860d320021817580086058e002181c480086065a002182028008605f20021820a8008605ee0021823c8008608ea002182388008608de002182428008609020021804680086069a002181fb8008608da002182328008601b60021816d8008607d2002182fd800860122002182e3800860bc6002181718008605aa0021816c8008605720021812080086047a00218003800860aee002182ae8008605ce00218174800860526002181818008608c2002181f3800860332002180e5800860a920021802480086004200d3815a8034e046e00d3811c8034e0b5200d3824b8034e08fa00d382458034e024200d38069804360686010d8178804360b0a010d831f80436021a02f2805bc11ac016f0171005bc01bc016f02ef005bc0b54016f00db005bc024405b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x48d0010c1014004302f90010c1054004302f70010c11e4004304750010c10640043001f0010c01e40043041d0010c0ef4004303d10010c11a4004304730010c11dc004302ed0010c119c0043047b0010c0b4c004302d10010c00fc004304870010c049c004300a90010c0e240043032d0010c11c40043046f0010c1214004304810010c02340043046d0010c1194004302eb0010c1044004306790010c0084006302ef0018c05c4006305a30018c03040063015b0018c1634006305910018c15a4006300470018c0d1c0c81002182358008605a6002181c48008605a20021819680086077a002181e8800860c660021824680086080a0021817c80086082a0021817b8008608f20021823a8008608e20021823780086090a002182368008608ca0021800f8008605d60021820880086089e0021820c8008600f20021820e8008608d2002182398008608ee002181768008608ce0021823d80086007e0021824380086024e002180548008609020021804680086069a00218010800c6006200358322800d60c8e003582d1800d60b9200358171800d60182003581118196a0063046b0018c0b4c0063034d0018c0ef4006303e30018c0f44006304690018c11cc006304770018c0bb4006304670018c18cc0063048d0018c1014006302f90018c0bac006306790018c0e24006302d10018c0cb4006304150018c0bdc006304790018c11d4006304710018c11bc006304850018c11b4006304650018c10440063) (ReplayFast.packedGroup 0 0x10c113c0043046b0010c18cc0043))))
def a4 : List (Nat × Nat) := [(15,0x78030015009803f81c005c020), (16,0x7803381800a804c01fc0e0020), (105,0xddc6c52aa04780bc03e010007c032011), (109,0xee072038419e0b0057829412208e), (113,0x34a0ee072034019e0b005782a013009104700b804c010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b81268026e0722009b82a48026e0cb2009b82a38026e0762009b82698026e04ce03d28010c11ac004302d30010c0e240043034d0010c1724004302b10010c0ff40043041d0010c0ef4004303d10010c11a4004304730010c11dc004302ed0010c119c0043047b0010c0b44004306330010c1234004304050010c0be4004304150010c0bdc004304790010c11d4004304190010c00fc004304870010c0cb4004304710010c11bc004304850010c11b4004304650010c0bac004306790010c0084013702e1004dc01e401370411004dc00c40137008d004dc088c013702e3004dc010c0137066d004dc05540b19008d823580236083a008d81de8023607a2008d82348023608e6008d823b8023605da008d82338023608f6008d81698023605a2008d801f80236090e008d831980236091a008d8172802360cb6008d80aa819a20063046b0018c0b4c006303890018c0b440063032d0018c0ef4006303d10018c18cc0063048d0018c1014006302f90018c1054006302f70018c11e4006304750018c11c40063046f0018c12140063046d0018c1194006302eb0018c1044006300790018c10740063006f0018c03ec006300e9032e4008608d6002181de8008607a2002182348008608e60021823b8008605da00218233800860c660021824680086080a0021817c8008605d60021833c8008605a6002181c480086069a002182e48008605620021820e800860a02002181fb80086030e0021823d8008605a20021820a8008605ee0021823c8008608ea0021820c80086007e0021824380086065a002182388008608de002182428008608da00218232800860baa002182fd800860122002182dd80086044a0021815c800860492002181258008605c60021816a800860a36002181728008605d20021817380086097e00218037800860cd2002181a58008602ba002180ac8008602be0021833a8008608c20021830c8008607160021806c800860616002182e08008606120021823e80086018e002180a280086091200218320800860afe0021825080086073e0021804d80086094e002181798008601c20021831f800860ae60021809080bc2003f046b000fc1074003f03bd000fc0f44003f0469000fc11cc003f0477000fc0bb4003f0467000fc11ec003f02d3000fc0b44003f0633000fc1234003f0405000fc0be4003f0415000fc0bdc003f0479000fc11d4003f0001000fc1064003f003f000fc121c003f044f000fc0e24003f032d000fc11c4003f046f000fc1214003f0481000fc0234003f0501000fc0d34003f03f7000fc0bd4003f001f0010c02a4004301270010c0084006301070018c0bbc00630031005ec02f4021b040f001a4041e089e0107803c8041e08d6010783198041e091a0107820e8041e077a010781e88041e08d2010782398041e08ee010781768041e08ce0107823d8041e05a6010781688041e007e010782438041e024e010780548041e0712010781968041e080a0107817c8041e082a0107817b8041e08f20107823a8041e08e2010782378041e090a010782368041e08ca010781a68041e02e20107833b8041e0b460107801a8041e0182010780ad8041e0cda010783348041e0ad2010781718041e05ca010780238041e08760107816d8041e07f60107811181762017b02f5005ec0004017b0021005ec113c017b046b005ec18cc017b048d005ec1014017b02f9005ec1054017b02f7005ec11e4017b0475005ec1064017b001f005ec01e4017b041d005ec0ef4017b03d1005ec11a4017b0473005ec11dc017b02ed005ec119c017b047b005ec0b4c017b02d1005ec00fc017b0487005ec049c017b00a9005ec0a9c017b0389005ec0cb4017b0471005ec11bc017b0485005ec1204017b008d005ec1404017b034d005ec0fdc017b03ff005ec00c4017b05a3005ec0304017b00bd0083c056c020f00350083c0a5c020f01870083c0f8c020f02450083c17d4020f05050083c075c020f028f0083c0224020f06730083c0b6c020f05c90083c02dc020f02e30083c14bc020f00430083c066c020f05a90083c1394020f053f0083c0b0c020f025f0083c096c020f03510083c115c020f03f90083c12fc020f024d0083c0e44077500b78235802de05a600b781a6802de071200b782e3802de048a00b781de802de0b7a00b78314802de033200b780ce802de07ca00b781e3802de045a03f88044c11ac011306330044c12340113041d0044c0ef4011303d10044c11a4011304730044c11dc011302ed0044c119c0113047b0044c0b4c011302d10044c00fc011304870044c049c011303890044c0cb4011304050044c0be4011304150044c0bdc011304790044c11d4011304710044c11bc011304850044c11b4011304650044c0d340113066d0044c19a4011305690044c0b8c011302e50044c011c0113043b0044c0b6c0113022302e44011e0b1a004782c88011e008e008981a381902006b044f001ac01e4006b046b001ac0b4c006b0389001ac0b44006b032d001ac0ef4006b03d1001ac18cc006b048d001ac1014006b02f9001ac1054006b02f7001ac11e4006b0475001ac11c4006b046f001ac1214006b046d001ac1194006b02d9001ac0fb40c91003181ff800c600f200318235800c60c6600318246800c6083a003181de800c607a200318234800c608e60031823b800c605da00318233800c608f600318169800c605a20031801f800c6090e00318093800c60152003181a6800c6059e003180b7800c602d600318037800c605e200318179800c604c200318018800d605b2003581f1800d6048a01508018c11ac006302d30018c0e24006302d10018c0cb4006303bd0018c0f44006306330018c1234006304050018c0be4006304150018c0bdc006304790018c11d4006304710018c11bc006304850018c11b4006304650018c1074006300070018c0fb40063065d0018c01c4006305770018c15d4006302b90018c0a4c006300190018c13a4006302e90018c093c006302710018c11640825) (ReplayFast.packedGroup 3 0x2c7001dc1a64007705c7017540086089e0021823580086077a002181e8800860c660021824680086080a0021817c80086082a0021817b8008608f20021823a8008608e20021823780086003e002183178008605a6002181c48008605a20021819680086090a0021824080086007a002181778008607fa002181a6800860c76002182e480086083a00218000800860a02002181fb80086030e0021818a8008606220021801d8008606260021832180086053e0021817a800860042009b82e38026e016e009b81228026e07be009b82978026e0bea009b82828026e0412009b80cd8026e03a6009b82728026e0a7e009b81308026e04be009b812d8026e06a2009b822b8026e07f2009b81e38026e097e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bd0000c0f44000306330000c1234000304050000c0be4000304150000c0bdc000304790000c11d4000304710000c11bc000304850000c11a4000304730000c11dc000302ed0000c119c0003047b0000c10740003034d0000c120400030001000fc1064003f003f000fc121c003f001f0010c18bc0043063b0010c00f4004302ef0010c00840077) (ReplayFast.packedGroup 0 0xc113c000302f50000c11ac000302d30000c0e24000302d10000c0cb40003))))
def a5 : List (Nat × Nat) := [(0,0xfe0780300130070), (24,0x1e00e106f033814009104081fc0e006e02080f805e029), (26,0x1e00c004802000e006e01f00bc052020), (35,0xe8071709701ec0dc03e01800bc05200e), (68,0x17e09703c01c209104001fc0e005e01f00c005e029), (70,0x7802e810007f03801b80bc03e01800bc05200e), (91,0x3c01c80e106782dc15a09f04e824411c06e), (131,0x1e00cf06001fc0e006101c00bc052020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x479004dc11d401370471004dc11bc01370485004dc11b401370465004dc11a401370473004dc11dc013702ed004dc119c01370407004dc19fc013700e70012401f608d6007d820e801f6077a007d81e8801f608d2007d8239801f608ee007d8176801f608ce007d823d801f605a6007d8168801f6007e007d8243801f60c66007d8246801f6080a007d817c801f60cf2007d8227801f60712007d81a6801f600fe007d801e801f605b6007d8200801f60bf6007d8048801f605c6007d816a801f6010e007d8037801f60b46007d80ad819b2007b046b001ec0b4c007b0389001ec0b44007b032d001ec0ef4007b03d1001ec18cc007b048d001ec1014007b02f9001ec1054007b02f7001ec11e4007b0475001ec11c4007b046f001ec1214007b046d001ec1194007b0431001ec113c007b007f001ec11a4007b0473001ec11dc007b02ed001ec119c007b0679001ec0da4007b0483001ec0094007b0033001ec02ec007b003d003ec167c00fb05a3003ec0c9c00fb005b02ba400f608d6003d81de800f607a2003d8234800f608e6003d823b800f605da003d8233800f60c66003d8246800f6080a003d817c800f605a6003d81c4800f605a2003d8196800f6082a003d817b800f608f2003d823a800f608e2003d8237800f6090a003d8236800f608ca003d81b4800f60906003d833c800f60862003d8012800f60176003d8019800f6089e003d803f800f6083a003d823d800f6007e003d8243800f6059e003d80b7800f602d6003d8037800f605e2003d8179800f604a6003d801e801f605ca007d8105801f6077e007d8171801f6010e007d82c9801f6064e007d818e801f60656007d82ba801f60abe007d8001801f601da007d81f3801f605d2007d8138801f604ba007d82e8801f6059a007d813e801f604fe007d8245801f608fa007d806f8127a007b046b001ec0ef4007b03d1001ec11a4007b0473001ec11dc007b02ed001ec119c007b0633001ec1234007b0405001ec0be4007b02d3001ec0e24007b02d1001ec0cb4007b0415001ec0bdc007b0479001ec11d4007b0471001ec11bc007b0485001ec11b4007b0465001ec19e4007b0431001ec0094007b00bb001ec00cc007b044f001ec01fc007b0099001ec00ac007b0593001ec016c007b060f001ec15d4007b02b9001ec03b4007b0293001ec0ca4007b02e9001ec09c4007b025d001ec13a4007b0509001ec0ad4007b0399001ec11f4007b0145024f4007e08d6001f81698007e0712001f81688007e065a001f81de8007e07a2001f83198007e091a001f82028007e05f2001f820a8007e05ee001f823c8007e08ea001f82388007e08de001f82428007e0002001f81b48007e0906001f82278007e05ea001f820e8007e0546001f832b8007e003e003d814f800f60c86003d8317800f60c76003d801c800f6000a003d8177800f6025202e0800fc113c003f02a3000fc00ec003f046b000fc1074003f03bd000fc0f44003f0469000fc11cc003f0477000fc0bb4003f0467000fc11ec003f02d3000fc0b44003f0633000fc1234003f0405000fc0be4003f0415000fc0bdc003f0479000fc11d4003f0657000fc0104003f0487000fc0e24003f032d000fc11c4003f046f000fc1214003f0001000fc0da4003f0483000fc027c003f02eb000fc0bd4003f046d000fc1194003f001f001ec0bbc007b0171001ec00f400fb02e1003ec01d400fb0411003ec18dc00fb00c102cf400f6089e003d801d800f608d6003d8319800f6091a003d8202800f605f2003d820a800f605ee003d823c800f608ea003d832b800f605a6003d81c4800f605a2003d8196800f6077a003d81e8800f608e2003d8237800f6090a003d8000800f606d2003d8241800f605ea003d8236800f608ca003d8234800f608e6003d823b800f605da003d8233800f6083a003d81a6800f6000a003d8010800f60802003d816c800f60d6602da801dc0bd40077046b001dc1074007702d3001dc0e240077034d001dc02a4007700ab001dc0b84007702db001dc10040009001f82358007e083a001f81de8007e07a2001f82348007e08e6001f823b8007e05da001f82338007e08f6001f81698007e05a2001f83198007e091a001f82028007e05f2001f820a8007e05ee001f823c8007e08ea001f81518007e0cae001f80208007e090e001f817a8007e05d6001f833c8007e0712001f81968007e08e2001f82378007e090a001f80008007e06d2001f82418007e089e001f82368007e08ca001f800f800ee05b2003b8010800ee05c2003b803a800ee0822003b831b800ee01fa003b8039800ee004a02da8010c11ac0043041d0010c0b4c004303890010c0d34004303b900024007e08d6001f820e8007e077a001f81e88007e08d2001f82398007e08ee001f81768007e08ce001f823d8007e05a6001f81688007e0c66001f82468007e080a001f817c8007e082a001f817b8007e08f2001f823a8007e0546001f832b8007e0082001f82438007e05ea001f81758007e0cf2001f81c48007e065a001f82388007e08de001f82428007e0002001f81b48007e0906001f82278007e08da001f82328007e00fa001f82188007e003e00218170800860c6e0021803980086004a0021816d8008607fa0188800fc11ac003f02d3000fc0e24003f02d1000fc0cb4003f03bd000fc0f44003f0633000fc1234003f0405000fc0be4003f0415000fc0bdc003f0479000fc11d4003f0471000fc11bc003f0485000fc0004003f0369000fc120c003f02a3000fc195c003f0013000fc11b4003f0465000fc0bac003f0431000fc113c003f007d000fc027c003f02f5000fc11a4003f0473000fc11dc003f02ed000fc119c003f0679000fc1074003f034d000fc0014003f0401000fc0b6c003f0025000fc1acc003f06ab000fc00cc003f02cf000fc05bc003f0593000fc18b4003f0575000fc0bc4003f02ab000fc0ae4003f00f1000fc0a3c003f0253000fc0b9c003f026b000fc1a4c003f0545000fc0d640d21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3d8169800f60712003d8168800f6065a003d81de800f607a2003d8319800f6091a003d8202800f605f2003d820a800f605ee003d823c800f608ea003d8238800f608de003d8242800f608da003d8232800f600fa003d8170800f60822003d8227800f600f2003d8054800f606d2003d8241800f6083a003d81a6800f605b2003d801a800f6007a00bd8167802f602de00bd80b5802f600de00bd816d802f605e200bd8179802f60cba00bd81f4802f607fa00bd8129802f600e200bd80a8802f609de00bd815c802f604ba00bd82af802f6002a02e8803ec113c00fb046b003ec0b4c00fb0389003ec0d3400fb03bd003ec01f4017b00ab005ec029c017b02db005ec0b8c017b040102fd401f608d6007d820e801f6077a007d81e8801f608d2007d8239801f608ee007d8176801f608ce007d823d801f605a6007d8168801f6007e007d8243801f60c66007d8246801f6080a007d817c801f60cf2007d81c4801f6065a007d820a801f605ee007d823c801f608ea007d8238801f608de007d8242801f606d2007d8241801f6089e007d81a6801f600fa00bd816c802f607c600bd81dc802f60baa00bd804d802f605b600bd82fd802f6012200bd82e4802f605c600bd816a802f6044a00bd8043802f600de00bd8172802f60cda00bd804c802f602b6059c804dc11ac013702d3004dc0e24013702d1004dc0cb4013703bd004dc0f4401370633004dc123401370405004dc0be401370415004dc0bdc0137) (ReplayFast.packedGroup 0 0xf608d6))))
def a6 : List (Nat × Nat) := [(15,0x3f81e00ce06002a40e006e), (16,0x1fc0f005782440e0028), (29,0x1fc0f0038010407e028), (30,0x7803841800ad04c82400fe070037013c052020), (62,0x7803841800af05682640fe070037013c052020), (77,0x7803841a209103801b80bc04f01f008003e01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f81968007e077a001f81e88007e0c66001f82468007e080a001f817c8007e082a001f817b8007e08f2001f823a8007e08e2001f82378007e090a001f80008007e06d2001f82418007e089e001f817a8007e08da001f82328007e08d2001f82398007e08ee001f81768007e08ce001f823d8007e083a001f81a68007e05d6001f833c8007e003e0031820c800c60a020031801f800c6090e0031801e800c6053e00318321800c60c5e0031831d800c6064a0031801c800c6063600318191800c605de003181fe800c60b9200318158800c600fa00318170800c600f200318208800c6006200bd8046802f6044600bd8171802f6010e00bd8336802f602b60598803ec11ac00fb02d3003ec0e2400fb034d003ec172400fb02b1003ec0ff400fb041d003ec0ef400fb03d1003ec11a400fb0473003ec11dc00fb02ed003ec119c00fb047b003ec0b4400fb003f003ec121c00fb0633003ec123400fb0405003ec0be400fb02eb003ec19e400fb044f003ec0cb400fb0415003ec0bdc00fb0479003ec11d400fb0471003ec11bc00fb0485003ec11b400fb0465003ec175400fb05bb003ec17ec00fb0091003ec089400fb02b9003ec092400fb024b003ec0b8c00fb02d5003ec0b9400fb02e9003ec0b9c00fb0087003ec01bc00fb0669003ec057400fb015b003ec059400fb0157003ec056400fb015f003ec166400fb0619003ec015c00fb0059003ec013c00fb007d005ec0bc4017b063f005ec0bcc017b053b005ec0504017b0597005ec15fc017b02c5005ec0a94017b030b005ec1474017b01830230401f60262007d82e5801f60ab6007d823f801f60532007d817f801f60716007d829f801f608c6007d81a580f02007b046b001ec0ef4007b03d1001ec11a4007b0473001ec11dc007b02ed001ec119c007b0633001ec1234007b0405001ec0be4007b02eb001ec19e4007b02d3001ec0e24007b02d1001ec0cb4007b0415001ec0bdc007b0479001ec11d4007b0471001ec11bc007b0485001ec0da4007b0483001ec113c007b041d001ec0d34007b003d003ec0bbc00fb0171003ec02f400fb02b1003ec02a400fb00ab003ec029400fb00a7003ec0b8400fb02db003ec0b9400fb02e3003ec01f4021b04010086c0724021b01930086c0efc021b008f0086c0b64021b05bb0086c06ac021b03c30086c0f2c021b01b50086c0684078d008f82278023e08d6008f81698023e0712008f81688023e065a008f81de8023e07a2008f83198023e091a008f82028023e05f2008f820a8023e05ee008f823c8023e08ea008f82388023e08de008f82428023e08da008f82328023e00fe008f82188023e011e010d807e804360b36010d808d804360172010d82b3804360652055e807ec0c9c01fb032b007ec157c01fb011702b34023e00fe008f82358023e05a6008f81c48023e05a2008f81968023e077a008f81e88023e0c66008f82468023e080a008f817c8023e082a008f817b8023e08f2008f823a8023e08e2008f82378023e090a008f82368023e08ca008f8047803f600b600fd8178803f60c1a00fd831f803f6022e00fd8179803f602220566805ec113c017b0171005ec11ac017b041d005ec0ef4017b03d1005ec11a4017b0473005ec11dc017b02ed005ec119c017b047b005ec0b4c017b02d1005ec00fc017b0487005ec18cc017b048d005ec1014017b02f9005ec19e4017b0389005ec0cb4017b0415005ec0bdc017b0479005ec11d4017b0471005ec11bc017b0485005ec11b4017b0465005ec02f401fb02e1007ec01e401fb0411007ec038401fb00c1007ec056c01fb004702b4402f6089e00bd80b8802f608d600bd820e802f6077a00bd81e8802f608d200bd8239802f608ee00bd8176802f608ce00bd823d802f605a600bd8168802f6007e00bd8243802f60c6600bd8246802f6080a00bd817c802f60cf200bd81c4802f6065a00bd820a802f605ee00bd823c802f608ea00bd8238802f608de00bd8242802f606d200bd8241802f608da00bd8232802f6069a00bd803e802f60cce00bd8331802f605b600bd8200802f6017a00fd816c803f60b7600fd8070803f600aa00fd82ce803f6014600fd804c803f6065600fd8179803f605ca00fd82b3803f6039200fd8112803f602c200fd828b803f6078600fd8336803f6074e00fd8171803f607a600fd8301803ee04de064a8070c113c01c3046b0070c0b4c01c303890070c0b4401c3032d0070c0ef401c303d10070c18cc01c3048d0070c101401c302f90070c105401c302f70070c11e401c304750070c11c401c3046f0070c121401c305a30070c114c01c3064f0070c021c01c3008f0070c0b9401c302f30070c0b8c01c302f10070c0efc0c7d00bd8227802f608da00bd8232802f600fe00bd8218802f60c7a00bd82cf802f6022e00bd81958159a00fb046b003ec107400fb02d3003ec0e2400fb034d003ec0ef400fb02b9003ec03cc00fb00ef003ec03ac00fb02d9003ec0b9c00fb02e9003ec16ec00fb03b9003ec05ec00fb018b0281400f608d6003d81de800f607a2003d8234800f608e6003d823b800f605da003d8233800f60c66003d8246800f6080a003d817c800f605d6003d833c800f605a6003d81c4800f605a2003d8196800f6082a003d817b800f608f2003d823a800f608e2003d8237800f6090a003d81b4800f60906003d8227800f608da003d8232800f6069a003d803e800f605c2003d8054800f600f2003d8208800f6007a00bd81f1802f6017a00e181fe803860b9200e1801880386011a00e1832380386044602e2805ec11ac017b02d3005ec0e24017b02d1005ec0cb4017b03bd005ec0f44017b0633005ec1234017b0405005ec0be4017b0415005ec0bdc017b0479005ec11d4017b0471005ec11bc017b0485005ec11b4017b0465005ec0bac017b0411005ec113c017b0079005ec02a4017b0469005ec11cc017b0477005ec0bb4017b0467005ec19e4017b041d005ec0b6c017b0645005ec0094017b006f005ec01cc0cb9) (ReplayFast.packedGroup 3 0x469003ec11cc00fb0477003ec0bb400fb0467003ec11ec00fb02d3003ec0b4400fb0041003ec121c00fb0633003ec123400fb066f003ec19b400fb02e5003ec088c05c5003d8227800f600ea003d8235800f6083a003d81de800f607a2003d8234800f608e6003d823b800f605da003d8233800f608f6003d8169800f605a2003d8020800f6090e003d81c4800f6065a003d8319800f6091a003d8202800f605f2003d820a800f605ee003d823c800f608ea003d8238800f608de003d8242800f608da003d8232800f607da003d80c4800f60c6e003d816d800f600e6003d8339800920063046b0018c1074006302d30018c0e240063034d0018c10340009001f82358007e05a6001f81c48007e05a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd81c4802f6065a00bd81de802f607a200bd8238802f608de00bd8242802f606d200bd8241802f6083a00bd81a6802f6032600bd82de802f6044600bd82dc802f6053600bd81ae802f605ca00bd822c802f6093600bd827e802f6078200bd802f802f6057e00bd8118802f60b1e00bd81628148a00fb046b003ec107400fb03bd003ec0f4400fb) (ReplayFast.packedGroup 1 0xbd805f802f6052600bd8235802f60c6600bd8246802f6080a00bd817c802f6082a00bd817b802f608f200bd823a802f6054600bd832b802f605a200bd8169802f6035a))))
def a7 : List (Nat × Nat) := [(15,0x1fc0f006703000e006e), (24,0x1fc0f006782bc0e0028), (30,0x78037818007f03801b807c02f016808003a011), (62,0x2fc0f006002fc13e08003f81c00dc05e01f00c005a020), (71,0x1b2078030010007003081780a004f014808003a011), (94,0x5041e00e1068033c17e0b805b82a414009f04c823811a07001e00c005e020), (112,0x140078030010007001f00c0052020), (125,0x1fa0eb05d82c015a08c), (126,0x10006102f014007a030010007402200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x477003ec0bb400fb0467003ec18cc00fb048d003ec101400fb02f9003ec19dc00fb0171003ec0b4400fb032d003ec105400fb02f7003ec11e400fb0475003ec11c400fb046f003ec121400fb046d003ec119400fb00e1003ec198c00fb00bb003ec1ab400fb03fb003ec0b6c00fb03eb0012401be08d6006f8169801be0712006f8168801be065a006f81de801be07a2006f8319801be091a006f8202801be05f2006f820a801be05ee006f823c801be08ea006f8238801be08de006f8242801be06d2006f8241801be089e006f8234801be08e6006f823b801be05da006f8233801be083a006f81a6801be07fe006f8037801f6081e007d81f1801f6048a007d82ea801f602a2007d82fb801f605c2007d8154801f603b6007d80ec801f60152007d8282801f601c2007d80bd801f606ee007d81b6801f602e6007d8060801f602b6007d822c801f609da007d8278801f6078e007d8044801f604ca007d8339801f605b6007d829f801f60346007d81b3801f60a4a04b48037c0ffc00df02c10037c113c00df046b0037c0b4c00df03890037c0b4400df032d0037c0ef400df03d10037c18cc00df048d0037c101400df02f90037c105400df02f70037c11e400df04750037c11c400df046f0037c121400df046d0037c119400df041d0037c0d3400df02d90037c01fc00df007d0037c0b6c00df04030037c0fa400df05e50037c0ac400df009f0037c0b8400df03ed0037c00d400df02cf0037c01bc01730151005cc179c0173065d005cc0ae4017302e7005cc01c40c01009f81ff8027e08d6009f81698027e0712009f81a68027e077a009f81f48027e0806009f82f28027e0562009f82278027e00fe009f81688027e065a009f81e88027e0c66009f82468027e080a009f817c8027e082a009f817b8027e08f2009f823a8027e08e2009f82378027e090a009f820e8027e07be009f80488027e044a009f82f18027e05aa009f81728027e0572009f81208027e047a009f80378027e08a6009f81738027e05d2009f805c8027e0016009f800a8157200fb044f003ec01fc00fb03ff003ec11ac00fb02d3003ec0e2400fb02d1003ec0cb400fb03bd003ec0f4400fb0633003ec123400fb0405003ec0be400fb0415003ec0bdc00fb0479003ec11d400fb0471003ec11bc00fb0485003ec11b400fb0465003ec11a400fb0473003ec11dc00fb02ed003ec119c00fb041d003ec0d3400fb0673003ec02ac00fb03eb003ec009400fb0033003ec01cc00fb00bb003ec038400fb006f003ec197400fb02e1003ec0f7c00fb040d003ec006400fb000b003ec0b9c00fb024102ee4006608d6001981698006607120019816880066065a001981de8006607a20019831980066091a001982028006605f20019820a8006605ee0019823c8006608ea001982388006608de001982428006608da0019823280066069a00198307800660aea0019815c800660032007d82eb80ba20077001f001dc11ac007702d3001dc0e24007702d1001dc0cb4007703bd001dc0f4400770633001dc123400770405001dc0be400770415001dc0bdc00770479001dc11d400770471001dc11bc00770485001dc000400770369001dc120c0077044f001dc10740077034d001dc0a8c007701ad001dc00c40077003b003ec0a7c00fb0643003ec18bc00fb063b003ec00e400fb0321003ec0fec00fb05e5003ec05e400fb02ef003ec171c00fb0245003ec17dc00fb043f003ec06fc00fb01bb003ec070c00fb0075003ec0d7400fb01a5003ec069c00fb03c7003ec13f400fb03c1003ec14bc00fb0435003ec16e400fb0519003ec102400fb0231003ec116400fb03a5003ec148c00fb03ab01e9401d607f600758169801d60712007581a6801d6077a007582aa801d60a7e00758278801d60322007580ca801d6088e007581e3801d608ae007581b0801d60a16007581f2801d6074a04ba801ec11ac007b03bd001ec0f44007b0469001ec11cc007b0477001ec0bb4007b0467001ec18cc007b048d001ec19b4007b0669001ec0b8c007b02230172400ee089e003b8235800ee0c66003b8246800ee080a003b817c800ee082a003b817b800ee08f2003b823a800ee0546003b832b800ee003e003b8018800ee05c2003b803a800ee083a003b81de800ee07a2003b8234800ee08e6003b823b800ee05da003b8233800ee08f6003b8169800ee05a2003b8020800ee090e003b81c4800ee065a003b8238800ee08de003b8242800ee0002003b81b4800ee0906003b804f800ee0076003d817a800f608da003d8232800f6007a007d8177801f602e2007d833b801f60b3e007d8337801f60182007d80ad801f605ca007d831b801f60cda007d814a801f607da007d821d801f605c6007d816c801f605b6007d8111819ea007b044f001ec11ac007b0633001ec1234007b0405001ec0be4007b0415001ec0bdc007b0479001ec11d4007b02a3001ec195c007b001f001ec00c4007b02e1001ec01d4007b041d001ec0ef4007b03d1001ec11a4007b0473001ec11dc007b02ed001ec119c007b047b001ec0b4c007b02d1001ec0104007b0487001ec0e24007b032d001ec11c4007b046f001ec1214007b0001001ec0da4007b0483001ec027c007b003b001ec06b4007b02f5001ec11b4007b0465001ec0d34007b03ff001ec00f400fb02d9003ec103c00fb0179003ec0f8c00fb0245003ec141400fb0151003ec17dc00fb0293003ec167c00fb01bf003ec030400fb00c3003ec053c00fb015b003ec18dc00fb043b003ec0b6c00fb05c9003ec01f4017b00bd005fc0b8c017f052f005fc0ab4017f01a5005fc1554017f053f005fc13b4017f04f1005fc0a64017f0191005fc0654017f02bf005fc111c017f0265005fc0f1c017f0463005fc0fe4017f047f005fc126c017f02e9005fc0bcc017f0535005fc134c017f0291005fc0d7c017f004b005fc0af4017f0395005fc0cc4017f0541005fc0494017f05a7005fc0b2c017f04e3005fc1564017f012d005fc0b5c0aad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4730044c11dc011302ed0044c119c011306330044c1234011304050044c0be40113006f0044c0bbc011306770044c113c011301710044c10740113047b0044c0b440113003f0044c121c0113032d0044c1054011302f70044c11e4011304750044c11c40113046f0044c1214011303690044c120c011303df0044c16ec011301bd0044c022401730161005cc056c017300c5005cc0384017305d5005cc015401730371005cc167401730503005cc0cac0173018b005cc159c01730565005cc1884017300d501734022608d6008981de8022607a2008982348022608e60089823b8022605da00898233802260c6600898246802260cda008983348022605c6008981728022603920440803ec113c00fb006f003ec0bbc00fb0171003ec0b6400fb007d0044c0b84011300a9001a401f600de007d8177801f608d6007d8169801f60712007d8168801f6065a007d81de801f607a2007d8319801f6091a007d8202801f605f2007d820a801f605ee007d823c801f608ea007d8238801f608de007d8242801f606d2007d8241801f6089e007d820e801f6069a007d81ef801f6081a007d803e8022605620089805580226014a0089805380226037a0089816d8022605ca008981718022603a6008981fd8022603260089828a8022609ee008980da80226034203c6803ec11ac00fb02d3003ec0e2400fb034d003ec103400fb041d003ec0f7c00fb044f003ec01fc00fb03bd003ec0f4400fb0469003ec11cc00fb) (ReplayFast.packedGroup 1 0x113046b0044c0b4c011303890044c0d340113007d0044c103c011302970044c0ef4011303d10044c11a40113))))
def a8 : List (Nat × Nat) := [(12,0x2200f0077037819e08e03800c005202000e804401c008), (29,0x1fc0f006002a40e006e), (30,0x1c5c2fc0f005f827c10007f03801b80bc03e), (55,0x3c01c20cf06002b413207f03801b8052020), (58,0x34a0ef07403901c20d0067828013e09a04c823811a088), (62,0x3c019e0c0056826412007f03801b8052020), (68,0x3c019e0c005782b413207f03801b8052020), (79,0x78038419e0c0057827c0fe070014808003a011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1982ad800660b2a0019824a80066059a001980a18006601260019804a8006605f600198275800660916001981f38006604da001982f580ba2000302f50000c11ac000302d30000c0e24000302d10000c0cb4000303bd0000c0f44000306330000c1234000304050000c0be4000304150000c0bdc000304790000c11d4000304710000c11bc000304850000c11a4000304730000c11dc000302ed0000c119c0003047b0000c10740003034d0000c113c00030001000cc0da400330483000cc007c003302c7000cc00dc0033003f000cc121c00330699000cc0bac00330019001cc18bc0073063b001cc00e400df05c701774006605ea001982278006600020019800f80066058e0019823580066077a0019820e8006605a6001981c480066006e00198151800660a020019831980066091a001981e88006608d2001982398006608ee001981768006608ce0019823d8006605a20019801f80066090e0019834c8006605d6001980938006605c20019803780066069a0019820680066065a001982028006605f20019820a8006605ee0019823c8006608ea001982388006608de001982428006606d2001982418006600320079816c801e60b760079806d801e605de007980b8801e60cee00798028801e6023600798070801e600aa007982ce801e6013200798172801e603920079828b801e6044a00798235801e605a6007981a6801e6077a00798319801e6091a0079817a801e6003e0079820e801e607a200798234801e608e60079823b801e605da00798233801e608f600798168801e6006e0079801f801e6090e00798093801e605c2007981c4801e6065a00798202801e605f20079820a801e605ee0079823c801e608ea00798238801e608de00798242801e60002007981b4801e6090600798163801e60d3200798175801e6089e00798151801e60a0200798037801e600320079816c801e60b7600798206801e601b600798177801e602e20079833b801e600a20079808d801e601c20079802a801e60b3a0079804c801e605ca007980e4801e6088200798171801e60a260079828b801e6014600798179801e6063a00798157801e6023200798236801e608ca0079816d801e6004a007982b6801e605fe00798231801e60372007981a5801e6004e007981e9801e608fe0079807d801e604fa00798137801e60716007980c5801e6078a0079825b801e609c6007982e2801e6085a007981398133a00a3046b0028c0b4c00a3034d0028c0ef400a3041d0028c0b6400a305bb0028c0e2400a3040d0028c0b4400a3032d0028c0f4400a306330028c123400a304050028c0be400a304150028c0bdc00a304790028c11d400a304710028c11bc00a304850028c0da400a304830028c031400a305d50028c0dc400a305030028c062c00a302e90028c188400a3010f0028c0b9c00a300f502b34006608d600198169800660712001981a680066081a00198227800660c660019824680066080a0019817c80066077a001981e88006608d2001982398006608ee001981768006608ce0019800c8014605de005180b8801460cee00508037c11ac00df02d30037c0e2400df034d0037c103400df041d0037c0ac400df00ab0037c029400df00a70037c06f400df02db0037c0b9400df02e30037c074c00df03fb0037c064c00df05150037c13dc00df01b50037c0684078d005182278014600fe005182358014605a6005181c48014605a20051819680146077a005181e8801460c660051824680146080a0051817c80146082a0051817b8014608f20051823a8014608e20051823780146090a005182368014608ca005182348014608e60051823b8014605da0051823380146069a005180708014602360051805d80146018a0051801d8014605b6005181fd801460d5a005182eb801460ace0051808780ba2007703eb001240066089e0019803f8006608d600198169800660712001981a680066081a0019816880066065a001981de8006607a20019831980066091a001982028006605f20019820a8006605ee0019823c8006608ea001982388006608de001982428006608da001982328006608d2001982398006608ee001981768006608ce001981ff80066013e0019816d800660ce6001980558006607d6001980128006600660019800c800ee0016003b8173800ee048205dc801bc0bd4006f046b001bc18cc006f048d001bc1014006f02f9001bc1054006f02f7001bc11e4006f0475001bc0ef4006f03d1001bc11a4006f0473001bc11dc006f02ed001bc119c006f047b001bc1074006f02d3001bc0b44006f0657001bc0104006f0487001bc1a64006f0127001bc0bac006f003101704007e08d6001f81698007e0712001f81688007e065a001f81de8007e07a2001f83198007e091a001f82028007e05f2001f820a8007e05ee001f823c8007e08ea001f82388007e08de001f82428007e0002001f81b48007e0906001f82278007e05ea001f820e8007e069a001f800f800de00760037820c800de0a0200378028800de053e00378321800de0c5e0037831d800de00720037801b801be07f6006f8177801be048a006f82fa801be03b6006f80ec801be0a0a006f80bd801be06ee006f81b6801be02e6006f822c801be09da006f8278801be0a7e006f81e3801be04ca006f81cb801be06ce006f8292812d200a3046b0028c107400a303bd0028c0f4400a304690028c11cc00a304770028c0bb400a304670028c11ec00a302d30028c0b4400a3003f0028c121c00a3044f0028c0e2400a3032d0028c18cc00a3048d0028c101400a302f90028c105400a302f70028c11e400a304750028c11c400a3046f0028c121400a3046d0028c119400a3034d0028c01bc00a302ef0028c05c400a306770028c01f400a3040f0028c022400a302e10028c02a400a300790028c041c00a300e10028c021c00a30051005cc03040173015b005cc0b8c0173058d005cc19a40173043b005cc0b94017302db005cc088c017303fb005cc06ac0bc9) (ReplayFast.packedGroup 4 0x33046b000cc0ef4003302d3000cc0d3400330001000cc0fcc00330389000cc0b440033032d000cc0f4400330633000cc123400330405000cc0be400330415000cc0bdc00330479000cc11d400330471000cc11bc00330485000cc1204003303f7000cc107400330469000cc11cc00330477000cc0bb400330467000cc11ec00330657000cc010400330487000cc00dc003302dd000cc0bd400330679000cc0f6c0033046d000cc1194003306a9000cc108c00330401000cc0b6c00330113000cc054c00330019000fc19b4003f0669000fc0b8c003f02e5000fc07b4003f021b000fc08140a550019823580066077a001981e88006608d2001982398006608ee001981768006608ce0019831980066091a001982028006605f2001981698006607120019816880066065a0019820a8006605ee0019823c8006608ea001982388006608de001982428006608da001982328006609020019817a800660cf2001981a680066083a001983548006608020019816d800660226001980a980066010a00198000800660846001981f98006607ee0019823d800660cae0019802080066090e0019801b8006605ba0019821880066059e001983428006609620019810b8006604360019816a8006605ca001981718006608ba0019822f80066003a00198343800660556001980fc80066044e001981788006607de0019809c80066027600198130800660b06))
def a9 : List (Nat × Nat) := [(0,0x7f03c0180070), (12,0x3f81e00e105782600e004f01f00a0040011), (27,0xfe07801c00de028), (29,0xddc6c52aa04780bc03e010007c03a011), (40,0xb003c019e0af05682641000700308178040010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17817a8005e0cf2001781a68005e002e001981708006600ee0019831b8006600e600198038800660076001983168006605b60019815c8006601e6001980788006601da001981fa8006605de001981738006605d2001981fe8006604a2001982dc80066088e04f0800bc11ac002f0633000bc1234002f0405000bc0be4002f0415000bc0bdc002f0479000bc11d4002f0657000bc0b4c002f0389000bc0b44002f032d000bc0ef4002f03d1000bc11c4002f046f000bc1214002f0483000bc004c002f041d000bc11a4002f0473000bc11dc002f02ed000bc119c002f047b000bc0104002f0487000bc0b74002f01ad000bc00dc002f046d000bc1194002f0431000bc0bd4002f0679000bc0004002f034d000bc0014002f0423000bc1004002f02db000bc00ec002f0033000bc039c002f0017000cc0bbc003300f3000cc199c00330579000cc161c0033058b000cc05b40033028f000cc0bf4003302f1000cc118c003303e7000cc0d5c003300df000cc13cc00330641000cc09ac003300c701734005e08d6001781de8005e07a2001782348005e08e60017823b8005e05da001782338005e0c66001782468005e080a0017817c8005e05a6001781c48005e05a2001781968005e082a0017817b8005e08f20017823a8005e08e2001782378005e090a001782368005e08ca001782418005e05ea0017833c8005e069a001782008005e05b60017801d8005e02a6001780738005e083a001780008005e0846001782188005e07b6001781f98005e002e0019833e800660cd2001981718006605ca0019810d80066077e0019829480066084a045c800bc11ac002f041d000bc0004002f02d3000bc0e24002f0423000bc0bd4002f03bd000bc0f44002f0469000bc11cc002f0477000bc0bb4002f0467000bc18cc002f048d000bc1014002f02f9000bc19e4002f03db000bc0b3c002f0529000bc1364002f04b1000bc085c002f01e1000bc078c002f02d5000bc0b94002f0539000bc1174002f063f000bc0a1c002f0283000bc0bc4002f0139000bc160c002f0143000bc0514002f048b000bc1904002f047d000bc150c002f038b000bc0ad4002f047f000bc032c0b110009801b8002608d60009831980026091a000982028002605f20009820a8002605ee0009823c8002608ea0009832b8002605a6000981c48002605a20009819680026077a000981e88002608e20009823780026090a000982368002608ca0009816c8002608620009817a8002608d2000982398002608ee000981768002608ce0009833c8002609020009800c8002605de0009807980026003e000980048005e05c20017803b8005e015a001780588005e0bfa001781728005e05c60017801c8005e077e06a08004c007c001302b10004c0b64001300190004c0bbc001300f30004c11ac001302d30004c0e24001302d10004c0cb4001303bd0004c0f44001306330004c1234001304050004c0be4001304150004c0bdc001304790004c11d4001304710004c11bc001304850004c12040013034d0004c0fdc0013041d0004c11a4001304730004c11dc001302ed0004c119c0013047b0004c195c001300410004c121c001300370004c0b740013046d0004c1194001304310004c0bd4001306790004c0004001303db0004c1aa4001304230004c1004001306850004c0b6c001300af0004c02cc001302e50004c0b8c001301ed0004c06bc001303bf0004c13840013045d0004c00e4001305fd0004c005c001305790004c0a3c001300090037c0c6400df03170037c13cc00df02e70037c158c00df02c30037c09a400df02790037c04fc00df04890037c0bc400df012f02d2400e6022e00398072800e60ace003982b1800e60b0e0039807f800e6066e0039823f800e60716047c800fc0b64003f0019000fc0bbc003f00f3000fc11ac003f02d3000fc0e24003f02d1000fc0cb4003f03bd000fc0f44003f0633000fc1234003f0405000fc0be4003f0415000fc0bdc003f0479000fc11d4003f0471000fc11bc003f0485000fc1204003f041d000fc11a4003f0473000fc11dc003f02ed000fc119c003f047b000fc195c003f0041000fc121c003f0037000fc11b4003f0465000fc10c4003f001f001cc0b8400730077001cc17f400730071031b4007e08d6001f81698007e069a001f81de8007e07ee001f801b8007e05ba001f80008007e05ea001f81c48007e05a2001f81968007e07a2001f83198007e091a001f82028007e05f2001f820a8007e05ee001f823c8007e08ea001f82388007e08de001f82428007e08da001f82328007e08d2001f82398007e08ee001f81768007e08ce001f820e8007e0d52001f82118007e0802001f816d8007e0cce001f83428007e0d42001f825880b520033046b000cc0b4c0033034d000cc0ef4003303f7000cc0b7400330001000cc0f6c003302f5000cc1074003303f3000cc0064003f02b1000fc007c007302e1001cc02b4007300b1001cc0b94007302e3001cc0814007303bf001cc16c400730425022e4007e0562001f82358007e05a6001f81a68007e077a001f81fb8007e05ba001f80008007e07b6001f817a8007e083a001f81c48007e0d52001f82118007e0802001f816d8007e015e001f80598007e05ca001f81718007e040a001f80f6814aa0033046b000cc0ef4003302d3000cc0d3400330001000cc0fcc00330389000cc0b440033032d000cc0f4400330633000cc123400330405000cc0be400330415000cc0bdc00330479000cc11d400330471000cc11bc00330485000cc12040033041d000cc11a400330473000cc11dc003302ed000cc119c0033047b000cc195c00330041000cc121c00330037000cc11b400330465000cc0b6400330431000cc0bd400330679000cc0064003f02e1000fc01dc003f0625000fc18dc003f02db000fc01c4003f0155000fc0ff4003f062d000fc0ae4003f00f1000fc03b4003f0605000fc0b3c003f0425000fc19b4003f0669000fc1174003f02e3000fc0efc05c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x13823c8004e08ea0013832b8004e05a6001381c48004e05a2001381968004e077a001381e88004e08e2001382378004e090a001381b48004e090600138009801be05ba006f8000801be03ee006f801b801be08da006f8232801be0862006f817a801be08d2006f8239801be08ee006f8176801be08ce006f833c801be07b6006f820e801be069a006f8002801be0846006f8200801be05b6006f8057801be0166006f8172801be05c6006f80d7801be077e006f822e801be0032006f8177801be01e6006f8350801be003e006f82bc801be051e006f8279801be00de0079827a801e606d600798295801e60a5200798103801e604f204d08037c0b4c00df034d0037c0e2400df04010037c0ef400df02770037c0e8400df03ef0037c0f4c00df04c70037c081c00df01cf0037c09f400df038b0037c14f400df036301e24007e022e001f80728007e0ace001f82b18007e0b16001f80858007e065e001f823e8007e0716047e800cc0f6c003302d3000cc0d34003303bd000cc0fcc0033042502944005e08d6001781698005e0712001781688005e065a001781de8005e07a2001783198005e091a001782028005e05f20017820a8005e05ee0017823c8005e08ea001782388005e08de001782428005e06d2001782418005e05ba001780008005e03ee0017820e8005e08d2001782398005e08ee001781768005e08ce0017823d8005e0cae001780208005e090e0017801b8005e08da001782328005e0862) (ReplayFast.packedGroup 1 0x4e002e001381588004e08d6001383198004e091a001382028004e05f20013820a8004e05ee))))
def a10 : List (Nat × Nat) := [(4,0x7f03c0130090038013c050020), (9,0xfe07802bc13207002780a0040011), (11,0xfe07802640e004f01f00a0040011), (12,0xd283d41c80e106082f81700b0), (15,0x3771b1422208003701840bc050027808003a00e), (28,0x3771b1422208003701840bc050027808003200e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d003fc119400ff0431003fc0bd400ff0469003fc11cc00ff0477003fc0bb400ff0467003fc19e400ff03db003fc079400ff007d003fc0bbc00ff00f3003fc01fc010f02db0043c06a4010f04d50043c14ac010f02cf0043c0aac010f01fd0043c00e4010f02f10043c15e4010f01030043c158c010f011f0043c124c010f05870043c162c010f03010043c0c1c07cd007f8177801fe01e6007f8000801fe03ca007f8158801fe08d6007f8169801fe069a007f81de801fe07ee007f8106801fe0712007f8168801fe065a007f81e8801fe0c66007f8246801fe080a007f817c801fe082a007f817b801fe08f2007f823a801fe08e2007f8237801fe090a007f8240801fe08da007f8232801fe0862007f817a801fe08d2007f8239801fe08ee007f8176801fe08ce007f833c801fe07b6007f820e801fe053a007f8057801fe0166007f8172801fe05c6007f80e4801fe077e007f822e801fe0d42007f801c801fe0af2007f8149801fe0a3a007f803f8021e0a7a008781bc8021e09aa008782958021e050a008780fe8134200ff02d3003fc0e2400ff03bd003fc0eb400ff0281003fc0f4c00ff03ef003fc12cc00ff01b7003fc09d400ff01f1003fc0e2c00ff03c3003fc0f2409e9007d8235801f6077a007d820e801f605a6007d81c4801f60a02007d8000801f603ca007d8158801f6069a007d81fb801f6041a007d81ed801f605ea007d81f9801f6002e007d826a801f60a56007d816d801f6084a007d8146801f6099a007d8057801f608ba007d81df80b9200370009000dc0b640037046b000dc0b4c00370389000dc0b440037032d000dc0ef4003703d1000dc18cc0037048d000dc1014003702f9000dc1054003702f7000dc11e400370475000dc11c40037046f000dc121400370481000dc001c0037034d000dc0fdc003702f5000dc107400370469000dc11cc00370477000dc0bb400370467000dc11ec0037003f000dc121c00370699000dc11b400370465000dc10c400370679000dc006c00fb02e1003ec01ec00fb0045003ec044c00fb02db003ec01e400fb02b9003ec03c400fb00ed003ec01f400ff00f30177401f608d6007d81de801f6083a007d8169801f60712007d8151801f60a02007d8174801f6031a007d8000801f6041a007d817a801f6069a007d81f9801f607fa007d8302801f604be007d8167801f609ca007d80cd8023200f3007b003cc10c400f30577003cc01c400f300e503264011600f6004580198011600e6004582ba801160b1a004582c880116008a0079818280f9a0037046b000dc0b4c0037034d000dc0ef4003703f7000dc18cc0037048d000dc0bd40037041d000dc0f4400370469000dc11cc00370477000dc0bb400370467000dc11ec003702d1000dc00240037003f000dc121c00370699000dc0a8c003702d9000dc000400370389000dc01e4003702ef000dc03cc0037001b003ec0b6c00fb01a9003ec087c00fb0401003ec004c0d05001b816c8006e01e6001b82358006e05a6001b81c48006e05a2001b81968006e077a001b81e88006e0c66001b82468006e080a001b817c8006e082a001b817b8006e08f2001b823a8006e08e2001b82378006e090a001b82408006e000e001b820e8006e08d2001b82398006e08ee001b81768006e08ce001b823d8006e007e001b82438006e0d32001b81518006e08da001b82328006e0862001b833c8006e069a001b80898006e0cce001b80198006e01ce001b80b68006e0bbe001b82bc8006e0b0e001b82c58006e05e2001b802a8006e060e001b81598006e08c2001b81f38006e0696001b800d801f60192007d8067801f60a22007d824a801f605ce007d8244801f60576007d81338198200f3046b003cc0ef400f3041d003cc0b4c00f30389003cc140400f30001003cc079400f3034d003cc0fdc00f3020d003cc0b4400f3032d003cc0f4400f30633003cc123400f30405003cc0be400f30415003cc0bdc00f30479003cc11d400f30471003cc11bc00f30485003cc120400f302f5003cc1a6400f30469003cc11cc00f30477003cc0bb400f30467003cc19e400f303db003cc11b400f30465003cc0fcc00f30013003cc005c00f302db003cc044c00f30153003cc19b400f30669003cc0b8c00f302e5003cc0efc00f3054d003cc109408b9001781de8005e05a6001781a68005e07e6001781c48005e043e001782008005e07fa05e48009c11ac002703bd0009c1074002702d30009c0e24002705010009c0004002701e50009c0d34002703f70009c0834002702d10009c0cb4002703d10009c18cc0027048d0009c1014002702f90009c1054002702f70009c11e4002704750009c11c40027046f0009c1214002704810009c0bd4002706990009c11a4002704730009c11dc002702ed0009c119c002706790009c0f6c0027046d0009c1194002702cf0009c1354002704d90009c1534002704b10009c085c0027021f0009c1334002702e30009c0b54002702e50009c0b6c0027063f0009c117c002701130009c0bcc002701530009c05240027014b0009c160c002701370009c04d40027047f0009c19040027038b0009c11f40027002f0009c0374093d000982358002605a6000981c48002605a20009819680026077a000981e8800260c660009824680026080a0009817c80026082a0009817b8002608f20009823a8002608e20009823780026090a000982368002608ca0009816c8002608620009817a8002608d2000982398002608ee000981768002608ce0009833c8002600020009820e8002605ba0009832b80026006e000980048004e06d2001380fb8004e09060013800b8004e056200138009801e605c20079803b801e6015a00798058801e6016a00798172801e605c60079816d801e60326007981df801e600de00798177801e601e600798350801e6003e062c8037c0efc00df045d0037c0ef400df02d30037c0d3400df03f50037c0f6c00df04250037c006400df05bf0037c16c400df01bb0037c07fc0a6d) (ReplayFast.packedGroup 3 0x465000dc0b6400370431000dc19e400370001000dc0d34003703f7000dc12040037020d000dc001c0037001b003fc0ac400ff007f0044c0b840113007b0044c02b4011300b10044c02d4011302e50044c0b8c011302db0044c066c011303bf0044c06a40113045d0044c021c011302ef0044c03cc011305df0044c1a840071008781ed8021e05a6008781a68021e077a0087821c8021e084a008780ec8135200ff02b1003fc11ac00ff03bd003fc107400ff02d3003fc0e2400ff0501003fc000400ff034d003fc0fdc00ff020d003fc0b4400ff032d003fc0f4400ff0633003fc123400ff0405003fc0be400ff0415003fc0bdc00ff0479003fc11d400ff0471003fc11bc00ff0485003fc120400ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x633000dc1234003702f5000dc1074003703bd000dc0f4400370469000dc11cc00370477000dc0bb400370467000dc11ec003702d3000dc0b4400370009000dc00fc00370487000dc1a6400370389000dc0a8c00370501000dc0cb400370405000dc0be400370415000dc0bdc00370479000dc11d400370471000dc11bc00370485000dc11b40037) (ReplayFast.packedGroup 0 0xdc11ac0037))))
def a11 : List (Nat × Nat) := [(4,0x3f81e0090038013c050020), (9,0x38b83f81e00af0540280130081038013c07c020), (11,0x1a5070830415e09f), (13,0x3f81e009804801c009e020), (34,0xaa811f03700f805e029010004401c008), (55,0x6941c80e106082f81760b805b82a413e096), (60,0x3a01c5caa806e028013c07c02f0148080022008), (62,0x7f03c01c20af05402600e003f), (67,0x1a507a83901c20c105f02f016e0ad050027c134019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81820e8020608d2008182398020608ee008181768020608ce0081823d8020600820081824380206006e0081824080206069a008181fb8020600020081817a80206005a0081831b8020605b6008180388020602aa00818201802060352008181fd802060bfe008182f28020605720081810e802060996008181718020605aa0081822e80206003600818177802060cee00818350819b2003702d3000dc0d34003703bd000dc109408910009816c8002608d6000980008002607b60009817a8002605a6000981c48002605a20009819680026077a000981e8800260c660009824680026080a0009817c80026082a0009817b8002608f20009823a8002608e20009823780026090a000982368002608ca000982348002608e60009823b8002605da000982338002608f60009820e80026069a0009833c800260862000980048006e0546001b801f8006e0a02001b82438006e0d32001b800d8020606d200818241802060102009f81588027e013e00a381708028e00f600a380568028e016200a3805a8028e05ca00a381718028e05b600a380f78028e077e00a381fa8028e0cbe00a3822e8028e059e00a382128028e05de00a380798028e003e0098804fc0204013f046b004fc0b4c013f0389004fc0b44013f032d004fc0ef4013f03d1004fc18cc013f048d004fc1014013f02f9004fc1054013f02f7004fc11e4013f0475004fc11c4013f046f004fc1214013f0369004fc120c013f02f5004fc1074013f0469004fc11cc013f0477004fc0bb4013f0467004fc11ec013f003f004fc121c013f0699004fc0a8c013f0501004fc11b4013f0465004fc10c4013f0679004fc025c013f02ef004fc03cc013f0083004fc007c013f0099004fc015c013f0579004fc0ca4013f000f004fc159c013f03e7004fc047c013f03cf004fc162c013f00cf004fc0334013f0641004fc11fc013f00dd004fc0e2c08f9009982368026608ca00998307802660abe0099800180266001e03e6804bc0004012f01e5004bc0ac4012f046b004bc0f6c012f02f5004bc0b4c012f034d004bc0ef4012f03f3004bc005c012f02db004bc02bc012f00b3004bc0b94012f02e3004bc080c012f01ef02954020608d6008181698020607120081816880206065a008181de8020607a20081831980206091a008182028020605f20081820a8020605ee0081823c8020608ea008182388020608de008182428020606d2008182418020605ea0081820e8020608d2008182398020608ee008181768020608ce0081823d80206007e00818243802060d32008182368020608ca00818218802060cf2008180408025e05c20097803d8025e01120097801d8025e05b60097804a8025e0572009780788025e01da0097804b8026601e602ee804bc11ac012f041d004bc0ef4012f03d1004bc11a4012f0473004bc11dc012f02ed004bc119c012f047b004bc0b4c012f02d1004bc00fc012f0487004bc0004012f02f5004bc18cc012f048d004bc0d34012f03f3004bc0ff4012f0605004bc0b3c012f0425004bc0234012f045d004bc0efc012f065d004bc0b8c012f015503364025600f6009582188025600f200958029802560006009582c68025607ce0095803880256001e055e8044c01ec011300730044c01140113005302c64020608d60081831980206091a0081817a80206083a008181de8020607a2008182348020608e60081823b8020605da008182338020608f6008181698020605a20081801f80206090e0081834c80206071200818151802060a020081800080206065a008182028020605f20081820a8020605ee0081823c8020608ea008182388020608de008182428020608da0081823280206069a008180408022605de00898079802260106008983338022605b6008981fa80226043e0089820081a0a010700010041c07940107046b0041c0f6c010702f50041c0ef4010702cf0041c05b4010701690041c1a84010702f10041c0bcc010702d50041c07ec0107020f0041c12c409ad0081823580206077a0081820e8020605a6008181c480206054600818280802060002008180f28020605a2008181968020607a20081831980206091a008182028020605f20081820a8020605ee0081823c8020608ea008182388020608de008182428020606d2008182418020605ea008182348020608e60081823b8020605da008182338020608f60081801f80206090e0081834c8020608da008182328020608620081833c80206069a008181f980206002e0081816d8020600760081804b8020602a6008180448020609620081810b8020604360081816a8020605ca008181718020608ba0081822f8020600560081833480206084a0081804980206055e0081811380206041e008181798020607de008180a580206028e00818129802060932008182c1802060afa008180078020605920081809a802060102008380418025608c2009581f380256082e009582448025606960095800180256091e0095813380256019202e68049c00040127046b0049c0ef40127041d0049c1094012706330049c1234012702f50049c0f44012704690049c11cc012704770049c0bb4012704670049c19a4012702d30049c0d34012703f30049c0f6c012704050049c0be4012704d90049c07ec012702f10049c0fbc012701390049c160c012702cd0049c050c012701450049c122c0127047d0049c09bc0127025902754022608d6008981de8022607a2008982348022608e60089823b8022605da00898233802260c660089824680226080a0089817c8022605a6008981c48022605a20089819680226082a0089817b8022608f20089823a8022608e20089823780226090a008982368022608ca008981b48022609060089801d8022602a6008980008022607b60089817a8022600fe0089833e802260cd2008981718022605ca008980f7802260406052a803fc11ac00ff0001003fc0f6c00ff02f5003fc0b3c00ff04d5003fc14a400ff020f003fc07ec00ff02f3003fc059c05e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x11819680046077a001181e8800460c660011824680046080a0011817c80046082a0011817b8004608f20011823a8004608e20011823780046090a001182408004601020011820e800460012001181758004607be00118151800460a02001180008004603ca001181a680046081a001183518004605c6001180458004608420011816d80046003a0011816c80046000e0011824a80046057600118153800460b5a001181728004607aa0011822e800460066001182368004608ca001181f58004605ea001182348004608e60011823b8004605da00118233800460ce6001181fb8004607e6001181ff80046084a001182198004609de0011815c80046047a0011815f8004604c20011812d8004606f6001181c2800460af2001181748004605e60011823e800460022009f80a08027e005e009f82308027e093e009f80e58027e056a05488040c11ac010302d30040c0d34010303bd0040c0fdc010300090040c0bac010300010040c0bd4010303890040c00c4010302e10040c0204013f00ad004fc02c4013f00b5004fc0b94013f02e3004fc0b6c013f019b004fc100c013f01a9004fc0fec0aa50081816c8020608d60081831980206091a008182028020605f20081820a8020605ee0081823c8020608ea0081832b80206001200818175802060062008181708020600ee008181698020607120081816880206065a008181de8020607a2008182388020608de008182428020608da008182328020607da) (ReplayFast.packedGroup 0 0x1182358004605a6001181c48004605a2))))
def a12 : List (Nat × Nat) := [(4,0x1fc0f004801c009e020), (8,0x11f07f03c01c20af04c02400e0020), (13,0xd283d41c80e106f03401820a0), (63,0xfe07802f81600ad0500264102070), (64,0x3f81e009804801c0050020), (65,0x7f03c015e0ad04c82040e0061), (68,0xaa811f03700f805e029012808002200e), (73,0x1c5c2fc0fe07a83c01c20bc05802b4132070037017807c03b), (74,0x74038b95500dc05002780f805e029012808003a011), (75,0x7f03c01c20af05682640e003f), (76,0x5a60880140060029010007402200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45d0005c002c001f02ef0007c19dc001f06a1001e4000e08d60003820e8000e077a000381e88000e08d2000382398000e08ee000381768000e08ce0003823d8000e05a6000381688000e00620003801f8000e090e000381c48000e065a000383198000e091a000382028000e05f20003820a8000e05ee0003823c8000e08ea000382388000e08de000382428000e000e000381b48000e09060003816c8000e05ea000382368000e08ca000381f58000e0022000380018003e05c2000f8093802220007046b0001c0ef4000703d10001c11a4000704730001c11dc000702ed0001c119c000706330001c1234000704050001c0be4000702d30001c0e24000702d10001c0cb4000704150001c0bdc000704790001c11d4000704710001c11bc000704850001c11b4000704650001c0bd4000700070001c0da4000704830001c0b64000703eb0001c0044000700850001c00cc000701190001c04f4000706730001c1074000700310001c0a8c000705010001c0024000702eb0001c00040007034d0001c0a9c000701e50001c0f7c0007040d0001c1a8c000705ad0001c0b8c000702e50001c0f540007045d0001c002c000702ef0001c020c000700c50001c1854000700490001c03e4000702e70001c003c0007028f0001c014c0007005b0001c0174000700770001c02040005000f82358003e05a2000f81698003e0712000f81968003e077a000f81e88003e0c66000f82468003e080a000f817c8003e082a000f817b8003e08f2000f823a8003e08e2000f82378003e090a000f81b48003e0906000f82348003e08e6000f823b8003e05da000f82338003e0ce6000f82368003e08ca000f81f58003e0022000f808c8003e0066000f80248003e01ee000f81748003e01f2000f81738003e018a000f80428003e027a000f81a68003e001e0023802c8008e00aa002380278008e00ee002380408008e0006002380bb8008e078e002382318008e046a002380118027e091e009f815980f82010302bb0040c0954010302f10040c04c40b490077814c801de071e007782ad801de026e047e8024c0264009305670024c015c0093032902bc4000e08d6000381698000e0712000381688000e065a000381de8000e07a2000383198000e091a000382028000e05f20003820a8000e05ee0003823c8000e08ea000382388000e08de000382428000e08da000382328000e07d60003820e8000e069a0003807c8000e01ee000381738000e05d2000380228000e078e000382318000e046a0003800180126009200778011801de07c2007781598123a008b022b0022c0f84008b05450022c1464008b02330022c0e8c07a5000f80198003e07d6000f82ba8003e001e004582308011607ce004581a580116046a00458024801160046004581f0801160566048e800ac0e24002b034d000ac13e4002b0517000ac0734002b01cb000ac0f4c002b01b901e34002e08d6000b820e8002e05a6000b81a68002e077a000b81608002e07e6000b81ff8002e084a000b800d8002e0bce000b815c8002e047a000b81738002e05d2000b800580056002a05788018c11ac006302d30018c0e24006302d10018c0cb4006303bd0018c0f44006306330018c1234006304050018c0be4006304150018c0bdc006304790018c11d4006304710018c11bc006304850018c001c006303690018c120c006300090018c0bac006302d90018c0004006302f50018c11b4006304650018c11a4006304730018c11dc006302ed0018c119c0063047b0018c10740063034d0018c195c006300370018c00c4008b00410022c0b84008b04870022c0fb4008b00770022c18dc008b00730022c01c4008b01550022c18b4008b02b90022c0044008b02db0022c100c008b03f50022c0fec008b05e50022c132c008b02d50022c1174008b001b0022c0bbc008b06770022c1a8400790011833980092000f00090003c0bac000f00010003c0bd4000f046b0003c1074000f02d30003c0e24000f034d0003c0ef4000f03f70003c0204000f02a30003c1404000f00070008c0ac4002300110022c0b84008b00b50022c0b6c008b04030022c06a4008b03fb02f24004600020011817a8004608d60011820e8004605a6001181c480046069a001181538004607be00118206800460842001182d68004605b60011805780b92000f046b0003c1074000f03bd0003c0f44000f04690003c11cc000f04770003c0bb4000f04670003c11ec000f02d30003c0b44000f00810003c00fc000f04870003c0e24000f032d0003c18cc000f048d0003c1014000f02f90003c1054000f02f70003c11e4000f04750003c11c4000f046f0003c1214000f04810003c0b64000f00070008c0d34002303f70008c0024002302eb0008c0004002302f50008c11b4002304650008c0044008b02e10022c049c008b007b0022c0fb4008b0045004fc00bc013f02db004fc100c013f01a9004fc0fec013f05e5004fc0864013f04cb004fc196c013f02d5004fc01c4013f0155004fc1174013f0577004fc0ae4013f001b004fc0bbc013f0677004fc1a840079002f8339819c20023046b0008c0ef40023041d0008c0b4c002303890008c0204002302a30008c1404002302d10008c0cb4002303d10008c18cc0023048d0008c1014002302f90008c1054002302f70008c11e4002304750008c11c40023046f0008c1214002304810008c0b64002300070008c0024002302eb0008c0004002302f50008c11b4002304650008c11a4002304730008c11dc002302ed0008c119c0023034d0008c0a9c002301e50008c0f7c0023040d0008c1084002305ad0008c1a8c002302db0008c0b94002302e30008c19cc002303eb0008c19c4002303d50008c00740023008b0008c0464002304950008c0044005f02ef0017c1a84005f01030017c03fc005f01010017c0bc4005f047f0017c0b9c005f063f0017c0e2c005f02290017c0bcc005f047d0017c0504005f06510017c00bc013f0109004fc127c013f02b9004fc0ad407c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9831980026091a0009817a80026083a000981de8002607a2000982348002608e60009823b8002605da000982338002608f6000981698002605a2000980018002600420009801f80026090e0009834c80026071200098151800260a02000981a6800260002000981f880026077200098211800260bee000982028002605f20009833980026065a0009820a8002605ee0009823c8002608ea000982388002608de000982428002607ee000982408002600260009834080412000700010001c0bd40007046b0001c1074000702d30001c0e240007034d0001c0024000702eb0001c000c001702b10005c001c001702db0005c02d4001700b30005c0b84001702e30005c0f7c0017040d0005c108c0d45000781698001e0712000781a68001e077a000782018001e07ea000781fd817920007046b0001c0b4c000703890001c0b440007032d0001c0ef4000703d10001c18cc0007048d0001c1014000702f90001c1054000702f70001c11e4000704750001c11c40007046f0001c1214000700070001c0da4000704830001c0024000702eb0001c0b64000700010001c0bd40007046d0001c1194000704690001c11cc000704770001c0bb4000704670001c11ec0007041d0001c0d34000700310001c00fc000704870001c000c001702db0005c100c001704210005c0fd4001703fb0005c0b84001705e50005c049c0017007b0005c0fb4001702190005c132c0017065b0005c0b54001700710005c05540017) (ReplayFast.packedGroup 0 0x2608d6))))
def a13 : List (Nat × Nat) := [(1,0xfe07802400e0020), (3,0x1a5067830417c09f), (4,0xfe07802bc13007002780f804001f), (8,0xddc6c52aa04780fe03e010007c03a00e), (10,0x77039017c0b005782b414a08e), (23,0xddc6c52aa04780fe03e010007c03200e), (34,0x7703901b00d006783341920a204b0238110087), (36,0x5a60b0044010006102f0140052025010007402200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d0011c0cfc004702e30011c15ac004705830011c0b3c004701150011c0b34004701470011c1534004705290011c0bbc004702f30011c0804004704270011c09b40c55001d80048007605c2001d817a8007605d6001d80958007608d6001d8169800760712001d816880076065a001d81de8007607a2001d831980076091a001d82028007605f2001d820a8007605ee001d823c8007608ea001d82388007608de001d82428007608da001d8232800760876001d82348007608e6001d823b8007605da001d8233800760ce6001d81a6800760002001d80018007607e2001d81ed8007608f6001d820e8007607ee001d8240800760226001d80398007602a6001d8011800760546001d801f800760a02001d82438007603ce001d80c380076041a001d800e8009e059e002783348009e0cda002782b48009e05ca002781718009e008e0027810a8009e077e002780278009e0a560027822e8009e0b02002780fe8009e07de002781528009e050a051c800ec11ac003b02d3000ec0d34003b03bd000ec0fdc003b0001000ec1074003b0389000ec008c003b02a3000ec1404003b020d000ec000c003b01e7000ec0f44003b0469000ec11cc003b0477000ec0bb4003b0467000ec11ec003b02d1000ec00fc003b0487000ec18cc003b048d000ec1014003b02f9000ec0cb4003b0415000ec0bdc003b0479000ec11d4003b0471000ec11bc003b0485000ec11b4003b0465000ec0bac003b02f5000ec19cc003b0481000ec044c003b00e7000ec0214003b0073000ec0024003b02e1000ec04ac003b04b9000ec10ec003b03f1000ec0f6c003b054d000ec1364003b02e3000ec0aac003b04cd000ec010c003b001d0013c156c004f058d0013c1604004f02c90013c04d4004f00570013c1224004f06410013c1254004f00650013c0d24004f04610013c161c004f05890013c0d2c004f00d10013c0acc004f04dd0013c0b9c004f0267027d4008e08d6002381de8008e07a2002382348008e08e60023823b8008e05da002382338008e0c66002382468008e080a0023817c8008e05a6002381c48008e05a2002381968008e082a0023817b8008e08f20023823a8008e08e2002382378008e090a002382368008e08ca002381758008e05ea002383398008e0902002380898008e02a6002380738008e00e6002381a68008e07ee002380048008e05c2002380958008e08760023814e8008e0002002380018008e07e2002381ed8008e08f60023820e8008e05ba0023832b8008e03d2002380208008e090e002380168008e00ce002382c08008e001a002380118009e0cd2002783368009e05ca002781718009e040a0027810a8009e03da052a8011c0ae40047046b0011c1074004703bd0011c0f44004704690011c11cc004704770011c0bb4004704670011c11ec004702d30011c0b44004706330011c1234004704050011c0be4004704150011c0bdc004704790011c11d4004706570011c0104004704870011c0b74004702eb0011c0004004702f50011c008c004f02ef0013c03bc004f00eb0013c05b4004f02e70013c1954004f026b01784008e05ea002380008008e03d2002383428008e059e002382358008e05a60023820e8008e069a002381de8008e07e2002382fb8008e0542002381708008e05d6002380958008e0972002381ed8008e0712002381688008e065a002381e88008e0c66002382468008e080a0023817c8008e082a0023817b8008e08f20023823a8008e08e2002382378008e090a002382368008e08ca002380078008e05c60023826d8008e009a002380258008e040a002382448008e08c60023826c8008e06b2002380e28008e03f20023827d8008e07ae04c88007c0bd4001f00010007c07a4001f06850007c0b3c001f046b0007c0b4c001f034d0007c0ef4001f03f10007c0f6c001f06330007c1234001f04050007c0be4001f03d10007c11a4001f04730007c11dc001f02ed0007c119c001f02150007c1534001f02e50007c0844001f03870007c0e0c001f02f30007c0f64001f05330007c153c001f01410007c11fc001f01c70007c05f4001f04bd0007c160c001f01330007c0b24001f04fb0244400360b0e000d82c5800360bd2000d81a08003607ce000d806f81902001302f50004c11ac001303bd0004c0f44001304690004c11cc001304770004c0bb4001304670004c18cc0013048d0004c1014001302f90004c19cc001302d30004c0d34001300010004c000c001303f10004c0a5c001303890004c0b440013032d0004c1054001302f70004c11e4001304750004c11c40013046f0004c12140013046d0004c11940013041d0004c0a9c001300210004c108c001303b90004c0a8c001305f70004c1404001300090006c0bac001b03df0006c0914001b023f0006c16b4001b06a30006c0bbc001b02e90006c0b94001b02e30006c0f54001b06a10006c002c001b03690006c0144001b04830006c0464001b010f0006c00ac001b00110006c15b4001b02ff0006c009c001b03e70006c11fc001b030d0006c0e2c001b047d0006c05140939000b81218002e05ce000b81228002e05de000b82358002e05a6000b81c48002e05a2000b81968002e077a000b81e88002e0c66000b82468002e080a000b817c8002e082a000b817b8002e08f2000b823a8002e08e2000b82378002e090a000b82408002e0d3a000b80068002e0202000b800e8002e011604928004c11ac001302d30004c1074001300030004c0d34001303bd0004c0004001303f10004c0e24001303b90004c108c001305f70004c0ae4001303d10004c11a4001304730004c11dc001302ed0004c119c0013047b0004c0b44001300210004c00fc001304870004c0a8c001305010004c0bd4001306330004c1234001304050004c0be4001306730004c0cb4001304150004c0bdc001304790004c11d4001304710004c11bc001304850004c11b4001304650004c1a64001300090005c0da4001704830005c026c001702ef0005c020c0ccd) (ReplayFast.packedGroup 3 0x2d30011c0e24004702d10011c0cb4004704150011c0bdc004704790011c11d4004704710011c11bc004704850011c11b4004704650011c0bd4004700090011c0b840047043b0011c0074004703690011c120c004700110011c054c004700e70011c01cc004702eb0011c04ac004706730011c0d34004700010011c000c004703f10011c0f6c0047047b0011c1074004702dd0011c195c004701ad0011c07dc004701e90011c05e4004700410011c121c004706370011c01ac004700690011c019c004705810011c0a840047000d0011c0ae4004705f70011c15440047041b0011c0f1c004704610011c0d54004700290011c1244004704990011c037c004702bf0011c122c004706410011c0e7c0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2782fb8009e059e002781b48009e05ea002781c48009e03ba002780ef8009e041e002782998009e0a9e002781798009e02f6002781bb8009e078e002780b48009e08b2002781b28009e05de00278292817820047046b0011c0ef4004703d10011c11a4004704730011c11dc004702ed0011c119c004706330011c1234004704050011c0be40047) (ReplayFast.packedGroup 0 0x2782358009e05a60027820e8009e069a002781de8009e0002002781f88009e03ce))))
def a14 : List (Nat × Nat) := [(4,0x3f81e00af03800f804001f), (5,0x78034419e09804882000e005e01b80a404001f), (6,0x74038b955029c06e02f014009e03e013808003e00e), (7,0xe2e17e07f03c01dc0e1068033816e0a9053027412208103801b80bc03e), (14,0x7f03c019c09803800f804001f), (17,0x7f03c019c07001f00a004001f), (19,0xfe078034017a0ad04c8244102070)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2190011c132c004704110011c010c004702e50011c0b54004700610011c1a84004705810011c0bbc004700e90011c09240047061901744004608d60011816980046069a001181de8004607ee00118175800460712001180018004600120011816d800460816001180008004607e20011817a8004605a2001181968004607a20011831980046091a001182028004605f20011820a8004605ee0011823c8004608ea001182388004608de001182428004608da001182328004608d2001182398004608ee001181768004608ce0011823d80046083a0011816e800460cae0011801b800460d52001180f4800460be2001180208004605c20011815c80046090e001182088004600220023800e8008e05de002383058008e0c120023823e8008e0716047e800ec11ac003b03bd000ec0f44003b0469000ec11cc003b0477000ec0bb4003b0467000ec18cc003b048d000ec1014003b02f9000ec0bac003b0679000ec0b4c003b0389000ec0d34003b02d1000ec0cb4003b0249000ec092c003b05c9000ec0ba4003b02e7000ec00f4003b015f030c4004608d6001181698004607120011816880046065a001181de8004607a20011831980046091a001182028004605f20011820a8004605ee0011823c8004608ea001182388004608de001182428004608da001182328004605d60011820880046083a001182348004608e60011823b8004605da001182338004608f60011802080046090e001181a6800460002001181f8800460816001180f4800460be20011817a800460cf2001183428004604320011810e800460996001181728004605c60011816a8004600be001183508004605de00118124800460496001181748004605ce0011830c8004601d20011831b800460b020011803680046009a00118244800460c82001181cf8004602860011806b812a20013046b0004c0b4c0013034d0004c0ef4001300010004c000c001303f10004c0a5c001303db0004c0bd4001303890004c0b440013032d0004c0f44001306330004c1234001304050004c0be4001304150004c0bdc001304790004c11d4001304710004c11bc001304850004c11b4001304650004c11a4001304730004c11dc001302ed0004c119c0013047b0004c1074001306730004c0024002302e10008c10ec0023001d0008c103c002300230008c0da4002304830008c0044005301190014c039c005300290015c0a8c0057003f0015c1404005704870015c079c005701270015c17d40057067f0015c0bbc005700c50015c0b3c0057016d0015c05a4005702f10015c0bcc005701fb0015c083c09b100298235800a605a6002981c4800a605a200298196800a6077a002981e8800a60c6600298246800a6080a0029817c800a6082a0029817b800a608f20029823a800a608e200298237800a6090a002981b4800a6090600298001800a6069a00298207800a605ea00298234800a608e60029823b800a605da00298233800a60ce600298000800a607e2002981ed800a6083a0029816e800a6006e002980d6800a603ee002980f4800a60bee0029815c800a60cfe0029811f800a605de00298174800a6018a00298087800a6059e002980b6800a602d2002982b0800a609b200298178800a605e60029815d8188a004700030011c11ac004702d30011c0e240047034d0011c00740047040f0011c0b440047032d0011c0ef4004703d10011c18cc0047048d0011c1014004702f90011c1054004702f70011c11e4004704750011c11c40047046f0011c12140047046d0011c1194004700090011c0b840047043b0011c0bd4004704690011c11cc004704770011c0bb4004704670011c19cc004700010011c0fc4004702970011c0f6c0047047b0011c1074004703f70011c12040047002f0011c0464004700e70011c008c005302a30014c00fc005305010014c121c005301e70014c0834005301270014c17d4005302b90014c19fc005302430014c0bbc005302e70014c1a740053016d0014c05a4005301010014c0b3c005302f10014c0bcc005305610014c0afc0c4d002382358008e077a002381e88008e08d2002382398008e08ee002381768008e08ce002383198008e091a002382028008e05f2002381698008e0712002381688008e065a0023820a8008e05ee0023823c8008e08ea002382388008e08de002382428008e08da002382328008e05ea002380048008e05c20023821d8008e0902002380178008e0232002381a68008e07ee002380018008e003a002382078008e0ce6002380008008e07e2002381ed8008e083a0023816e8008e006e002380f48008e0be2002383458008e0572002381218008e05de002381738008e0d3a002380b68008e02d2002380808008e059e002381788008e05e6002382b08008e04220023815f8189a003b046b000ec0b4c003b0389000ec0b44003b032d000ec0ef4003b03d1000ec18cc003b048d000ec1014003b02f9000ec1054003b02f7000ec11e4003b0475000ec11c4003b046f000ec1214003b046d000ec1194003b0009000ec0b84003b043b000ec0bd4003b0469000ec11cc003b0477000ec0bb4003b0467000ec19cc003b034d000ec0004003b0003000ec0fc4003b03db000ec11ec003b041d000ec0bac003b012b000ec0074004703690011c120c004700110011c01cc004700e70011c054c004700230014c0a8c0053003f0014c1404005304870014c079c0053000d0014c0ae4005300270014c19a40053066d0014c0b94005302e30014c080c005301ef0014c08540a55000d821d800360b0e000d82c580036001a002982c0800a6061e002981a4800a607ce0029806781902004f02cf0013c0004004f01e70013c0bac004f046b0013c0b4c004f034d0013c0ef4004f03f10013c0f6c004f02f50013c0bb4004f041d0013c0e24004f02d10013c0cb4004f06330013c17dc004f00270014c1364005301fb0014c0dd4005302f10014c14cc0053016d0014c062c005302ef0014c0ba4005306110014c186405cd) (ReplayFast.packedGroup 4 0x30008c0024002302db0008c102c002300010008c0fc4002302970008c0b440023032d0008c1054002302f70008c11e4002304750008c11c40023046f0008c12140023046d0008c11940023047b0008c1074002303f70008c1204002300110009c0a8c0027003f0009c1404002704870009c079c002701870009c1a64002705f50009c146c002702b90009c05fc002702e70009c004c0047001d0011c1044004702e10011c005c004701050011c0bbc004701610011c04040ac5001d815c8007608d6001d831980076091a001d8175800760d32001d82028007605f2001d81de8007607a2001d82348007608e6001d823b8007605da001d823380076003a002381778008e0c16002383048008e08fa002381c5811fa0027046b0009c0b4c0027034d0009c0e24002702d10009c0cb4002703bd0009c0f44002706330009c1234002704050009c0be4002704150009c0bdc002704790009c11d4002704710009c11bc002704850009c11b4002704650009c000c0027041d0009c0044002702a30009c1404002700090009c0b6c0027040b0009c0004002703f10009c0a5c002701e70009c17d4002703f70009c061c0027051b0009c05fc002704bf0009c0d2c002704610009c0b9c002702f50009c0bac002704690009c11cc002704770009c0bb4002704670009c11ec0027003f0009c121c002706990009c0834002706790009c0f6c002702cf0009c004c0047054d0011c1354004702e10011c0b8c0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3bd0008c0f44002304690008c11cc002304770008c0bb4002304670008c18cc0023048d0008c1014002302f90008c0bac002306790008c0b4c0023034d0008c0e240023) (ReplayFast.packedGroup 0 0x2302f50008c11ac0023))))
def a15 : List (Nat × Nat) := [(4,0x1fc0f003800f804001f), (6,0x74038b955029c12e03701780a004f01f00bc04001f), (8,0x3f81e00ce04c01c007c020), (14,0x38b83c01a20ce04f824410007f03800f804000e), (19,0x14e07f03c01a00ce056826412208103801b80bc00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d81ed800760546001d83548007605c2001d8056800760162001d81728007605c6001d81028007603da052a8009c0024002702b10009c000c002702f50009c11ac002702d30009c0e240027034d0009c1724002702db0009c02d4002702e10009c0084002702a3003e4004608d600118169800460712001181a6800460772001182058004605c20011805a80b6a0013046b0004c1074001300010004c000c001300230004c0b4c0013034d0004c0ef4001303f10004c0bd4001303890004c0b440013032d0004c0f44001306330004c1234001304050004c0be4001304150004c0bdc001304790004c11d4001304710004c11bc001304850004c11a4001304730004c11dc001302ed0004c119c0013047b0004c0024002302db0008c102c002300110009c1084002703fb0009c001c002702e10009c132c002702d50009c117c002703390009c121c002701270009c004c003b001d0014c0da4005304830014c17dc005302450014c0bbc005306770014c031400530161001e4008e05a6002381c48008e077a002380f38008e03d20500800ec0bd4003b0003000ec11ac003b02d3000ec0d34003b03bd000ec0004003b03f1000ec0044003b0009000ec0b6c003b03fb000ec001c003b04cb000ec0b54003b0013000ec18cc003b048d000ec0e24003b0421000ec0b84003b041d000ec0f44003b0469000ec11cc003b0477000ec0bb4003b0467000ec11ec003b02d1000ec117c003b0339000ec121c003b0127000ec0864003b02e5000ec102c003b0297000ec1014003b02f9000ec0fdc003b001d0011c1404004701e70011c061c004705f50011c146c004702b90011c09140047023f0011c090c004704bf0011c0bbc004702e90011c0d44004706770011c185c0047053f0011c067408f9001d82358007605a6001d81c48007605a2001d819680076077a001d81e8800760c66001d824680076080a001d817c80076082a001d817b8007608f2001d823a8007608e2001d823780076090a001d824080076069a001d81fb8007605ea001d8001800760002001d81f8800760022001d80048007605b6001d81fd80076000e001d82658007605aa001d8009800760842001d817080076083a001d82348007608e6001d823b8007605da001d82338007608f6001d822f800760672001d824380076024e001d82058007603d2001d82f8800760bda001d8177800760cee001d834e8007602c2003c8009c11ac0027045d0009c1074002702d30009c0d34002703bd0009c0b3c002706a10009c0bbc0027024502244004608d60011816980046069a001181c4800460006001180048004605b60011820580046077a001180008004607e20011814b8004605ea0011816880046065a001181e8800460c660011824680046080a0011817c80046082a0011817b8004608f20011823a8004608e20011823780046090a001182368004608ca001182348004608e60011823b8004605da001182338004608f60011820e8004605d60011833c800460022001381b48004e090600138009800760546001d801f800760a02001d82438007603ce001d834c800760bea001d815c800760046001d800e800a6082200298170800a6043e0029800b800a60bca00298177800a60052002b8171800ae0cda002b80b0800ae0ace002b815f800ae0216002b8087800ae0222002b823e800ae05d2002b8179800ae0732002b80c5800ae048e002b8138800ae08b2043c8014c11ac005300010014c0024005302db0014c0b4c005303890014c0b440053032d0014c0ef4005303d10014c18cc0053048d0014c1014005302f90014c1054005302f70014c11e4005304750014c11c40053046f0014c12140053046d0014c1194005302eb0014c0bd4005300030014c1074005304690014c11cc005304770014c0bb4005304670014c11ec005300130014c00fc005304870014c0a8c005305010014c0d340053040b0014c0fc4005302970014c079c005305f50014c0044005300230014c0074005304110014c0b84005300170014c0bbc0053021f0014c1794005302b90014c1a64005303690014c120c005306790014c0f6c005301ef0014c064c0053052b0014c0f2c005302030014c083c0053029b0014c0e6c005302e50014c0bcc0053047d0014c19a4005301110014c0504005305f902504008e08d6002381de8008e083a002381698008e0712002381518008e0a02002381a68008e0816002380008008e07e20023814b8008e03ce002382fa8008e0c66002382468008e05ea002381758008e07a2002382348008e08e60023823b8008e05da002382338008e08f6002381688008e007e002382438008e0d32002382028008e05f20023833c8008e065a0023820a8008e05ee0023823c8008e08ea002382388008e08de002382428008e08da002382328008e00fe0023810c8008e043e0023810e8008e0996002381728008e05c2002381718008e05aa002382088008e0086002383508008e05de002381248008e0496002381748008e05ce0023830c8008e01d20023832d8008e0b020023802c8008e00c2002380318008e07ce002382458008e0c82002380648008e073e0023809a81292002700110009c0da4002702eb0009c11ac002702d30009c0d34002703890009c000c002700090009c0b6c0027040b0009c0ef4002700010009c0fc4002703db0009c0bd4002702d10009c0cb4002703d10009c18cc0027048d0009c1014002702f90009c1054002702f70009c11e4002704750009c11c40027046f0009c12140027046d0009c1194002704690009c11cc002704770009c0bb4002704670009c11ec0027041d0009c0b74002706570009c0014002701ad0009c07dc002701e90009c05e4002700410009c0b840027044d0009c146c002704870009c1044002702930009c063c0027001d0009c13f4002702cf0009c0d74002704d90009c14a4002702010009c14e4002704cb0009c0b540027045d0009c1a84002702890009c0bbc002703fd0009c155409dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x581588001608d60005820e800160546000580028007605c2001d805880076016a001d8171800760cf602da8009c11ac002702d30009c1074002700030009c0d34002703bd0009c0004002703f10009c008c002702f50009c0024002700110009c17dc002702b10009c0f6c002703890009c0fdc00270013000ec0074005305010014c061c0053020d0014c146c0053052b0014c13540053017f0014c12fc005301fd0014c11640053050f0014c0d2c005304d10014c16d4005302710014c098c0053051d0014c10f4005303b70014c0e740985001d82358007605a6001d81a680076077a001d81fb8007605ea001d8001800760012001d8008800760562001d820e800760002001d80118007607e2) (ReplayFast.packedGroup 2 0x3b046b000ec0ef4003b041d000ec0b4c003b0389000ec0014003b0501000ec0024003b02b1000ec0004003b0003000ec008c003b034d000ec0fc4003b03db000ec0bd4003b00af000ec02cc003b02e5000ec0b8c003b0203000ec07bc0a550005817a80016000600058004800160022))))
def a16 : List (Nat × Nat) := [(2,0x1fc0f005482640e0020), (4,0xfe07801c007c020), (8,0x1e009104781fc0e003f), (9,0x1fc0f006702600e0020), (14,0x1fc0f004c81c004001f), (17,0x1a50720304162091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4870014c1a64005305010014c0cb4005304710014c11bc005304850014c0da4005304830014c19e4005300230014c17dc005302b90014c11b4005304650014c0dbc005301ef0014c0dd4005303cb0014c146c0053029b0014c0d740053039b0014c062c005304610014c11f4005303c10014c0ba4005300d90014c042c005304370014c128c0b0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4690014c11cc005304770014c0bb4005304670014c11ec005302d10014c1014005302f90014c1054005302f70014c11e4005304750014c0014005304190014c00fc0053) (ReplayFast.packedGroup 0 0x53))))
def a17 : List (Nat × Nat) := [(20,0xe801a507f03c01c80df06082f81720b4052828814009f04c824411c08403f81c00c204f01f80d004000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<859 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<859 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<859 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<859 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<859 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<859 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<859 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<859 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<859 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<859 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<859 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<859 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<859 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<859 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<859 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<859 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<859 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<859 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<859 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<859 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<859 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<859 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<859 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<859 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<859 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<859 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<859 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<859 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<859 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<859 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<859 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<859 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<859 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<859 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<859 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<859 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<859 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<859 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<859 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<859 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<859 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<859 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<859 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<859 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<859 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<859 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<859 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<859 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<859 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<859 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<859 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<859 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<859 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<859 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<859 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<859 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<859 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 32, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<859 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3680) : outRef i%2≠0 → outRef i/2<859 ∧ newAt (outRef i/2)=i := by
  by_cases he0_29 : i<1856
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
      · by_cases he21_25 : i<1600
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
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
        · by_cases he25_27 : i<1728
          · by_cases he25_26 : i<1664
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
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
  · by_cases he29_43 : i<2752
    · by_cases he29_36 : i<2304
      · by_cases he29_32 : i<2048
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
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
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
    · by_cases he43_50 : i<3200
      · by_cases he43_46 : i<2944
        · by_cases he43_44 : i<2816
          · have h := routePg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3680 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3680 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3680 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3680 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3680 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3680 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3680 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3680 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3680 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3680 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3680 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3680 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3680 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 27, newAt (832+i.val)<3680 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<859) : newAt i<3680 → wantedMask (newAt i)=get4 s18 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
