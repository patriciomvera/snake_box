import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa0cb580a1829a0a343040c2c3032e18c68314c153071cc6231841c4070c1c23130c4a0704c4531101c0310c09802640fc03ec0f92ec40f803d8b972e580f52e44b8f03d0b8e087c221158c23e08ac5d90bdc6b005286ee1af06b606bc1ae1ab86ad17985e0177c0e103800df175c5d6 else 0x404100f27c102240348ee37d882a4e4c8a336e082352688c23750827226e6aa1a0067131d46d01b34c6a9aa458d16945911674623186053314d92ad9b1e6a8301c49b13084a81410eed140cc559a9c3d80f643dc10243f01168bb31148ee02e984512e8c37d0dfceeb3b6ceda3b66676) else (if page < 3 then 0x61b04d513d04e51481a0b62745149ab4416604441710604351085a02680046967fd83d60f273768383840e1da1a6831a0868059fd67ed9fa67e26bb628c15f05801d8075c1d607558a4610410f043810d043010b610c10a6108a18465ca3452a8a3645b518652709d740b89f24e8c9f5 else 0x7480a436dd5b7e744e73a9c526be2770a0d6b14a047214a076ad8a026ad5abd71f18df1da499525c1d11260096d719a6b074798791a2c69a1a3069162e07001c446ff1c298b49abdc8371d85ba16bc6496150633191d85018c584f71cdc72190584c6fdc53d6fd9bef6fba7019ab84d3)) else (if page < 6 then (if page < 5 then 0x4f6540672813de724540372793dd4fc9c905009c9b7b613dc4ff9c974ff5c9680ea7729db675f9d627059bea6de9b466b29a09bbf49252574941fa84825b9f47691fc48191d97ec52016e691f87ba91fb7d050986b8d06e425dadd41b5f724251ad94239ad142490917cf4a1e6e24a40 else 0x9ad1daf57d15f057b15ea58d962477660629da55a65715dab5701da6810d5c276a2104570dda97d1a0419e4a7739dba7609d667069bee6df9ace68354f9d5755655405541549563605956260589d0208982054305429d3853a54fa74a950374c54e874a60845419d337bb9d3080f53df) else (if page < 7 then 0x1e8c7bb1ec09c627063091a7869f1a8c7241c7a2161c8a34288522131c8633e884a2118ce62108c405be16fc5c5170065c195a1e5196a317878e1e21966311194e1e1878230d8c321df13e043d05980a2807a019806e01f837e79a9e51dee59cd66d59b16635a81e155aca08a9e66793 else 0x91562ea8b9e41c3ed8fdd3edcfcd3f0d0a8429d0a68b422cd3b3ced29150f5b3d6644f913a2453438d103480d163ae0eb790ca3ff8ff0eb5906a4179060c3730ccc9d887cc9c328a21d326cca0886cc9f886a4142df4b7b2fe8bf987b61ec2fe0bfe8ffa1ea87a63f928989de88f47a2))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x91a64b89375560557d55e55755a18dbe43a565236692da36b5656367932636d8daa43592c948151bd46151994638d3a4268d1634a90964c88d3234992ed3444d953544d193484d2e31e9292408927a2f64bf92fd4bea4a0927d11d44f911e44c112848662ec485d21d908e2e8488121f else 0x6336224951d8cc888e5426071819618986087cd86587ca52f61921f194ae52a5ca57465ce57365cc172c92423d2924a3d3924e4f792464da59fd67e59f16bb5af247b5af63a85b023aa91f247e932d5fb8e356468e3e468592563e8e4564291ae38c59164ba8e3a46791aa4b9919a4eb) else (if page < 11 then 0x95563067161c48710632b729e32a94f5ca98ca253a8cb65b794e5be896e65b396ca2df6cf1b3e6d39b476ed5bae8bc2579952a2c469c9a746a15a808b5e2d66be62d98b5653394c99ef68cda3268c5a3095ca571649592664b192994c2548951652994a252763298d188a22266322225 else 0x7a11e8079fe5e18f665e29781df977dde208ebe59678963b08eca59796665d697d9db4777a3958e5dde077b23997796394962dde88e5a5ca961dde4962a58677aa5eb9721d91761e377959637a95865648df25d4958e5c29749d007379ce5737dce3750dd4f8d69d488d4e5568d46552)) else (if page < 14 then (if page < 13 then 0x83560d483a20f283c24e2988e0f1938e624988a07a81e24d0824e09793465da9772054813a04f81a206c92fe06792fa07193125d098524c3973e4c298f20357e75f9b920a4837d6df567d51f8591c246d91ca58e91ba4749641f397c11eff910e4409116568910644795a9ee179f1e88 else 0x96c25929606570654188694998225d2d68693d956693164b192752aa453cfee9134ed790be4118fd0b838d723348c1c5cb9e7e7a29eea1a686ae1ad944e5149466155854214e853614b85324f993ea5f785a24ff85aa50198c24fb97ea0fb83e610c842610f93c211193ca0dc835a0d2) else (if page < 15 then 0x828c3a37f783a279143a1734839f0e79b2c0e75a6664cc39a602d7010e5d4520e5533a0e5110d0e4cfac0e48d320e422b81f3038c157c3a8681d4dc47bd1dd3cd4dfa3628bec2f848011b5264e993664c855e0de9916641815e63798c9fa298b1f617c41e9a78025f476f25df741e5c1 else 0x2d091382cfcb3e34ecb3b1e4878f1e2c7881dec7771dc87711dc07661d9075a1d2873a1cdc7321caa170157a12615760a41571fe11569e471565cd3155dc371559b521551a8c64d855260317051541454153933b1535134152cfd41528d3315262fc2d505611f3454585bc3a584943a4)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x4c150fb43e10f743b90e243750db43590cb43190c4430d0b642ccfa33e88f9f3e70f8d3e20f863e14f7c3de4f783da8f663d8ccee33b4ce93388cd5334ccd23338ccc3328cc23304cb632c4cac329e1742d4a12a2d460ae2d41fe42d39e8a2d29cf72d24b486d60b4764fcb455cf4b43 else 0x6c69b0c6c0daff6961a56694da4f6901a3f68f1a39641d905641190163ad8e463898db635980a6025808601980260058005ff97fb5bb96ea5b9d6e45b596d55b4d6d25b396c85125448511943c50e943550bd42d50b142a50a40004cb532c4ca93254c893204c7d3144c4d3124c3d30e) else (if page < 19 then 0x4a4cb052b98313118444f0bcc51214042f41120528143c4fe13f01a9069c477117044c11280da036039b0be40cb032419c06681ca06d01a603f40e50774110a06e81aa02e8059ff67f5845609f8279fd67f4dfd178e5e327331ccb7329cc47305c2e70b5c2b7095c227075b216c7db1e else 0x8882217885620c882a20887be1e687921da86ea219883a20787a21de87561c280fe03c3cccf4e6899a247cfcc94630585c8115f4a7bc5eda7d15ee9686dc07768dd9f68617fa3c212c656ed5b73c14da54018d674568d812ce87dc1f7ca3b17b89e976b15c72928a0e56f4a0927e09e5)) else (if page < 22 then (if page < 21 then 0x90c64608f523618e2a3888e9a3a48eba2e58d123438e4a2ca8c663188b1a28193be2fe8ed23ac8e623908e185608c022fd8be62f888be4958f5e3cd899225d8b6e2d48b2e24a8bd62ee8b9a24b8b162ed8b922e2883620b8b4e2c98b1e1db87661d70e9e2bc8ae62b48ace25c874e206 else 0x3ec949f1eb81cc1f0c7cf8a540424904dc6621c35192b25c092ba63f96fa63d960257f95fa625986a42c955e617985640d903e53f984a40e94fa60f98363e098aa618984260c97ba57c96f25ec95ee5bb97aa55e961255b965255c916645693ba45892aa45792a64ea90ce46490c2479) else (if page < 23 then 0xc250fe7f69b2250912007e123de1038fe1340017270c1a5c0fa44eb3b5933027fa27c12ea26e8488cbb848623a5bbcfa4332229b481622b5d1440248d9dc33471742798c7a859a84cc64b8d1a430a01d6451e3c10543c533c8794513d9081efd44e1f1d4f253b86a2056daba04000ee else 0x27c06588c417788d521512415b161ed8256099d0464353643ef9a8784fc15a1aea1c3370a1ca78b9245892124a5c74f931e650e01fb89e10048ae40d34342338cb5c79462a164c501d8a9c242014429754fe2a5300c025084534782ed7280fbc9ce0eb41ea70be29008c897c7969cce))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xa04280aa026806a012803a00a8019ffe7fc9fee7f48374b5776dd3e289b0a285202240014004f2d8547347c4dd261c8caf59788b44d453524d0cd9e0d243440aa8c0f0d18347856459737ba27e45dd1b212dd716091d7195528c141315b64652a2920ac40478a34bc77a5c23023780a1 else 0x13804c012c04a01240483b30ec830b4b753b041f6062c17f02e40ad02b0379150405f022813f7f3e03780e20147b2deca7b91ece2c24a152cdcb342cccb3228b09e327896c65b1d7f75fd57f45fe15b356c95b072d1d9a766dc62718db676a8194e653de998646818a05a815a04e811) else (if page < 27 then 0x16edc5b1f78a147e6134c19f4fbd56bca113779928437defc1d25b7178b44f11e7479c2c598f82e6d7275bc446f2fa87cb021e20f344d92a892426088d15cd87148d144c811410b4fca1a0a2a441283a61aaa11885b20608395f952c90b212c78b1d0cd03620d8405c01580550150052 else 0x3a9a0a25d0400b69462ab5164c521d107511d0c797073473f28487291d21dae0e2dc871d38544026c7552cf075320948e25b8014305844ca2f05d9828a81df89c62a98095cbe5b2c01e03fcd8406ac79e8862200438496104e5382434d1e215948e388840d1007d5a36cc413005d0a0f)) else (if page < 30 then (if page < 29 then 0x79b00840ccc13e335d30733113f501f18712d8d53761d8cc3412132787edc1e4134cae4df48b12d7c1a261cc9a938288383728e8d1e148361e1c222284cb171e0883a71a5301875190b38241ba5750e2d79d420d89da1f913e58f25b78475020415e020800d57580093ebc04363e868d else 0x3addf1101815742fd10f1d4873c1d02119411c03547b11b050a10f32098c1342dd48b23822c110f0ce48389ef788d9cc872f1812730096c2cc53eb54f56f41e4227779120a18b0013c2ea96cd11e17f06374e2b38b164d367c0861dbcdbc313c26a4fd1c6b798889e15dd6df4fd93d7) else (if page < 31 then 0x3e1c73409916cc6980fbb41e501663d10156d3076e4df98f341e18d8238414e50d9c6f233c15600c40156409ef45380d6343c003a42ed5384f68776707142e1d3c7561d50cb563d93001d0898500cc0600040141053465d04bc23704d8539197c8b005014377bd4113058dcbf007001b else (if page < 32 then 0x94808903a82530cb481f0039188003c01320607dd21dc26c848d6f6431d0c9730d290877128b63fdac82079fdb085c26b05ac3d66921e403ded6c945d11b50f41e956365b0e8a50fff8720fad8775e8c72dd6d743651730449fd72475fd81e18d7d7f7202263d48a862a44d61fccf6f else 0xa07519b46654223ff885e3fbd0b842e48160a815100a9c03d21709eb0a904db217d4234850c1946e085d32f03d163802a55b40ff277bc9ed40d119a20647e546b982b5b29084205e1cb879cd316c6c1bb0ae47e18711191))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x37e81d66abe8bda2f43ed442522806b1ad616e8e67377149f2ca41b621019b766da8bd224e8bd212199b320974420b596e5cf576b5d4d73f6aba8bda2f487c263c33c2010928a2f42165c7c22924b492b08d42245d46265853627a24b97685c8972024aa8bd000492c5c841551fa8929 else 0x20c173a031e169018d72f6e768bd6f591e01378fb311b22962d968bd6514134a2f52c920e008800b40a243f91b551c8da40515366239882757c28bd23c575a5d4215b13656238d1d164862a18727603375324b8f09f80666990a65504178d5cc43bd7b299502ecd1cf40d08314a268b3) else (if page < 3 then 0xa2f68bda2f68bd1ead1bc482e8bd7f5d5fc43d1ebe30ae2d4a2f5486a2f48000939d4e312c38575368bd8a4c15a5e901357e183406c828bd85a087e5ac84ad017c8984ea437a0f98a0d1ea004375941326cde4eb366c855225c908a2f5bed0184a4520b14ca0e488bc051c136993c2bb else 0x3415146a2f68bd63cd74f660488020b8d32a2f50af65c9ac06cc1d4fa2f68bd212447189e083b05917675ca9e3858bdec5119da690f0d41f8c19ef82901b995ad93b4586a33d4d8d035232979036e9ad357ca8bd7af68bd05128bd2d90bc447e1d6611211a1a2f53d151cc699a2f4c89)) else (if page < 6 then (if page < 5 then 0x46e1380225a8bd20f137b6668196a2f44a944ac0245c91764a2f68bd44a5284206027aa2f68bda2f68bda2f68bda2f68bda2f547d139a8bd00728bd00768bda2f575b651883720fa8bda2f58de560d0276aa43448ca0e2da2f68bda2f68bda2f68bd6de867c11bdfc23a75c3ea2f68bd else 0xa2f68bda2f68bda2f68bda2f68bd5ce68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd420a8bda2f6164112a8bda2f4d9d20d514831181a720d88394df10ac20a629542142c22f31d4520fd7381ffe8bd6cc513331e928ea2f4b9674f4fa765a0510) else (if page < 7 then 0xa2f68bda2f4141a2f45fea2f68bd1df68bda2f68bda2f68bda2f68bd37168bda2f68bd8c168bd49d1ec8a2f68bda2f5ec72c55ad4a2f68bda2f68bda2f68bda2f68bda2f68bda2f490ba2f68bda2f68bd1eb28bda2f68bda2f68bda2f68bda2f68bda2f68bd33e28bda2f68bd04fe8bd else 0xa2f68bd1fbe8bda2f68bda2f68bda2f68bd00668bd086882aa2f68bd114e8bda2f68bda2f5b8fa2f51fba2f68bd034e8bda2f5cfca2f45425cde8bd495e8bda2f68bda2f68bda2f68bda2f6255a2f68bda2f62cea2f68bda2f68bda2f68bda2f68bd8d228bda2f40bca2f68bd41428bd))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa2f68bda2f68bd525938b4e528bda2f68bd151cffda2f68bd46a28bda2f68bd002800fa2f68bda2f68bda2f62c1031409004fa8bda2f68bda2f60afa2f68bda2f68bd6b5538aa2f48d4a2f68bd416e8bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f4018a2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd8ca8133a2f68bd47e8cbba2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd10a68bd57ce8bd) else (if page < 11 then 0x31f23a3a2f526da2f50f2a2f68bda2f5081a2f404086128bda2f68bda2f68bda2f5f83a2f68bda2f68bd43c68bda2f68bda2f68bda2f68bda2f68bd12d68bd6e2416691f14dca2f68bda2f4228a2f68bda2f558aa2f68bda2f68bda2f4763a2f51cda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd36728bda2f68bda2f68bd30de8bda2f68bd5d5a8bda2f68bda2f68bda2f5761a2f68bda2f68bda2f68bd)) else (if page < 14 then (if page < 13 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f4349a2f51bba2f68bda2f68bd) else (if page < 15 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd) else (if page < 19 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd)) else (if page < 22 then (if page < 21 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd) else (if page < 23 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f61c9a2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f6310a2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd) else (if page < 27 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f633aa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd)) else (if page < 30 then (if page < 29 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd51c28bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bd03b28bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd) else (if page < 31 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else (if page < 32 then 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd else 0xa2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f4a0ea2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bda2f68bd))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9401a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801800a404c0089402a00d003801800a4048008e4052025004f2029013802690138094013c80a404e025af05380bc04f520a7014809e4c0a603300d8050027011001a9c05e027003d380dc05e027ce037017809f7017809c00f4e029013801f380a404e007a701b80a404f9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013c9014806401a00a004a02200249014806401a00b004a0220025280d404a005ca0350128017280b404a005ca03501680975016809400b94052025002d280d4052025ca03501480975014809400b4a02d0148097280b4052025b4052025002ea02d01480963009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00523009802c00e004001900b00223009802c00e004001900a00239010806402bc806402e009e404201900bc5812c05601b007802e0120034b815c06e0179702b806402f5c06e01900bd700c805c00fb806402e007ae01f00c805f700f806402f2a05500c80565406a01900ad501a806402b2a01900a8016a806402a005d4032015002d500e806402ba8074032015,0xe700e0c0da80d440ce00c7c0c4f0c220bf50bc80b990b6a0b060ad70aa80a7a0a4d0a1e09f009c1099309660937090908dc08af084b07e707b8078a075c072e070106d306a406760649061a05ec05bf0592052e04ca04660402039e03710344031702b302840255022701f901cc019e01710142011300e500b60088005b002d0000) else (0x2f407a035016fd01e80d405be80d405a01dfa03d01d80b7d01d80d405b7207901c8066e40f2039014f901c80a40337207901c80d7c80e406a019f203901a80a7901a80a40337207901c80dfc80e406e019f203901b80a7901b80a4033c80dc06a0199b84a66c0b603b00f8070037019005a6c0b603b00f8070037013005adc0ee037013f701b809c02fb80cc04e017fc06e033013cd42533405a00f007003501900900293405a01d007803801a80c80293405a01d007003501900900293405a01d007803801a80900296a07501a8057a80d40660159902c80e403a01a00cc0440129902c80e403a01b00cc044012ec06e035019cbc25b2f094cb815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260077e02f013803ebc07e02f015de02b013803ff01780ac04f2d094cb00d803c01800b40540240064b015803c01800b40540240064b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240066d01e80b401bb407a02d012fa02d0128037680f405a02bad01680ac04b680ac04a00df405a02b012ca815406a01d00b00560220054a815406a01d00b80560220055580ec05e02bab01780b4057ac05e02d015f602f01680ae52119,0xeee0ebf0e910e640e360e090dda0dab0d7d0d4e0d200cf20cc50c960c680c3a0c0d0be00bca0b660b020ad30aa50a780a4b0a3509d1096d090908a50876084807e407800753073d072706c3065f05fb0597056a053b050e04e104cb04670403039f033b02d702a9027b024e022001f101c40197013300cf00a00071004300160000)) else (if page < 3 then (0x53819c06e02f014009e04a02353819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e04600767817c09e00fcf02f813c0979e04f025811e7812c08e00fa684a69806c02e014009a04a0220032980cc03601700a004d0250112980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340da04d025e6817409a04bba04d02580376817409a04bda04d0258116e8134096045a5851f3c19604f025d2819406a02d013009604200552819406a02d01380960420056581ac0b604bcb035813c097ac0b604f025e581ac09a04bd605b026812f2c09e04d025eb02781340976c09e04d025d1c2577c0ae04f023d1818c066027012008e04200351818c06602b012008e0420036702b811c00f8e04f023801f3813c08e007ae04f023801f3815c09e047ba0550268117140ca045002e2815408a005ca05502280171409a045002e5026811400b8a0550268116a813408a005ca05502681167c0be02000fc074036017007afc0fe03f017ff01f80bc03f7e07f01f80dff80fc06e01ffe03f01b80bff80fc07602ffe03f01d80de780bc03e010007a03a01a0072f40fa03d016fd01e80b403b7a07d01e80d7e80f406a01d,0xeab0e470de30d7f0d1b0cec0cbd0c8e0c600c4a0be60b820b1e0aba0a5609f209c3099409660938090a08dc08c60897083307cf07a007710743071406e606b70689065b0645061705b3054f052104f204c404960468043a040b03dc03ae037f0351032202f402c602620233020501d601a8017a014c011e00ba008b005d002e0000) else (0x37c0fe05f02bff02f815c03ffc0be057027ff02f816c09ffc0be05b02bd7428f5d09ed742575c06e01f00c005d02d0150039ba07d02e8077740fa05d026fd02e813403bba07d02e8157e81740aa01ddd02e815409b740aa04d00efd02e815409bf40ba05b026fd02e816c0ab5806c01e00c005902b01500915806c01800b205602a0120031b207902c8067c81640aa019d903c81640afe40b205700cd902b8154033e40b205702ad5c253fc0ee05f02bd581ac07602f01600ae0520235581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602c015c0a404600b5581ac07602f01600ae04600b6b81dc0ae047ee057023805fb817c0ae017be057023805fb815c0a6017d702c815c08f55094fd03a81740abe40ea05902ad501a807402e01600aa05200a5501a807402c01540a404400a6a81d40aa015d503a815408bd40aa04500af502e815402baa05902a8116c815408a015ea05902a8117540ba05902af502e81640abd40aa05300af502a814c08bd40ba055029d481a407202d01500a604200969816c0aa053e605702a814ed815c0aa053a784de9e129a701b80bc050027812808c00e,0xd6e0d3f0d110ce30cb50c870c710c5b0c450be10bb20b830b550b260af80ac90a9b0a6d0a3f0a1109ad0949091a08ec08bd088f08610833081d07ef078b072706c3065f05fb05cc059e05700542051404e504cf04a10473040f03ab037c034d031f02f102c2029402660237020901db01ad017f011b00ec00be0090007a00640000))) else (if page < 6 then (if page < 5 then (0x1d40ca05501afa81f40ea035f503e81d40abf40ea05501afd03a81940abea07903a80d7d40f207502af903a815406be40ea06501af903a81940abf40f207501afd03c81d40abf40f2075032f5039815406bf40ea07301afd03a81cc0abe40ea07301af903a81cc0abf40f2075039dc42af710aadc429f710a6dc426f7109adc425f71096dc42537108cdc01e008003881b80d80680285c01e007103701b00d00500185c01e008003881b80d00500185c01e008003881b00d00500184081fc0e206fef03f81bc05fde07f037813ff81bc09e02ffe06f03580bfbc0e206f017f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02ffe071037819f881bc0d602ffe07103781afb40fa06d016f681f40da04dfa06d02680b7b40e206d016f681c40da04de206d02680b7b40fa071036fd03881b405bf40e206d026f1036819405bc40da065026fd03681ac05bc40da06b016fd03881b40d75e06f01800be05a02b013803dbe07f02f813ff817c09e01f,0xbad0b7f0b500b210af30ac50a960a670a390a0b09dd09af09810953092508f708c9089b086d083f0829081307fd07e707d107bb07a5078f0779076306ff069b063705d305a405750546051804ea04bb048d045e0430040203d403a60378034a031b02ec02be028f02600232020301d501a70179014b011d00ef00c1005d002e0000) else (0x2fa129be03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd03e81d407bf40ea05d01efe81f40f605dfd03e81ec0eb7b0a9de81f407c03d81c80d405a01d7d81fc0f603bfb03f81ec0b7fc0f606b01dff03d81ac0b7f607f03d81cff81ec0e603bfe07b039816fec0fe07d03dff03e81ec077fc0fa07b02dff03e81ec0d7fc0fa07b039de42e3790abde42ab790a7de429b7909bde426b79097de42537908cde010007903b01d00d005801c5e01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40ee039f903c81dc0ebe40ee07501cc081e40ee075bb851fe41ee07903bc081fc0f2077bb03d80f007703901980ac036f703f81dc06fee07f03b815ff81dc0ae037fe07703380dff81dc0ce057fe07703980dff81dc0e6057f207702b80dfc81dc0ce057f703f81e40effc0f207701bff03c81dc0affc0f2077033f903b81cc0affc0f2077039fa81d40aa035,0xd160d000c9c0c380bd40b700b0c0add0aaf0a800a510a3b09d709a80979094b091d08ee08c0089208630835080707d907ab0795077f07690753073d0727071106fb06e506cf066b060705a3053f04db04770448041903eb03bc03a60377034802e402b502860258022a01fc01ce01a001720144011500e700b9008b005d002f0000)) else (if page < 7 then (0x36014009904b0250110018d805c02801320960440063601700a004c8250110018b904c825c0333209704a8066e413209704adb0278130097049021802dac09e04c025c12408600b6b02d813c09804b824802dae0b704b805f5c12e08700beb82dc12e087b704f825c02fae0b704f825f5c13e097043db827c12e087d704c825c02fae0b704c825f5c132097043db826412e087b704f826412f3e09904b821ee416a09904ada02701300950490210029a809c04c025412408400a6a02d013809804a8248029a80b404c025412408400a6a82d412a015d504a821402baa0b504a8216d413a09500aea82d413a095d504e825410b6a09d04a82175413209500aea82d41320959904a821402baa09904a8216d4132095042ea8274132095b504e826412b3a09904a82173815c09e047822810c00ecc056027011a08a04200331814c096047022010e006c4052025011808804280120208103c81c6040fa079038c081fc0f20718103f81f40e30207f03e81e6fe179bf85c6fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbf81dc0be03ffe07b03b817e040fe07b01fc081fc0f6077be85e6fa171,0xe860e300dda0d840d550d260cf70ca10c4b0bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c109920963090d08b70861080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a04f4049e044803f203c2039303640335030602f002da0276021201ae014a00e600b8008a005b002c00160000) else (0xef05f82bc1577e0af055823ebc1560a7047df82bc1560a7bc05802b41540a404600b3b01780b005682a814802cec05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b3b415a08d016de82b411a02dad055823405b7a0ad0558236b41560a5046dd02b81580ab0510228055d40ba05702ac14408a0157582ec15e0abeb05682ac0575e0ad05580afac15e0ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720a9014f482c4152029e905c82c4153d20b90548297a41620a9052f482a414e029e905c82a414fd20b1054829ee416e0a9053f302d815c0a8053828804dcc0ae054029c1440860135b829c10e027e705b829c10f5e0a7043809edc15e0a7013db82bc14e087a9053821c04f6e0a9053809edc1520a7043d782a414e027af054829c10f6e0af054829f901680ac0540294144024e405a02b014a0a20420092d414a085012d6829410a025e5056829410b6a0ad0528216a414a085012da82a414a025e505a82a414b6a0a90528216b41520a5042da82b41520a5de05f028013e096047007b701780a004e825011801cd805c028013209604a0222e014009904b0250110018,0xecc0e9d0e6e0e3f0e100dba0d640d0e0cb80c620c330c040bd50ba60b770b210acb0a9c0a6d0a3e0a0f09e0098a093408de08880832080307d407a507760747071806e906ba068b063505df05b005810552052304f404c5049604670438040903da0384032e02ff02d002a102720243021401e501b601870158010200ac00560000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xc105e82ec15b820bd05d82d6020f906082e7e01800b905b02d0150038f806002e416c0b404c00e3e01800b905b02a0130038f806002e41680a804c00e3e41820b901cfc8304172099f906082e4153720b504c80e6e416a0a904cfc83041720b5c105c82d4133720b704c80e6e416e0a904cfc83041720b7c105c82dc133720b705a8266e416e0b5054e082e416e0b5f605f02e016e0b205300dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dbdc17e0b704bfb82dc1660a7b7059829c12f7e0b7059825efc16e0b3053fb82fc1720b7bf05c82dc12f720b7059825ff41ea0bd05ade02e016a0b20520250069e80bc05c02d41640a401a7a02f01700b50590250069e80b805a82c814809401a7a02f016a0b20520250069e80bc05c02d414809401a5e82d414a095f505e82d41677a0b50598296e416e0b5059f902e816c0b40598288125e60b705980ceec16e0b3019db82d4166033f305b82d4167760b705a82cef81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02ebf057823c05fde0bf057823ebc14e08f017df82bc14e02fef05f82bc14f7e0af053823fbc15e0ab017df82bc15602f,0xef40ec50e960e660e100dba0d640d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a2609d0097a092408ce089f08700841081207e307b407850756072706d1067b062505cf0579052304f404c504960467041103e203b303840355032602d0027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x6b832418e047d7064831c10fce0d7064831f3c1920c7023e7832418e087d7067832418fc80d4066032018a0c20227203501980c50610210089aa0c504281172418a085022f2832418a085d5064831408baa0c90628217941aa0c9062e6832418a045cd064831410bca0cd06483175419a0c9062e082f81780b805802800810006082f81780b80580102000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c105c82c6020c105e8286020c105e82c6020c105f8286020c105f82c6020c105f82f70417e0bd058e082fc17a0b9fe06002fc1740b604f00fbf81800bf05d02b813c03efe05f82e816c0ae04f00fafc16e0af01fdf82ec15e03fbf05d82dc15f820bf05780ff0417e0af04fe082fc16e03fc105f82dc13f820bf05b82bf0417e0bb057e082fc1760b7fc05e82e81680ac04e00f3f417a0ad04efe82f416a03dfd05e82d413bfa0bd05a82b7f41820bd01ee082f413a03dfd06082f413b820bd05680f7f41820bd056e082f415a09dc105e82d407bfa0c105e82d70417a0b504ee082f416a0adfd05e82ec15bfa0bd05d82d6f41760b5056fe830417a0bb,0xd9f0d700d410d120ce30cb40c850c2f0bd90baa0b7b0b4c0b1d0aee0abf0a900a610a320a0309ad095608ff08a8085107fa07ca079a076a073a070a06da06ab067c062605d0057a054b051c04ed04be048f04600431040203d303a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0xf706c835c18fe80dc06c03541a40c404a7a03701b00d506903100a9e80dc06c03541a409402a7a03701b00d506202500a9ea0d50628257741aa09502aee835418a095f506e835418baa0d30628157541a60c504afa83541a60c5dd06a834c12bea0dd06a834f741aa0d3062f903681a80d306102480a5e60db06b834fcc1ae0d5069ed835c1aa0d3ee06f034019e0ca063023b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bbc1be0cf027ef833c18e04fdf067831c11fde0df067832f7c19e0cb063f603701a00cd0650310119b80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0cd06282377419a0c5046f6833419604ded066832c11b9a0cb0628237b419a0cb062ee83341960c5da06703301960c2045012bac19e0cb025ed833c19604beb066832c097b60cd065812fac19e0cd065ed833c19a0cbd8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c832418bd20d9064831fa41a20c9063f4832418e0c5d9064831c18ba20c906383175c18e087023f3835c18e047e706b831c10fae0cf063821f2418e087023f3832418e087,0xecc0e9d0e470df10d9b0d450d160ce70cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b190aea0abb0a8c0a3609e0098a093408de08af08800851082207f3079d074706f1069b0645061605e705b80589055a052b04fc04a604770448041903ea03bb038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107083741b3c20df06c8286020e106f8367841be0dd06cff03801be0da06702780bdfc0df06d035819c09e02f6f835c13e05fdf06b833c13fbe0db06b833f841be0cf02ff0837c19e09fe106f835c13fc20df06b833f841be0db067f0837c1b60d78083f41c20ddfc06e83681a80cc04e01737419a09d02efe837419a09dfd06e835413bc20dd04e8177f41c20dd02efe83841ba09de106e83340bbc20dd0668277f41c20dd066f083741aa05de106e835413bfa0e106e8357841ba0d5066ee836c19a05dfd06e836c19bba0db06a8337841ba0db02efe83841ba0dbe106e836c1abf40de06e036c1a40ca02d708364192059e106c8324133f20e106c8327841b20d504cf083641aa0c9f906c835c193c20d906b8267e41c20d906bf083641ae0c9e106c835c1abc20df06c835fd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056df06b825c0afee0df06b815fdc1be0d704bef835c18e057df06b831c12fee0df06b831f5c1a60c704bef835c1a60c7,0xd9a0d430cec0c950c650c360c060bd70b810b2b0afc0acd0a9e0a6f0a400a1109e209b30984095408fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b00581052b04fc04cd049e046f0440041103e203b303840355032602d0027a022401ce01780149011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x4001f20f607403601700788003e41e80e806c02e00f1f20e905c81e6020f907481e7e41ea0e903cfc83d41d20b98083e41ea0e9f907b83a40f3f20f707482e6020f907b83a7e41ee0f5074ff03e01ee0f207302d80edfc0f807b83981ac0b603b7b83cc1ae0b7f907b82dc0eff20f706b81dfe41ee0d705bfc83dc1ce0d7f907b83cc1aff80f807a83c81c80d403a7c03d41e40e406a02d00e9f80f507903901a80b403a7e83d416a075fd07a83540ebfa0f506a82d7e41ea0b503afc83d41aa0b5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0e5fd07a83cc16bfa0f50798357e41ea0f305afe83e41ea0f3fa07b03d01e60d205901cbf81e00ef075039815c06efe07803bc1cc0ce05701bbbc1ce0cf057f783ac19e0affc07803b41d40e406601b3f01e00ed075039015806cfc07803b41c80cc05601b3b419a0ad036fe83b419a0aded072833415bfa0ed07282b7f41da0e5066f683ac19a0adfd07683ac15bfa0ed0758337e81dc0ec075832815406af807803a41cc0e405401a3c01d20e60720320150068f90748324153d20e506482a7e41d20e5054fc83a41ca0c9e90738324153f20e907382a7e41d20e7064fb03b81d00e706302980cdc20de06e03601a00a00304001c20de06e0360140060,0xeab0e540dfd0dce0d9e0d6f0d400d100ce10cb20c820c530bfd0ba70b780b490b1a0aeb0abc0a8d0a3709e1098b095c092d08fe08cf08a008710842081307e407b507860757072806d2067c062605f705c80572051c04c6049704680439040a03db03ac037d034e02f802a2024c021d01ee01bf019001610132010300ad00570000) else (0x1d306973c19dcd06672c195c902471c08dc5062714089c10206fc07dbd05e6e4071b705b6d4169b30596cc065af0176b4059ab0556ac055a905469c14da50526940499904c65c12d9504a6540290007f83f81f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583290107f03f01f00f00600202020e10608206020f90608206020f90708306020fd0708306020fd07c8306000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0ed06e82f7f41ea0dd05efe83d41da0dd8083f41da07d8083f41da0bd8083f41ea07d8083f41ea0bd8083f41ea0edfd07d837417bfa0fb07a8377f81f80fb079036817407afe07d83c81d40da05d01ebec1e60db03dfe83ec17607bfd07d83ac0f7fa0fb07582eff41f60f303dfe83ec1e60bb8003e41ec0f407403600f10007c83d81e80d805c01e3e41ec0f40740360170078,0x1045102f101910030fed0fd70fc10fab0f950f7f0f690f530f3d0f270f110efb0ee50ecf0eb90ea30e8d0e770e610e4b0e350e1f0e090df30ddd0be509ed07f5079e076e073e070e06de06ae0657060005a9055204fc04a504760447041803e803b803880358032802f902ca0274021e01ef01c0019101620133010400ad00560000)) else (if page < 15 then (0x3e0116078f803c002fc0116070f0038002f80116060e0030002f58116056d602b002f500a800bce045813b3809c00bcc045813320116048c8024002e2c0878008b0206001000176c08b01b5b00d80176808b01a5a00d00175c08b0175700b80175808b0165600b00175008b0145400a00174608b9804580626003000b8b009c9802f5c19e0cb02b813c097ea0d305b81d40a6037f906e82bc0f205d017fd833c15e07b02780bfe41960ab03c812c0578e0bd054811c07a029bd05782a407a02f014fc835414a07902a80974c1960a5029812c04bf20a504c81e404a019f9053825c0f202700bc02100ff83fbfa0fcfe81f3f2078fb83dbea0f4fa81d3e20f0f783bbde06ef683b3da06cf481a3c2060ef817bba0dcee8173b20d8eb815baa0d4,0x8fe08dc08ba0898087608540832081007ee07cc07aa0788076607440722070d06eb06c906a7068506630641061f05fd05db05b9059705750560053e051c050704f204a90460041703ce0385033c02f302aa0261021801cf01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x5b00d80475c0a30175700b80475802c011d4028c05150028011ff02600fc018fc04c01f0031f009803c0063c013007000c6b02600ac018d404c01500319c09802700633013004c00c6402600900189802180630013004000c5b026006c018b404c00d00315c0980170062b013002c00c540260050018980118063f812607efe03f004ff012607cfc03e004fe0126078f803c004fc0126070f0038004f80126060e0030004f58126056d602b004f50126054d402a004f3812604ece027004f3012604cc804981232009001393021e0024c08180040009db024c06d6c036009da024c06968034009d7024c05d5c02e009d6024c0595802c009d4024c05150028009d1824e4c0474601398049806260030013fe04581fbf80fc00bfc04581f3f00f800b,0x90f08ed08cb08a9088708650843081407e507b607870758072906fa06cb069c067a064b061c05ed05be058f0560053e051c04fa04d804b6049404720450042e040c03ea03c803a6038403620340031e02fc02da02b802a30281025f023d021b01f901d701b501930171014f012d010b00f600e100cc00aa00880066004400220000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x2d816803601a7f02b80fc02efc05701f005df00ae03c00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d5c0430176002b808002eb605700d805d680ae01a00bbf815807e0167e02b00f802cf805601e0059e00ac03800b3801580600166b02b00ac02cd405601500599c0ac02700b32015804801656010c059800ac02000b2d81580360165a02b006802cae05600b8059fc0a803f00a3f015007c0147c02a00f0028f005401c0051c00a803000a3581500560146a02a00a8028ce0540138051980a802600a32015004801454010c051800a802000a2d81500360145a02a0068028ae05400b8051580a801600a3f814607efe03f008ff014607cfc03e008fe0146078f803c008fc0146070f0038008f80146060e0030008f58146056d602b008f500a8023ce051813b3809c023c8051812320090023c0051810300080023,0xaa20a730a440a1509e609b709880959092a08fb08cc089d087b084c081d07ee07bf079007610732070306d406a506760647062505f605c705980569053a050b04dc04ad047e044f042003f103c2039303710342031302e402b5028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0xf006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267803300e004ce00660180099ac0cc02b01335019805402667033009c04cfe06401f8091f80c803e0123e01900780247803200e0048e00640180091ac0c802b01235019005402467032009c048cc0640130091fc07e021fe01f0087f0078021f801c0087c0060021eb0158087a8054021e7013808790048021ff03000fc040fc06001f0081f00c003c0103c01800700206b03000ac040d406001500819c0c002701033018004c020640300090040c00218103f816c07e01b7e02d80f8036f805b01e006de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b6402d8090036b602180db0016c04001b7f02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a01200696804301a6002d0080034,0xb240af50ac60a970a680a390a0a09db09ac097d094e091f08f008c1089208630834080507d607a7077807490727070506e306c1069f067d065b0639061705e805b9058a055b052c04fd04ce049f0470044e041f03f003c1039203630334030502d602a702780256022701f801c9019a016b013c010d00de00af00800051002f0000)) else (if page < 19 then (0x5880c684043880871004e200d8401ba009c401f0803fc013e00d8f007cf017803e7807c01f7807c01f3c01e007bc01e0078d006cd01680366807401b6807401b3401a005b401a0059600ba4032009a4012005c802400b4802400f9004801e3809c00f3805c00f3803c00f1404a0059402a00587003c280178b1c0f811bbf2718ef121846fd179ed3164ff81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070fc07001f00c1e00e00380183f81ac07e02b7e03580f8056f806b01e00ade00d6038015b801ac06002b7f03500fc054fc06a01f00a9f00d403c0153c01a807002a7003500c0054d606a01580a9fc0ce03f013bf019c07c0277c03380f004e,0x8570842082d081a080707f407e107d007bd07aa07990788077307520731071106f006d006bb069a0679065906380618060405e405c405a50585056605450525050504e404c404af049a0482046a0452043a0422040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x18e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f8a0a5042e2825410b4a095042e2823410b840a2049022810c084a3043c9821e2c10f4608593042c582161c10bec0ee073f6075039eb02580afd81ac057ec0d604bda06b025fb03681afb819c04fdc0ce047ea065022f981cfac0d7ce067e5032f3035eb033fb02d812fd816c0a7ec0be05bf605d02ddd02d812e3810fd80ec057ec076033f603f01dfb01e80efd01d80af880c4053c406202dc405a029e2031017e202f014ce0238403a0198403e019be03f00fdd00e8056e808403bb605bbb01dcf807e7403b6c0776c03bd8077e01d,0x74d072b070906e706c506a30681065f063d061b05f905b0059b05860571055c05470532051d04fc04db04ba0499047804570436041503f403d303be03a90394037f036b03570336031502f402d302b2029e027d025c023b021a01fa01d901b801980177015701440124010400e300c200a1008c00770062004d0039002500120000))) else (if page < 22 then (if page < 21 then (0x5882bc153620af056f08304143c20a104cf0828413b820a104ef0828413f820a104fef82fc13fbe09f047ef827c12f7e09f04bee82f413bba09d046ee827412b7a09d04ace825411bb40ba04f027012408adb05ddd824f6c13f7609fdb04edd82767c13b26013d3049d9824e5c1272a093d0058028011c08c0446882c744143620a1d1044d882274411b6208da1046c682274411f6208fa1047c782263c11b9e0af047e7827c11f5e09f047e7823c10f5e08f043e682b411b9a09d046d6827411b9a08d042d6823410b3a08d042c5802f2c1175608b8f045c6822f24152089c9044821724112087,0x73b071906f706d506b30691066f064d062b060905e705c505a30581055f053d051b04f904b0049b04860471045c04470432041d040803f303de03c903b4036b03560341032c0317030202ed02d802c302ae02990284026f025a02450223020101df01bd019b017901570135011300f100cf00ba00a50090007b0066004400220000) else (0xbc058028c11802cbf03f810007f03c81b80bc03e01bec02dc14009904a02200312805401a007003001780a400fb00d505a82a414009904400636016e0a9050026412c018e106f83681ae0ba04e0248115c80d4066032010804401200500180097007802000fe071034013c0617807c02000fa079034016006a029d806b83401920c4044012008f9406a02d013009604201d007803801200579834c167f60f3069fb83cc167f60f7079fa83cc1a7f60f5079fd83ac197de0eb065f683ac197de0ed075fb83bc1cfd20e7053f4839c18fee0e9073f783a41cfca0c5052f6839414bda0e5062fa83b41cbd20e5052f4839418bea0e9072f683a41cbe40ea07303901840a2f3075f5839fac1cbce0e5fb06f836f7c1b60cbdf06d834fec1ba0dbdd06d832f741b60d3df06e836f841a20c9e106883374419a0c9e1068833f4419e0c9fb05d82aeec1660abfb05f82eefc1760abbf05d82cef41760abbd05d82cefc17a0bbc105882a7041620adb105682a7041620af,0xb9c0b600aef0a990a3509d2097c0919089d083907c8076506db06b90697067506530631060f05ed05cb05a9058705650543052104ff04dd04bb0499047704550433041103ef03cd0384036f035a03450330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 23 then (0x1e00ae04001c40dc06801f00bc04c009ae043021005de008604201c33810c0840276002a414e08402000dbf819c07e03881bc05fe00ed06602b00dbfa0f207683981c80c2056828a980cc03881700a004d02200b4019fa0cd05e02c015a0a40167383241700b0054822010e028cf064829812c088043801b5010c08402a66021810804c9602b00e204d01e00c005a02400653819c07f03881780a004f023003a000ff07f03f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581a80d306903301960ca00aad010c08401a6002d00fa03d00ef0837c19e0ba04f027012408a97032015c07f038812007c030013003bf41f60e6072032c1840a204f027012408afd07a03b01be0dc05f82f013809204501f30417e0a803f80fc0510007e83d01d80bc055827813809204501f3341920b0056828011c088c004302100815808604200b3a01b00d006482e01600a9044021c090028fb06f82fc1380920457f03781a00c604701c40de02fd00580280116088fd07083041700b50580102980cc05401b00b805002200a001970078032010006e0340140090030fd07083601a00c10300177941920ad0548298110028fd07083041700b00568103f41c20d806a83401820a003070832413209604a02200317107f02000fe076037017807dfc0ce04001fc0ec06e02f014009e04601f003ba01b00d50668324110048b805a82b41520a604400a2c41520400177083701b00d005002040f2071d806b83401920c4044021c091c00a20490218108060a6033019006c02e01400900440065c413805c01e008003a0140065402181080289804302100316c08604200db2010c08402470832417009904b0220031840b60510218108036d806a830416a0a004c82200317e07f02fc10007f03b01b80bc037df06b02d812e092043015c06fbe0d605b025c12408600b51818c056024011c0840270037203501980c506102100aa04d9402a00d003801a80c00520059402a00d003801800a4048005,0x177116f416c516961667161e15d51599153614c5146f140c13b61387135812e71276107e104f10130fb00f320ea80e1e0dd50d4a0cf40cc50c960c0c0bc30b600b240ace0a5d09ec0996094008ea0887083107cd073606e0068a065b05f80595054c04db04770448041903ea03bb0365031c02b9024801e5018f012b00c800640000) else (0xa2035419206402a012008a0420024602280d505a82600b005401c00d00320160090020009a00c1057827c118088c906302bc14c096043801b3c19a0b0050027411c088e907282f01740b005702b41480a2046022805f4e06701dc0dc057028013c02e00ec9462105d00eaac0d603f81cc0bc05802b815408d780ab03e01ac08003c81d80d005e02c015c0aa046022d581ac07603a81780b005702a811808bea0f306f03601ae0c602b7403841aa0d0064822010a048d505e02e016a0b205200d3b01760b0056829011802cec070836c1a00cf06682300990007e83e81d80dc05a81f24c0c0033010006c02e013801b0016e097020006402faa0c90520250118088042de01f008003c81a00b005501a80a7341920a404a022010bde0e005781c40de060b803c010007103581a00a0030c2054828812408a044dc01e007f03881b00d00500187e83e41820b805802b4140040fc07803901980bc05802b414808c03600b3601aa0b8050026411008500c7002f81600aa05302380c002eb7c59304f0270042019dc06082b414009d04a0072d010807402200f007002400a00300125c0ae03d81ac07c02f010ff03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400ac105881c00512c05601b007802d0150092000e106a834019a0a004c8183681820bd05a827812408ae806c035c19e0c90440123901680ac0528288108035016ed03041740a1049022af209802c00e004001900b00228e04201100480140060027c02a010007903a01a00b003801800a404c0089483e00f207603a01a00b0038fd06d030417a09e049022a500a803400dc06a03001680a404dc80cc06402100bc05a02b01100480140060025c415c06e02800c005e02d013009404000e0047e82e016a0b205202500690007c83d81b00d506082d40f10006082ec1700b00500102520ac03600f006002d0120032df164c13c09c00f0072580ac03600c005e02d013809001e00c9481400600200070030011c20dd0668218108054da06082fc16e09c049022ad015007403400f007003501800a40480140046a027013009504902100aa0198003601a00bd05d028c14009e0306b0218108056,0x192c18bb180917c0176a1714167d160c15da156914b7143913e31380132a12d41271121a11b6116d111710a6105d10140fb00f670f030ea00e160db30d500d040cae0c320bdb0b520abc0a8d0a3609d2097c092608c3087a081607bf072806c4066e05fd056704cf0479041503be035a030e0290023901f0019a010300a0002f0000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x1a68ce7930c4b928c478e8c27888bf7880bf3878bef848bd7840bd37e0ba37d8b9f690afbdac1f0078b882b015006c03400f005a0290130093f01c00dd06a03300b9a80b404e025410805501aed035c16e0b5059827012e09204570835c17c0b7050027c11c01ed705f02e016e0b205300db601aa0b805a8280132096044514084022009002800c0049f810804401200500180092c05601f409a03c01800b4049ec0f505f02f41700b705a825806d7e07f02000fe07a03b017805fc80b4054029414408401a80a69c0ce03d81b80d605e028013c08de80b805b82d415a0a904b82501100340145f82000fe07083701a00a004001fc0f2076037015c07d7807c02000fa079034016006a019f406082e016a0ad0548250069fa0f405c02d415a0a904a00d3f41e80b805a82b414809401a7302b81500a7051021805e029bf03f810007f03e81d80dc066032010807c02200f007002400abe03f010007f03e81b00cc06402e010807802200f007002400a9402a00d003801a80b40520089482b80dc04f01f00c005e026bf03f81be08003f81f40dc066032013c08403e01100780380120055f81fc08003f81f40dc066032017808403e01100780380120057ec0fe07dfc05a02000fa074036017007803801a8090029cc0b6054029c14408601b80a7841ba0d505d02781380920455f81fc08003f81d80dc05e01b80be9c0ce03701780a004f02300be5c0ae03f81c406e02f013003a000c105a82c015a0a90500102300e1050816007001900b00230417c0b805a82c015a0a00205e01f007d03c81d80d005801c4b815c07102780f805e0269702b80dc03e01d80c005e02d00777037819e0ca063013ba01b00c90630310091be0da05f82e81380920454a015006801c00dc05e029004454084022009002800c004da06082fc15e09c049022af80fc05a82000fa06c02e00d404b0007083781b80d80304601c20a102c00e00320140045b0278130097049021806e019a203800c806002a012008a004,0x16d516bd16a5168d1675165d1645162d161515fd15e515cd15b51590151214c91473140313a0134a12e71290123911d511651101109e102d0fa30ef10e800e1d0dba0d570cf40c280b5c0af80a9409bb08ef08cc083507d2076f06fe069a063605d2056e050b04a7045003df0396034d02f70293023c01e60175012b00c700640000) else (0x9e8108044012005001800933021008802400a003001256042011004801400600249c084022009002800c004928108044012005001800917021008802400a0030012e20ea03d01b80d806b02500aa5e0ea03d01b80d806b02500aae20e603b01b80d0067023009ae20e403a01b00d00650220092e20ba03d00f807803b01900aae2050018008001c00c0045c410c046013005801c008003ca410c046013005801c008003dc41080440120050018008002ca41080440120050018008002c641080440120050018008002d7c049022802400ab24569049004ac9022810c08400500180095a01140840050012b4022810c00a00374107903c00e4070ed474107901cba183c80e5d0c1e0070e8470307503900d4064e8470307303900cc064e80717073019ba01c0c1c8064bd45bf0540288050022ba05a5051027804401ebd05bf051008af316f4144022ba05a7051008ae71694144022b785a704f007ade164c13801cb4c57d04e00733b192c1840c0021010326830818004202067632683080859d0c960c2021672324830808593c184042c9c62505d00eb26188c17403ac9061f05d00eb6283681ac05a02b6ee36283680b5b1c1b405ad8c69d06a01534f83500a9b10d360ce02769e33a8330099a78cea0c802467706401237783800c1dac1fc07eddc6c7d8c69fd8869dd3c677d38675,0xf840f2d0ed60e7f0e280dd10d7a0d160cb20c4e0bea0b860b2f0acb0a670a03099f093b08fc08ca0871083207f307b40782075d073806ec06a0066e063c05f005a405720540050e04dc04aa0478044603fa03bb038903570325030002ce029c026a022b01f901d401a2017d014b011900e700c2009d007800600048003000180000)) else (if page < 27 then (0x3f41e80d806b83541740b404f027013009204502100a8014fd07a036c1b00d706a83100a97104f01fc09e037010007c033bb8b260c20510278138042011007bf81e00ef073032c15c06efd07a03041700b505202500693605b01fc0ec03801b80bc052016fd07582ec1600ad0520230059930bf60ba01d64c2d382e814409e01d008803d2e07002b80fe071030013c06e029d806b833c1920c40440123f81e00e6070033817c0b0057829811c06e03000bbe01e00e907202a014e068f405f82f01700b705a828013209404400d0031fc0f607003601ae0ce063027812c07f02b013f8011a08503881b40c14e07003380fe07103001780a00460076c030416e0a004c822010e018d805c02dc140099044021c031930b7a0ba05100e8045f00f007203601ae0d0064831015008803401238016a0a503000a404b0006082f016e0b00500102000da06082f01600af056827812408d0450103f01e00e406602f01600ad05201b009a00dfc07a03801b00d706482d4110085030015004bb00d706082dc13208800c53819c07f03e81ec0ee07203701980c805002781180840220090028009920c605782a412c087b805b82c015e0a90520220051b00d5066832418c0880246483081440920450226300d504a82140f205801a8080032008d005802b414009d0470222f80fc04001f40e806c02a8134079aa0c905a8290118088042de01f008003f81e40d005801b8067b81820bb05802bc15a08e0175a026810807402200f004801a00a0035301fa0e106e81b00a004d0220033f41d80b505802b415208c0165581ac07302c015c0aa04601b805bf41c20dd05d027812408aa603300d805c028013408802d8a04302100172e08400c005ff010c08403e7f021810807ef505a81e40eb0106082040f3fa0ed036d1c0e406a03301900840229e81c80d406603201080452b03901a80cc064021008a4e07203501980c80420115001800b404001d008403c01c00c00480154b02d00e803c01c009002a8e05a01d00780380120055ec084022009002800c004af810804401200500180095d021008802400a0030012b2042011004801400600252c084022009002800c004,0x18ca180c17a9174516d2167c161915a81545151314ad143c13e6134212ec125511be117510f7109410310fe50f4e0f050eae0e160d8c0cf50c9f0bb90b700b0d0ab70a6e09f0099a092908d3086207ff0783071206af063e05e805840555052604f704c804990469044703f00399034202eb0261020a01b3015c010500ae00570000) else (0x7c039816e0ae054029c10c078014fc03981ac0ce063830810c078fd070830416e0b00568102d010807402201080780320120050018009f00ec068032818808c03c0133841be0d706082f416a0920454041ae0c105e82e016e0b5053025406df00b705381e0052027bc03f01f00d806b02e014008804282000fe0790340154068018fc06c028011008503e015006c018d806a03041400880428150068018d806082d414009904402140312805401a007003701800a400fb00d706082e0140099044021406c03400c6ee2c9830814409c02d010804401ed806b83041100360118063541920a4046022010a03400c5f01f808003f81f40e80710358173841ae0c9060822006c018005df01f80e106f03601a00a004001f40f407403601800abc20d7064830411004301b0063841ae0c9060822006c018009dc41fc0fc07083601ae0d506803381500a004001fc0fa07703a01c80e206803301900c005c028013c08c03801780a4009f80e106b832418208803e00d80312805401a0070030014808f841ae0d4064830411005401b0062e20fe07c030415009304301fc0fa07903881a006c02900cde01f008003e81e40d005501c0067f41c20d806b83401820be058024811406002053828c0d706703240dc06602f01580a004f024010801c006a3035c19206602b012008e0420035381c20d806b834019c0c105b01fc0f8071030014008c0360077c03c01c20d706a83241820a8046022010a07c0340180090034012e9f06d016b26188cb7c59305d027813801e9c03e81700a0030016808003a0140070030011b40bd05582781380920457083741aa0c105f82bc12408afe07803bc1d40e606701fc0e3ec0e106d83601ae0d005002580c0056fe07c03c01c00c203401800a00480205c41cc07603901b80d4068032015c09e042013008802400a0030012500a803400c005a0290130016500f005702a010007f03881a007003701780a6e208602300bc052016003eb83241700a004c822010e018d706482bc152099043eb832416e0a6047022010fd60e005f02c015e0a6047018005d5606b032415e0a904381d80bc05802b8148033bb81840a204f027012408a043010804401e009002800d740b605a02cc14409201b80d7ac1a00cf06302c015e0a6047013805d7007802000fe071034014005f1804c016007001900b0052f00f804001fc0f206802b80e0033ae0c905b82bc152087b8814006002000c8038018005fa05301f00f607202d010807402e014009c04401200500180097a07d01f00f60720338168075cc0e406b83541a60d006783181840af051025c11c04eb883f81ae0cf05b026010007f03b01b80c0056027010807c03801b808803c01900b0048014006d7063029813e088043801b25174417401d,0x1f7f1f0f1eac1e561dcd1d6a1d071c891c401b741b041a941a3119cd194318d0187a181717a617431691162e15cb144913d913821312125311e2114b108c101b0f4f0e770e520dec0d550cff0c9c0c390bbc0b3f0a660a02096a091308b00867081107a10709065505f20575051104ba04490400039c02d1026d01bc008800320000))) else (if page < 30 then (if page < 29 then (0x70836c1b00d5068033c140060b8839814807603901b80d4068032015c084034014009804a022009002800964812408a043015c032017009002ac90248114086009002800d7807c03581a80a804001fc0fa07903400a2f00f806b02d013008003f81e40d003801a5c41f80f807803841b00d6064830415008804281fc0f20710340140090028bc03e017208003e81e40ec06801adc41980c403881b00c805c02d01500a004d024010807402d011007803201200700280094e07083701b00d706a834019c0c706202c014008804281b80c0054028013c08d2c05601c40d804d01e00b40497807c02d813008003f81e40e806802a80e29c0d406702b80fe07102f01500a0046a7033815c0a803f81c40bc05002300a2980dd06601c40aa050026811005bf80f807203501780b805a829012807401a6702fc14e08f045021b841ba0d403e81740a94c06a03300d805c02a014008802dbe03f01f00c9062830416e0b5054029010a08003c81c40aa0340145e01f008003f81e40e806801b80d6f00f804001e40d005501a8066580bd05601c409a03501800b404971053821808c03700c803800f4e067023c0dc05e028013c08d7807c02000f207603a01a00332e07e83c01c20d7064830416008a03f81c00c0040014de01f008003f81e40d00570148066f00f804001f40f207603400d40537807e03e01c20d906482000fe07903400a7c01b00c105a82801100850380062f00f804001f40f206802a80a4033e00d806b830416e08803800623009802c015c03e01900a002381164c1840a204e016808402200f6ee2c985381a00ce06102d41600a2050025411008503f81b80a004f02301080457807e03e01ac0d404c02000fe0790340062f00fc07c03581a808003f81e40d00580148066f00f804001fc0f2074034015c0abf80f806d035c1840c105c02d412408a043021006c034da05d027812408d0450217941b00d006482a41100850244b81fa0e106c03401820b004902280e206002b0150080029b8821809e04601b80a4032007be03f01ba08003e81d00e204d01e6c03401920c405482501180880428120053c20db06c035c1aa0d005001832615f42f80fc05d028813c09c04001fc0fa06c02e0140078030016808803c01900a0038011b40bd05982781380920456d03381820bf04e024811e08a0436702fc15c08f045021801df00f006c035c1a00c905402941100850340123f41c20da06c035c1a00c105802bc1380920450180081f80f807803701a00c905a82b012808804281e00d800dbe05c41f80ac04001fc0fa06c02b815408403c01c80c005e02d014809c04401900900280097c07e03e01a80c905e02e014809404402140fe0780388198068006b882b00fe06c02d015c08403c01c80c005e02d014809c04401900900280096808402f01680ac04401e00e00480140060025f01f808003f81f40d805b02a80f2d015c08403a0110070032017009002800c004bf05e02c015e0ad052023c11802cfe07d03d81a80cc064021008802400a0030013e01ea0f006c03401920c405402200d0048ab03580fe05802b814808c016,0x236723042211219e214520ba202f1f3c1ecb1db11cb11c4d1bc21b441ac61a5519cb1982193918c817ef177e171a16a9164515e1157d14cb145a13e9135e12ee127d121a11b6114310410fb60f1e0ead0dfc0da60d430c840c200baf0b250ac20999094308d3087d07e607350684055d0484039102fb028a01f4018400ee00640000) else (0x2e20b805802a414c088042013408803500c8017f81be0da06b023c10e05e9602b00e206c01e00d405a0290066301c80d40660320138090047021008800d820be05c02c015e0ad053028011c08d02000baf817a0b005782b414c08e04680bb601820b605a828011005401b00629c0c9063826010e07f037015c0a002f00c6c02e01680a0044021c06c03400c7e03901a80cc062830810807ca6035419807503881540a004d02200b7901a80c8057027811c084022009002800c004bf03f81c20d806a834014008003f81f40ec07503001740ae02fa703380fe06e02b814009e046017fb030417c0b805b82d41600a60528280080036fe078039819c0be05802bc14c08e03f81c405d2e094032014e08703f81c40d004f02400e006e02900ccb815c07f038813c06e02f0135802bc1540a604701fc07e0370174a01e00c805702a010007f034012007003794032016e0a704381c40d004801c0067841aa0c105a8274119ba0c5056027011a08a0420033f01a80a803c81d4051f80f004081fc0f3f00f0074839016e0a704381a3741a00b0050027411c088fe07c03981bc0d806b831816c09603b015b841b60d806b834018c0a004b01800ad4c07083781b00d706a83401980c606282c014008804381b00c00560280134089ec0e106d83601ae0d006302800c0056bc03f81f00c105c82000fc06802c015c0aa019ddc59306102e814409e04e0108045fc0e106c034018207e03c81d40c0035bc03e010007903a01a00ae038da06082e016e0b5058028013c09c0490228081fc0d806082d414008804281f8031b40bf05982781380920457083681b00d7068030417a0b90568248114060f80610218108078e106a82f016a0a004e8233901a80cc04201680a404a022009002800d780b505802b415408c0160096fc0fe07e83841b00d706a83201820b003f81e40e20600240102e209e02f00f803e01900b003a880d504281900a8048022810a5c0c806082fc16e0a905381c409e048bc03e01c20d906402000fe07d03401200537807c03841b20d706402000fa06802400a65c0c805b82a414e071027812007d2c06402b00d804d02400f006a030014d3819c07f03e81ec0ee07203701980c8050027810804e0220090028009b00d7064030416e0880240062580c8062029012808804281f40e204801a80a72016e0a702400a404f7107e03841b00d706a83401900c105c029010a07f03c81d40e206002a0140090034018009c032008bc03e017207f03e81e40ec06801ade01f007f03e81e40d005702afe83841aa0d006483041400608c02600ae05501b80d40331804c01600ae03701a8064029fa0e106c03401820b805802481140600205e01f00d606a026010007f03c81a006b7807c02000fe079034015c0aa035,0x1f861eee1e981e271d9d1d061c961c261b9b1b2b1ac81a4a19b418e8187717e017491697163315c3153814ba1471140e13c51389132612d0124611c910c9104c0fb40f410ec40e600dc90d590d030c6c0c300bda0b510aee0a2209be095a08dc085107c6075506d705f1058e04f604ad036c02fb0297023401dd017900ef00710000)) else (if page < 31 then (0x5f01f80f007203301820b0052023010007403801b00aa02c9a03c01b00c105c028011008503e81e40e807001680a4031f009804001e40d005701b8080032008b803c01c20d106403041700b004001fc0e20680280120081b80d0066832819208c0428133b01820b505802b414808c0165c01f80f006802c014008804282000fe071034014005b7c07e03c01c20d5068023010a08003c81c00b8035016fc03c01b00d5068032416a08c04281a00917c07e02000fa079036017006a02dee070835c19e0c9047013b601aa0c805c028010c04800c5e01f008003f81f40f206801b80d7e01e00d8068032416a0a504402140d0048b803c010007d03881a00a002dd806a03401980c9063030811008402a81340917807c01f40f207103401540700199403f815007e03901a80d006601c00c005a0190037f03e01920c706082e010e07e03881bc0ae036bc03e00fa07903b01c40d005802ade01f008003c81a00ae03700ce301c80d406402b012008e04201b80bc04e02200363019809c04802381080440120050018009fc0fa07b02d010804401e00e00480140060027c03601a80d0066031818408804201e00917807c03841b20c906082e410007f03c81a2f00f805c82000fe079034015406f2c06402b00e204d02400f006a03001680a7f81e00d706382f81600af053021c0fe0710177b03901980c804b021008802400a0030013841b00d7068030417c0b0057024811407c030010005d7807c02000f207603401540717807c02e410007903b01a00aa035e106c034018209803e01800a8018e106c03581a00c103e01800ac054e106c03401820b603e01800a8036f807803601a00c906082e411c087034015809003600c6b832414c08e04380d8031ac0c105c815806c018f807803601a00c9054023810e06802b012006c028f807803601a00c906302dc14e08804381a0091920b4053023810e05601b00d30417203601a0062f00f805c82000fe079034015c033ae0c90330158090047021008802400a00300129c0d7067033019207203701980c805e02b014009e048011003800c004be03f010007f03e81b00aa04201e00e804401e00e00480140060024b01f00c105e82d40fa07803901c40cc02f0148094018006b883f81f00c105f82dc13c09803f81f40f007203881b80d006602f01600aa02900b001ae209e02f00f805e01f00c805ae209803e81c80e206a03401980b405802a81080740290110078032016009002800d1804c01600aa01d00c80580117103e81c80e206a03401980b405502100e805202200f007002400a0036ee2b483081740a204f0270124042011004a3009802c015406a02900c805af00f803c81d80d005501a8066e20fe07c03901be0ae05302780fe07d03c01d00e407103701b00d006602f014009e04401f00d803801900b003000dfc0f8074835817c0b805b829812c07f02b80dbe01e00e9072032418c0af04b021c0d17104f01fc0b404f0268108074037011006402400d005001b5c14c096047022010e0470037b03841bc0d806b83541a00c606282800c0056ddc59306102880b404201d008803c01200500180093a05a02100e804401e009002800c004,0x241b235c229d2220216120fe209b1fe91f371ead1e3c1de61d831d121c881c241b8d1b1c1a7719e0196f190b186717dd174716bd163215c11536149f1416136513011290122011b01140108f10390ff00f4c0eb50e520e160da50d0e0c280b4f0a9009760912080507a106bb062e05ca056603f1035a02dd021e01bb0124007d0000) else (if page < 32 then (0x46013005802a80e003a01900459204902281080120050012f20c6057826011a08703401600ae05501c00c005a02900c80163009802c015c07001f00c8022f812c07e02b010007f03e81d00d806602100f006002d014808803c01c00900300153607802d80fe076038015c07002f0148066f80fc04001fc0fa074036015408403a016808803c01c009002800c004bf03f810007f03e81d80dc03b017df01f808003f81f40e806c02e010805a02200f007002400a0030013f81f40f604201d008803c01c009002800c0049403c015007903901c00d406801800bc05a02900cde40fa0550168074033f00b605401fc0f006802b80e005e019b605401fc0ec06802b80e006e02f01480640110007e83b01be0dc05f82f013809204501f2000da06082f01600af050027012408a0207e83b01c20c9047813809802efd07603841920ae046021809802efc06b03300e206d02b6803241600a8050023810c071018e803241600ad050023810bf80cc05401c40da031f006c03501a00cc06303081080700247803841b00d006082e41600a404781f40e006d0300136d815009704381fc0ec06801c00dc05e02900cf8035016809c04a82100e15c0a803f81b80d003801b80c005e0290070022d015007d03a01a00aa03801a80c005a02900c8023a41ce0c604b02381100870035502980fa06a03300f807b03a01a80cc06402e01600aa050026811008403a0110033f01e00ed07483701a00cd06202b011806c0267083601a00c105e82e415a09204782280c1f80f006c03401980c905e02c015a0a404402140d80480167f03f41e00e106c03081820b9058021810007f03c81c00c005002781200817e07f037c10007f03b013c06e02fa703380fe05e028013c08c02ff805b02a010007f03c81a00a004f01c00dc06002f01480640190007e83841b60d806b8183b81b00d0067833419208e046822010e04e0247e0338198071036813b841be0cf05d027012408ab803c00fe071034014009a030016e802c015a0a0047022010bd80bc05802b411602cd006683241600a00470217f41c20d80680334182060e106f81fc0be056fe07e83841be0d806803381820b0049023c10c06002f0103f81e00e906702f81600af05302380fe04f0175f81fc08003f81d80bc04f01b80be580ac03901b00d406602100f005a029011004801800a0035f82ac0fe07c03c01b00c906082e014c0a004b023810e08003f81c2ac0d604b821c0f207602f015c08c019fe078037c1b40c9053027812c08e04381fc0e1e00d805c028012c0880380063901580a8052821c05a029f007203501980c506102100e1f80f804081fc0e3f00f006c03401920ad05282140d0048aa03500f207402e015408803500cf8032418e070027811e9c0ce03f814009e04a023003a680b403c81d00aa03c01a80900339c0c105e02e01600ad052028011e08c045021808002c,0x20d3206f20161f4a1ee61dd91d4e1c681bf71b1e1a8819e31999191c188517fa176f170c169c165315e3158d154414c71416137f1329129211ee118b107e0fe70f5d0e9f0dad0d3c0cd80c0d0bb60b1f0ad60a800a0f09b90970091a08c4088807ca073306c20603052a04ac041503b2035c02f902bd024001cf0186012200b10000) else (0x14c09603f81fa0f807083701b00d506803241800b805802a411007c03b01d40e206002b81500a004802000d806803001680a29c0c9063830010e07f037015c0a0040017d3819c0c003f81b80ae050023010005ffc0e106e03601ae0c906002e016a0a904402100c005702000dae00fd07803841aa0c004402000fe068030014009004001800b7f81f00f006102e016006803001580a8050024010006002d00cdc01fa0f0070835c1920c004001fc0e2068028010006002e016df81fc0f007483841be0c0058029811c08003b01580800370175f81fc0f007483381800b0057829811c08003f81d80e205e02000dc05d6f81fc0f807803841b80c0058022010a06803001580a8050024010006002e01680a4033fc0f807803701b00d706803001600a804401a00a804802000e006002e01680a4011fc0c005f82d815609e03f80dfe01e00dc06c035c1a00c0054022010a07f034015009004001c00c005a0290045bc06e027812408a04201f00c005d02d0150084022009002800c004b883f41c20d706103001600a904281fc0dc06002a014009004001800bc05a019c985bd061030014405a021010004401da704a01fa0e106002a011007f03701a00c005602a014009004001c00c005e02d01480229c0e106f83380fe06e02b014009e0460077f03e01e00c205c02c00fa068030014009004001800b4033fc0f606b83241800b805a82b8152088042010006dfc0c005f82dc16a0b305702780fe02fa704b819c0ae03f81dc0e2050027811805e026a703601ae0d0067032418808803f81780a004f02400bedf03f81f80f807803841aa0c005482200fa06803001580a004802000c005e02d00cfc03c01b00d706803001700b705a82c015e0880340120080028bc05301fa0f806c035c1aa0d006002a411c08804202000fe07d03601a00a004d024010003200cf407083701ae0d506483101400880300150091fc0fd07c03c01c20d506002200fa06803001580a004802000c005e02d0148023b01b80d5068032418008c0260102e20fe07e83841be0d5060022010007d03c81b80d806802b014009004001780b6fc0fe05f82dc15e08003f81d80dc05e9602b00fa06c01800b404801dbe053829810007e03841800a004401fc0fa07903881800ac054028012008002da7033818e0c003f81780ae05002000bff81f80f807803841800b004401f40d006002a014009004001800b4052019a604a02300f807803601ae0d006002bc150098047023011007d03401500a004802000c005a02901000669c0e106f83380fe056028013c08c02fd806a83401920c6044012008bfc0f807803081820b003401800a00480207f03841b00d006081f80e206d03000b6500fe06082e40fc06801c00c005e02d0148067541920ad0548250110085dc05e02d414009d042eb83241840b805b82c015e0ad054828812408a0147803841be0db038013aac0d603b01780b0057027806400f28056829410a06801c00c0052008bc81fc0ae02f00f80671015a0a904a0230110085c105e02e01600a003f810007e02f,0x22dd214e20c320451f7a1eae1de31d171c4b1b651a49193d18da17db170016001580146613db131d127911fc116410b20fa30ed80da40d0d0c0e0b9e0a9e0a2009bc08bc083e074c05fe0580051d04930416037e032802df023b01f20181011000c600700000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2098 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10269 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000001000000000006100000211210201010102000000010010620001009101010051210000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10270 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10270 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10270 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10270 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10270 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10270 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10270 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10270 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10270 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10270 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10270 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10270 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10270 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10270 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10270 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10270 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10270 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10270 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10270 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10270 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10270 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10270 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10270 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10270 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10270 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10270 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10270 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10270 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10270 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10270 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10270 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10270 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 50, refAt (2048+i.val)<10270 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2098) : refAt i<10270 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10270, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2098) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10270, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2098
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23849c80b3c1c66026d012e809cc1caa0d9101448074c1a7e0cef00b6807fc00460a1505ea80cf40a8b054502908148c0c6e0ab902a88107414460437060ac121414b90545860a8151415aa06368011c094c031e002305a3c05940256016680c7c063c032201628350c0964049a031700fd8259c20120315005a827541b590665845b8199403f6017384b3805ea028f08b302cf816b4118608bd0433808b41102025901268095404a60247018b82304154207a7040181ea40ec208b1040081d7c0b9e05c702f9822d4042e095b00b28058c034201910332805cc0046014704de804d41a020d0900da807dc029e052b031b82ae40aa2041d0511810dc090a0d2880dac0c54061e09bb00868053c05d2052b034482ae2028f014700fe807dc036a0f5304a38257c005a00b1005a82664021a068d84eb82ee2028f031507fd807020047025900b9833bc1c020021000b8008c15e20ce904e28051c12d20b4680b9c07ec02e601c48332c1e9c1162080103af822dc03f60ee500a0840241dd1053786d7822cc15420761040181ea41a7e0537028f4154e1102082f01c6824e40496025303d3822c41002075f0276827c409c20c410217822d40942021704ad8027c013a016704eb839f20a6f0daf03b0822cc100607a9069f823041272103b0461822f410ce022d04ee822fc063e02cf0719809b404ba0273072a822041eae0899012c80954062e028900e98200411620caf063e824c418de0cbf055081e9c0ebe0511033281a3409f20cef0820814dc116a0a1501a28150c0c360547055c8301c083a06a1021b414de063e021704ad805b403fe02cf0719809cc0c060a2b0519829cc14ee0e7b02a9814840a6e105785aa8297417db048503564154e0aa60545030d818da02db02cf0719809b404ba0259012980c5c051201d3018a8071417da01bd00c7805b41ff7001707a2439ee059e0e3301368097404b2025301448074c20ae01fd073d8059402c6019107008005c1ff60af0873dc0784031e0b91073d8380220af01c505f68063c02c5104180fd8259c2012031507a280602207708c3045e8219c045a08bf018f80b3c1c66026d012e8096404aa025301448074c11660aa103d3822c41002075f02e78171c0bb608b5010b8256c02ca0d2f008f806440a3e06650346813e417da0cef0700807ec03fe001702fe82bc414560ffb84e28051c168f063702a941a36116e01fb08104199611660d69027f8417a089308bf00e9822cc154208bd018f81e9c0f52076103af803c41c92094f015e80b3c1b2a0bcd012082bbc10ce0d19010b808bc116e08b507ef8171c068a0b4b027b815440aaa05e50224817dc0b5a0a4305fb83fe41ffe0ffb0299c2e441ff9044985508147c0a360abf029983c2c1486001b060f40d1609c201a5850a814f200d71017045f8416403a6103f0460836bc11660aa103b08200c0f520d3f0461822f4063e07a70458820040ebe08bb02cf80694068a0ec3018b80b3c04aa006b069a83954105e08990440840cc10ce022d022482d2c16ee103d049d82d1c16d604fd01b480f4c1b42028d0332818440a3e0b6901c8828ac12d20e4d055c822dc0c06025d04e283e8c062a030f00bd826ec0d1a010d0174834241dd7095304a58001c024f01270671411260ec208b3040181ea41a7e0aa1045e822fc063e01d3045d83b0c059e0d35044c8167c1caa08810819820bc04a60345049c83d94079a03d3030580ea41dd6051f0276827c409c209ed045a8085c12b6016300f0811241c9a028d05cc8106c088e059102ee8178c14ba0a77081cc127c0709044981398063c0866041d02248111c0b22059302ee815821dd7086701168093404aa02cf045d8167c154208bf018f81e9c1162080103af813fc09ea08b704b3830641f720f85005a80434022a01f907d180c2c13ae06030726833bc12fa025d013682ee415e20957077543b0e117a0d95082b401ae117e00f10459822ec0b3e01d305508230c117a031f0167834d41caa02b3044c82204051a006b05a5813f406d2051f028d81644157e0ecd02f183c2c1c5f04510227840ec10cd03d5808b812f200d708bf00e9803c4117a031f016780acc050e028d01588097404e60e550440834d404a6024704a780d14116608bb02cf82a840f52076107b2801ac0a3e04ed04f881384085e08b5024f81214042e095b00b18067c180a0603076182bca00d70899012680954048e08bb045981ea40ec204ff027a822dc04560f7707178144407aa03a10035840e410cd0e2f827a813fc0b3e0aa1028c80f041c4a060307d1817740bc6058700bc8114412d2041b07178290a1c4b094f0550828cc180a000f071243dde116e0939012480954129e08bb02cf82a840f4e08b1040081d7c00f20077082083ab417ba096707dc83e141f46014100a58180c116a0a3307bb4410604aa024704b08250c02f20c1f07d18180a17bb07a70458820040ebe0cf905ee40d16116608bb02cf822fc03a60aa1045e80c7c0f4e08b1040081d7c0b9e05c702ed822d4042e095b05e68091c059e0253012a809341a6a0e5500b18059411320881008e8047c0236051f06b4813ec09fa04ff045b82d2c0456014107b280d14105e103301e98219c0752096707dc802c41f46030b02fe8393419de097d012e82bc41dd70947067440d1603a600f104a780ac40566025d00d080a1c180a0af102fe82584208101a58459822ec0b3e08bf00e982a84118608bd018f8170420b6024701678094c1a6a0e55044c822040c9e01a50417840cc068a0b4b081e813f4051a051f06a08393409d20eeb045a415b6042e0d2681a2c167c15420f6f01a2828cc0c0501a5845f83954110201d3069a82264116608bb02cf82a8401e2094f015880acc034a028d06028180c068a0b4b027e80da40a3e056d02c940d1609ce0345028f815f60b02057c882cc405c207e08c106d7822cc15420761040181ea41a7e08c3045e822fc063e08b902d38170420b20289082d80b3c04a6024b06c8839241eae0e4d00768418c105d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc7d0498831bc197e103f046081124105e028900e981e9c0ebe093901c680f3407a60611030580e840752086701168154c0a6e059f028a8051c0d420023045b815141169002383af82004116207a70461822f4117e031f00e980a24059e0e33012e809b412720867011681a8404e60e55044083d5c11320259012a8094c062e08c1045982a84100607a903b08085c12b6066500118151402da01ff00fe807dc188209bd009a83404168e01b500a7814a40a560637055c81544083a0a23021b836b6093e0a5c8620c09341ea6094704af802c4016a0ce900868021413320bb882a2c06d415420d3f050a82f54067a0faf02a2406d608360485021b405b6031e01c1000b834041a120f5304de806d4168d) (ReplayFast.packedGroup 0 0x470d3f0400822c4195e))))
def a0 : List (Nat × Nat) := [(17,0xb883f81f00f407803841920c206002e016e0b5058028812408a04282000fe07903a81c80e206803201800ae055028012008003901a00c005a019), (53,0x3f81f00f006102e016006803001580a004802000c005a019), (147,0x17106282100aa02400a0030010005), (185,0xa703380dc05e028013c09402f), (199,0x14c06601d40d8055029814009a00c), (210,0x3b01b80d0066831010a04c), (218,0x7e83d01760b805b82d4148034), (418,0x3b01b80d0066832410a04c), (490,0x7f030017e0ba05702780fe02f), (548,0x16f81fa0f807803841800b004401fc0d005702a814009004001800b4052019), (665,0x16f813c09c049022810801e00e0048014004), (694,0xa603300e205c028013408802d), (702,0xf406f83701b00d706a831c188094), (818,0x2ac14e06b033818007f03b01c80dc06402c015c0a004d02000bc032004), (838,0x7203301900b404b02100e805602200f007002400a), (848,0xb883f81cc0d605702000fe07603901b80d006402c015c09e04201800bc04c02200c8048014004), (1518,0x600198080036017009c00c004), (1526,0x7e83e81e80ec06e02ec16a07c), (1546,0x7e836817a0b504f027012408a), (1750,0x7e836817a0ba05a827812408a), (1810,0x4601c20d806483101520a104402140b005502400e0052019), (1815,0xfe07b03001700b705a82b814c09e04b01fc080036), (1889,0x2e00fd07803841ae0c906002000fe068028010006002d), (1909,0xb883141080550168090032005), (1979,0x171070837019c0c906002a010a07f03901b80d006603001600ac050023010007003601800b4052019), (2076,0x7e837016a0a004e825011801c), (2091,0x7e83d01d80e607203701b40cb06102d414409e04e024811407c), (2092,0x3f81f00f006102e016006803001500a004802000c005a019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b3045d8167c117e00f505508230c117a094f01e58413c045a10428035c22e404a608b3045d8167c169604fd06a0822f4116a021705508147c09d2095b00b1817140a3602cf018b8230c117e031f0035820bc077e011904338363c143a0899081880a2c20aa06c1060340466116608bb02cf82d2c09fa0d41045a8256c117a021705508147c09d2025301678230c117e031f0116840d420621029051583b1200d708b3045d8167c117e00f505508253c0796006b0827402b604aa1017045c822cc1b5e08bb02cf822fc004600f504008200c11620caf063e824c418de0cbf055081d840f520d3f0461822f417ce04e7028f835a409f604ff045b808ac015a0867008c823040b820e6d0828828ac14660a73053b829e4105e0f6f023b80efc1dc2043f022080e3e096a01e1852e806460bba012782ad8165202330867045e8230c116608bb02cf822e409ce0d69045b808ac1542051f027f813ec17ce0255045f803d40f520761008c820bc078a03bf0093817041cda0a2b0519829cc14ee0a79077083dbc08ee04b5052e83ed40d3e0d7c8093c22f4042608c30459822ec0b3e08b90273835a4116e022b05508147c09fe093901278095404a602cf0180822fc01ea031f03d3822c41002075f03608408c14660f6f05ec82204001a0e8f0135803f405060287006380bec00860d46808cc22e4203e05c10828402b6202e08bd0461822cc0ec2080303d4834fc1b5e08bb02cf822e409ce0d69045b808ac117e0023007a82a84015a08c102e08411c105e094f0825402b6202e08bd0461822cc0ec2080303d4834fc1b5e08bb02cf822e409ce0d69045b808ac100208b10657831f412620c6f065f801ac105e1047081a401ae1172094f08168407a0047101704008200c11620caf063e824c418de0cbf06d7822cc1542076103d4834fc118608bd045f80c7c207e08c1082c801ac0892082f001183654179a024105778219c1a3202170117822dc144a08b502e380d141696093b01d1813dc0822041505b48154414d20a9102ef8297414ee0bf68011c405c1b5e08c303b0822cc100607a9069f8200411620caf063e824c418de0cbf081f8230420b2006b0224820bc117e02890550822f4063e02cf012c83d5c1caa0e3304408097404da002305a582ddc12760b6b01e980f3c1652038f01c88049c0b5a059f028a802b410ce0a1d06a280464045602270111808bc116e0d1702a8804e403fe0f96808cc2d2c113208b304338351406c2001b050e82ddc04e6025901258091c062e08c301448074c11820aa103b08200c0f520d3f045e80c7c03c2019105a5822641166086706a280d84143a0b77012e82304100208030458832bc18fa09310637832fc1186031f03d381ea40ec2075f008c402b6105e08bf046180c7c059e0e55044081d841166080303d4834fc1eae0b7701e980e44071e0b2901e782d2c16d6093b0719809b404ba0273044c8096404aa0247018b80a2403a608c10550808b409720a1f05b48006c06c200ad00c8c254c1296000700168338c12fa011d00c88290c116a01c1050c8171c03f601ff02ab814d40a4210568056c2d2c1132082f05bb81d841166080303d4834fc12760b6901b08230c045a0259018b82304100208b10657831f412620c6f065f80c7c0f4e075f066b8336c125a00ad0298824ec1a12001b01448074c062a030f07cb8154c038100ad8116809640496031701448074c063e00ad0250412e6113208c3045f80a2403a607a70458820040ebe08b700fd83b9412ce03150187804b402f60117008680454137609d3078682ee415e2001b00a3c26640006094b00164049e105e088103b0822cc100607a9069f82ddc07a6039101c782ca4079e0b4b05b5824ec04da025d013982304154208c303d3822c41002075f045e8051c024e04b901158089c044608b70578813dc1dd6051e825cc2d2c10ce0a1d049d82ddc04ba0899012c8092c048e0317046180a24118208010401822c4195e0c7d0498831bc197e0761045981ea41a7e08bd018f81e9c0ebe01e1027b82da40a3e036107758046619ae0cdb0496804641b2e0ab9025c814c603fa01f7065b832f4125e0c77063d832c419060c87064d8296c14a60dba825cc24ec1a12028900e980c54061e0d9d07cb81a241356018706c483d4a0233093b062a80d6404da025d01448074c063e01fb018a80c3c1b3a0f9704d5812e40326012d008c82bc41c7a020904ea825cc014101e184338230c116e0f9f00fd8409a024f08b303b08200c0f520d3f0460820bc1102014705bb82ca41696093b044c8096404960255012980c5c1186028900e982a8411620caf045e80c7c0f4e080103af808b420c2051f00938287c16d2036101ac83bac19ae0cff02a28336c125a01e1045a8171c015a058d00ff8180c0aae0a770290814c420ad058d849d83424051201d3018a80c3c1b3a0f9702a9c0434022a018707a9832dc137a0cbd0174824bc0d1e0d6e8056c24ec1a12022d00fd80c54061e0d9d039c80434022a00ad00c382efc05d209570104802820a8b089905a5820bc16ee093b04598230c117a031f0144808b41542025508308147c024e0b6901ac80d8400360a1f044082ca404b2024b012980c5c03a608c103d38200c0f5207610458820040ebe0cd7067f8342419b6092d00f0822d40942053700ff8177c062a030f07cb80704021a011507a98061c177e09bd0174826240d1e0a5c829bc155c0aa20523031b4128612760cf9012c80a2403f606a107cb804b400d101e1810b8256c023e00a1004e8020c0942010904c48260403c20cb700b1832f41a82092f05c2831dc086a016d820d8328a024f0b4b049d80954062e08c303d3822c41002075f045b807ec1dca0967018a80c3c025a017b008680454137609d305dc82bc412ae000304a58049a028f0b7705a5822641542105d06c7836840bb6103d0515816340bf90023882c8405c117e08c3045e80c7c00d602cf0719809b404ba0273072a822041eae089906c8836bc0ec208b3040181ea40045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ef02ad8157403e201f3052e82ae4131a048504e280f7c021200a5804580292094308bf046182264051608b5049d8094c062e08bb018f81e9c1162080103af808b4021e030f07d183b141d92097d01b5833a412ce096306c2822da08830b4b049d822c4195e07a7040181ea40ec2080103af834142092104500f740f2e1296004100028338a0233) (ReplayFast.packedGroup 1 0x3e308810327811a408b2089901458128410ce0a1d06a28415406d60ec504be829dc005e034904c9824f40af2))))
def a1 : List (Nat × Nat) := [(17,0x1fc0f807803081700b003401800a004802000c005a019), (53,0xb7c17107f03e01e00e106002e416008804201f40d006002b01500a004802000c005a019), (82,0x25812a05501b00d403c01d00c005c02d012008801800a), (86,0x17107f03e01e00c205802140d006002b01500a004802000c005a019), (140,0xa704a01fc0fd07c03c01d20e106e03001720b004401a00c005602a014009004001800b4052019), (147,0x7b03781b60d806b835412c056), (163,0x8c02600b005500e806402c005), (182,0xc9862305b82d416603a), (200,0x7b03841b60d806b835412c056), (240,0x7b03841b00d706a82e813c09c04b0248114056), (248,0x5f82e214c09604601fc0fd07c03c01d20e607203841b80d806b83541a00cc064831818a0c206002e41600a9053028813c092045022010e08003f81f00f207103601800ba05a02b01500a004d022010007003401800b40440190060028010005), (455,0x1ec0e106c035c1aa0bf05b82bc13c09c04b0248114056), (485,0xb882100880350168064018005), (544,0x6e030818009e04201f00c005d02d0150080004), (604,0xbf05382300fe07c03a41ac0ce06002e014c09804001c80dc06402b81540a004001b00bc032006), (667,0x7f03c01cc0de068033c19a0c605702380dc04e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84d04008200c11620caf063e824c418de0cbf0461822f4063e07a703d481d840ebe0fa3010080fac118205c10603810f40af6069b0234c1a7407dd043d82ad8157414ba0d71055c40fae049e024701f58165406da043d00178251c19aa0cfd066d82e4413060b5b01e0c02fc0195038f844c822dc049a02550123822ec0b3e0761040181ea41a7e038f07dc83e8c0402030b01f480f0407a6100d01d4c0ea4183103c1844c822ec0f52076104a780f04005e0bdb02ca81144089e055b075a40e3e113202490123822ec0b3e07a903b08219c085a094f001782f6c0892007901d080e3c089d044984a182f72085b080303d481d84201a082e81f5c156c0ace0a5d060382f8c0d4606c081f4c22640492024703d3822c41002075f041782be4129e0cf5001782f6c003d0375845c82134100607a903b0809ac04ea08c106be8170414ba057b05f1815740c460b708020c067c14860fa307274008e1b5e1017045982a840ec2080303d4834fc118608bd045f80c7c004607df053c816b4066e004100d883654179a0241057783d8c042e021b0117822dc118208b507ef8171c068a0a4307d982d2a036308bf00e58230c051208b303ef816b414f20aa1018f81ea40ec20317016783a341c6602b30460809c404e60881023580df406f60333019782d2c1ab209fd04fd827d406aa0899028f8290c01c6095d041780f4c1652042d01948171c0a7606030356807fc168a0aaf03448297410ce00ad854b810620083101703b0822cc100607a9069f8230c117a08bf018f836bc117200ad080b836bc11660761040181ea41a7e0023019b822e4118608bd045f80c7c154207df053c816b4033e006b00d882d2c03fe028903d3822c40ebe031701678094c04a2025501248092c07d60553044c8039c056e058d023482204089202750460817040c9e051b028f83504077e04e9045a8085c12b6016700b1826cc0d120867050e835141486037501aa815e408820aab0020817bc07d2054f8117815d207d3031501878274c02160113008881064082203e902a781524013a014f007d834320d13022d06134193e118608bd0280813dc13fe09f90810822dc10ce022b058683b820b1b08bf044c8039c169608b303ef816b4154208c30417811e406a60b3104fe8348c13f609f501aa8146c0a3e0d73055f8219c0c2e0acb02bac1044209a041482a9c24ec118608bf014480c7c0f4e08b1040081d7c08b6046101ac8118c1102082f061b80adc00620b0304b68097c04de007d01da82da4116e022b00bd805e4062a03ed809683d1207d70253016782d2c117207df03b0822cc100607a9069f822fc063e037d01bd8356413fa09f501aa80ce406760331044c8146c0a3e0d41052182204157e04e902b8815d4116a095d019480fb41ece021700b38058c07d608c104d981ab408820aaf00208297419c6068703458253415720b6b0417406c60fbe05ad053c81ea413ba0335057d82cc4161608988035c22fc051208b303ef816b414f20aa1045e80c7c00d605e102c48163c07be08b7028d8147c06fe0b4b011582bbc157e03530167809541e1608810433803bc1dca01b1015940cde118608bd045f80c7c116608bb025080cdc1ec60ec3046040cde117208bb045981f7c0b5a0a790550822f4117e031f03d3822c41002075f0167809540492033705a5824ec1b4a04fd01ad8146c0a3e037f055f80d4c1e1608810433803bc04e20c61079f8395c14c60287044c8180c15ea0fa302f0820bc160608b702a2c2e9c0a6b0dc307dc40cde059e07df045e822fc063e0521019b8118408d20899044080a2c1e7d0337845e822fc063e02cf0290820bc01e60337044c814c605160f40819bc22f4117e031f016781484105e00f3049c8093c0492025503ef822cc0f4e08b1040081d7c08b60afb044080cdc13e20271079f830dc0062051f06b4835541cae02830143825b41292007d0063813fc116e09c107c282f7401ee00fb0578805241f72020105df414860fbe08bf01be80dec06ba0333044c822040a2b0271072b41286117608b303ef816b414f20aa10461822f4117e031f00cf83e8c0bc208b701ef82d2c09fa035b028d8147c06fe0abf02b583c2c0b260867014682b3415de0617018b82bd41f3a08988224c0c7c1ec602cf074740f7e0b5a0aa1019a8139c06df0b3100f9c161c0a3d019f8301817f40b8206c08035c1f7c1b4a0bc705a54008e202e08010401822c4195e0c7d0498831bc197e0daf045982a840ec207a9069f8230c117a08bf018f8008c00d60f29016783654179a0241057783d8c10ce0217010d808bc116e08c1045a83f7c1ed6105b02e380d1411720b4b0224813dc105e055101d1835140bca0411000d80de4087e036e8035c405c117e0023007a82004100608b10657831f412620c6f065f81d84116607a9069f8230c117a031f03d381d7c1b5e08bb02cf801ac03a601f1046083b0c059e02550124839541a6a02b301588220411320283014680a1c04e6026d022c8116c084e082f04a7801e400ee003300cf82d2c127604fd01b480ed417ba0ba7009b82da40b22101b045b4067e105e024904a7801dc00660037003c8094c048e08b300f982f7412860d9300148003c0342019f04ba82f5416de08b480f9c2774105e024904a7801dc00660037044c82204048e08b3045d8167c0f4e07a903b0822c41002075f011682be419aa0af105d38336c1b8601f302f0835a409ea059104f880db406ca043100148127c178501f3841780954116e0f7704b38171c1f0a0141045a407c61ec60119816783d7a00d7101703b0822cc100607a9069f8230c117a08bf018f836bc1172006b0056c3d8c20b608c08035c405c117208b306d7822ec0b3e08bf0011803d4100208030458832bc18fa09310637832fc1542076103d4834fc118608bd018f81d7c062e02470129809540492024b005682d2c127604fd028d8147c1a8204e50274822d4042e095b00b38058c136605c50035823040232082f01df8182c1b06044104a580f2c03e1) (ReplayFast.packedGroup 2 0x7a9069f8230c117a08bf018f81e9c1162080103af824e413ba0be702738284c1f16051f06b483dbc17b204fb027f822dc11020347019f80cd4045600ed0020825f414560a7301ba839341cae0283014680a1c1132038f0239838b4077603eb07dc805e410ce096d04b0825941f3e002f067a810fc003d03eb844c822fc1176088101ba803b41172))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xacd06368326c15720c7506438320c19620bf1020d82a541516088101f8809ac0c3a08c0800fc405c1172025501678091c11660daf045d8167c0046084d055081d841006) (ReplayFast.packedGroup 0 0x1c7c05ec18b6044f0660804fc15c6))))
def a2 : List (Nat × Nat) := [(15,0xb883f81f00f006102c010a06803001580a80500240100060019), (17,0x7f03e01e00c205801a00c0050024010006002d), (32,0x29c0fe07c03c01c20d806a834019c0c0058028011808804001fc0dc06002b014009e046), (53,0x7c03c01c20df06b835418008803f81a00ae0500240100060018), (86,0x7d82f81760b0057829811c02e), (140,0x17107c01f40f20710340154070019), (207,0x7f03e01e00e106f03601aa0d00600280100060), (216,0x5c41fc0f8070830016008803881a00c005702a8120080018), (248,0x7c03c010007d03c81c40d005502800e005a019), (249,0xdf06c035c1a00c9062025c110048), (411,0x3f81f00f0070830011006803001580a004802000c005a018), (439,0x70837c1b00d7068032418809904a0220090018), (442,0x1cc0e106c035c1880c206002c014809e04e02300f207502a010006a02c), (455,0xb4a14e07483901b40d706703081800be05c02dc1600ad053028813c09604601e40ea06e02f014009e04d0210100074036016008803c00e), (468,0x12e05b82b81520a7038813c07c02f), (480,0x26813205a02c80e807201e00e807003601a8088028012), (495,0x1c20df06b83541920990440214090018), (500,0xb88300150098034015808003801b00c005e02000f0064028004), (501,0x5c41fc0f807b03c01cc0e407083601880c206002e41680b0052027813809804a823010c072030017c0ac054027810006c02c0100064028004), (502,0x7b03901900ae04f025811c084022009002800c004), (534,0x35c1920c206002e016e0b005782b4080028), (548,0x600198080036017009c02e004), (564,0x10107e83d41d80b0056829011802c), (592,0x1fc0f807803841aa0c004401a00c00560240100060018), (650,0x17807c02000fe079034015406e035), (656,0x5e01f00d806b83001700a0044021410007f0340154080018), (664,0x17807c02000fe0790340154070037), (666,0x53828c0d706703240fe06602f01580a004f024010805e006), (674,0x29c0d706703240fe06602f01580a004f024010805e022009002800c004), (679,0xfe06002d81600af053027811c07f03881bc06e02e), (681,0x17e0bc05382500fe07c03241800b905b826411008703881a00bc057028010006002d), (698,0x7f03b81800b605802bc14c09e04701fc06e02e), (710,0x13607f03e01e00e106002e416c0b005402201080760340120080018), (807,0xbf05381fc0f0064831c1800b004382000ec05e02b8140080037), (836,0x17e07f02000fe076038817806e02f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x627081e8164c08a20b6d029f801dc15ce072f02b040c2e1652082e8155c405c118608bd045f80c7c059e001f00e9834d411320e550440822cc1b5e08bb02cf8008c109a0aa103b08200c0f520d3f050983e2c1ede05290539829dc0752030b028d8147c157e09f101f4803c4105e03d303058159c051a02ab02168177414ba0431820d8120c0871042d82c88111c18920b9905f481962061708bd045f80c7c109a02cf00e9834d4113208b3045d8167c15420f8b01d48284c09f6030b02b340ea6117e02cf072a8220403a60247007a8109c08b20f5f0158820bc1182027304a781274180a000f021840c2e117608b3027a813fc0b3e0aa107c58284c127208bd045f80c7c059e01d3069a82264048e0761040181ea41a7e05b101928003c061608670219810b4129e0c048185c22dc117e08bd018f80b3c1caa088100e9834d404aa0fb9010080c2c075105b1845f827c40a2203e9007880f34105d03e9845f83954110201d307af80ac411820273061f40ea614f2097d049c82264049a02470459822ec0b3e0aa1045e822fc064a000f01f4816c4206603a901e9416c603a600f1071240fa6105e00f101f44159e117e0e5504408074c109a0761040181ea41a7e0e4d015983d6404e600f50078810cc118201b5041780f3410ce049d05fa814ee1a5a0437030e814ce083a0ab88294c405c11660daf045d8167c15420f8b050982774118608bd045f80c7c059e01d3069a822641caa0881012a81d84100607a9069f8290c12d2016907d1817840bc608b70195808ac02f204ff028f827c408660f5f01588230404e60475824e811ce086204270217410ce01ea00f10216405a60c0605fd02ed81b02003f0249012a80c5c202e08b306d7822ec0b3e0023055081d84100607a9069f8230c117a08bf018f822e4003e0b4b049d813f40a36051f06a082afc116a0169053c80d6c033e0e23078583e8c0bc2038f0433822dc01ea0fb900b5807be11320175814581a2202d708bb045981e9c1162080103af8116c08c2088104178185c160609c30793405a6202e08b90459836bc154208bb02cf81d84100607a9069f8007c169604fd028f813a40a360abf06a08008c118608bf00f7828ac03ea08990145822fc0ec2080303d4834fc11760b4b0515807d4113200e5053b829cc1466097d027e824ec117202cf012380c5c0b3e084d0400822c4195e0c7d0498831bc197e0aa10461822f4063e07a703af8393402d60477023a834740712060b01df80c9c06d60169043380bbc20aa043f02ba818c402ea022f055c8361c138e0599057082b8c0186094b001780014001204038218815e409060c2880b4c226401ca0a330515822d411760b4b027e80944062e084d05508230c117a031f01168043c0d120313006c8036c1f4609d904db8018c135a0169045b83dac0aae0ad9031b8100c07e603f7010c812740c5d01698539825f4116a0b4b049d822e404a607a70458820040ebe09670784833a402d2094b00a082bc4041a026700b1808160b8a044080b5c0b3c117e08c3045e80c7c1c9a0761040181ea41a7e08bb05a5828ac03ea08990072829dc14e60a3304be822d409fa093b045c80c5c0b3e084d0400822c4195e0c7d0498831bc197e07a703af805ac10ce0f0b04fd80dac20aa02ef021f815d415960631030b82ae4138e0be902ae8166415c20ae300ba805dc045e00c280bbc091c12960eff0017822040012038902194030e19ae0d07066d80304132a020504c282e4201830cfd007280944048e031701898036401b609b704d68030404d600c306c58253c005d0175853b829cc12fa08b504008200c11620caf063e824c418de0cbf03d381ea40ec2075f00ba835ec03f2017700b48255412b205328235c2e4419b501698539825f4116a08b901298059c02d20ce901088171412960440821fc219c1132084d0461822f4116e0f9f0089812fc15120a9101f8810541596043d856a836ca05df08c3045e822fc063e0761040181ea41a7e08bb05a5807d411320317027e8219c1e1609fb082a822d4127608b902cf8213411620caf03d3820040ebe026f0177808ac07ab022f07b540bbe04a60317066e80c54061e09ab0089804440832041101eb80f6415960a5d065182ae40c2e098f02d98156c18ee0be90348834c4180e092f02d881b04197a0529065b8059c02d20cb3010c8264c1a5a0d7e8137c219c11861053045e405ae117e08990072822d41696093b045c8094404a60317045d8230c063e07a70458820040ebe022d008781a2406260fa304db8276405de09fb01b5835cc01b2082f05948018c1102026b013783bfc11820af102e08273c088209d300b540bbe0b220acd0764407d61d9a0da080f7c405c116608b903b08200c0f520d3f06d7822ec0b3e001f05a5813f41a8208b505508147c09d2051b055f824ec04aa0253018b8008c118608bd045f80c7c0f4e08b1040081d7c033e0e2307d181784116e022b01c780f5405160283014680a1c11320369076683c2c064e05930433825a40ac60fb900bd817ec1b860141009f81b0403ea0ba7068b8252c12aa020d06748058c132e099900f78342c05de010d018840f56117e00f5045e8230c117605e1045b808ac0bc60fa305a580c5c063e03150187826ac07aa0899023a83e74077e0867050e8415207ab08bd045b808ac169604fd049d809540ebe07a903b081e9c19ba0c690401834fc1162080101b483b341e160da10433825a4022a017b0660804fc18da0c9b0698831d4190e0c830658831ec17e20c770528824bc197a0cb70496832cc19b6099906c68335a071f08bb02f1813f4118608bf01c780a2c051a089901b483b341e16044f02288219c07770a8f01ea40e3e117a08c3045d81784116e022b02f183e8c09fa0255016780c5c117e031f072680c54061e09ab01c783e7410ce0f0b050e827ec20a9038f845e822dc045604fd042681d7c0f52076103d38337418d20803069f822c4100208bf044c80da41d9a0f0b06d08219c12d20a27008b80454071d) (ReplayFast.packedGroup 2 0x2b3041782304051a094f024e8113400ee0117025e82a441d55038f8461822f40ec208b3040181ea41a7e0aa1045d8167c169604fd028d822fc063e02cf00e9834d411320369028f82afc1e16086701168095403ea0969049d83b3416d208b707d1805ec144e0e55044080924109a038f045a83504061600f104a783904056608c10146812740b8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8c3045e822fc063e001f00e9839541a6a0881044c80aac1696093b027e80da40a36051f055f83b3403ea0f0b06c1828ac144e086700b483b1c071e00f50213811641ebe) (ReplayFast.packedGroup 0 0x7e1a7e))))
def a3 : List (Nat × Nat) := [(15,0x5e02e212807f03e01e00e106c035c1a00c906103001600ad051024811406803001580a004802000c0058019), (96,0x5c41fc0fa05b02c814c09804001fc0f207603a81c80dc05f02100f806e02e0110080032016009002800c004), (97,0x2df05c41fc0fa06f02d81640a604f0270130092045021010007f03c81d80ea07203701800be056027010806e02e0110080032016009002800c004), (180,0x3f81f00f007083781b00d00600280100060), (181,0x12807c03c01d20e406002e416e099034015809004702000e0060006), (186,0x17e07f02000fe079038817806e02f), (187,0xb883d01800b805902c015a0a905302601100840268110080038010006402c005), (247,0x5f81fc0c005b02000fe079038817808002f), (250,0x3e01e00e9072035c1920b7047022010e068), (258,0xe106a830818009e04201f00c005d02d0150080004), (311,0x5f81fc0f007483381800b0053023810007602f010006e02e), (375,0x17107f03e01e00e907203841980c9061030016009e04e026011c08c04201d80d006002f01580a8050022010005c02c), (389,0x6002e016a0ad0530220080028), (477,0x7f030017e0b305702780fe02f), (490,0xe106b833c19208e03f81c40de04e), (513,0x7a03841b00d506902d41640ad052027813809404902280a8034), (536,0x5d82e016e0b50568290128034), (537,0x6b83241840c005b82c015e0ad03c8100072019), (542,0x7f03c01de0ed07303380fe071), (543,0x1fc0f007483381800b6058029813c08e046010005c02c), (565,0x2df15a413c09c0490078038012), (569,0x3d01780b705a8290128034), (570,0x7e83d016e0b50568290128034), (665,0x7503981c80c205b82d41660a2), (669,0xfd07a03981c80c205e02e016e0b505802b41520a4051023006802c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x599057082b8c00d603c501c4805dc110200c1006180004021601110062c07e4177d006b81e9811dc069200c5020140046202e08bd000f8268c109a09a504178267c10ce0daf045982a840ec2080303d4834fc118608bf018f8284c07160011014480fa400d607df053c816b402d20a43012f838b403fe0a250510822dc0bde022b052d82aac155e0aa30122817ec008206c101f980fbc1a5a03d901fd81a74110203d101e98182c08c20ab9044c8199c138e0d99031c401ae1b5e1017045e8007c1346001101f482694105e084d01c58267c10ce097104bd825e412ee076104598200c0f520d3f0461822fc063e01cf01c780c64057a02cb016380b24059a006b02d68169c1ef6020d045c401ae117e01cf04178213407160a13049c822cc154208c3045e80c7c00d608b900ad829e41ef6020d844c80efc01ea03ea80adc22e4117e01cf046180a24117a031f03d3822c41002075f00b48290c04be01ff051282884116e05ef01158402402f6098f055682abc048a0179018a80c3c1a020d0904e880544025a09ab00b080844041a015900ad80ba404ba0fc48035c284c116608bf07b7840441a7a08808011c03b4004d0011880b822f4003e09a504178268c109a038b0509836bc11660aa103b08200c0f520d3f0461822fc063e08bb02cf800440fbe0a7900b48097c1f4605e101ef80b3c04aa08b7045c808ac05550011880b822cc1b5e08bb02cf822f4003e09a504178268c109a038b050982774133e086704bd825e4100208030458832bc18fa09310637832fc1542076103d4834fc118607a703af822fc0046006b00e9800ac057a025f0539829dc14f20433044c8039400520fff000a80044088d043380e9820bc0ec2080303d4834fc086603bf01f5c009c08b2037580058220204bf084d0461822f4117e031f03d481d8402d205dd02f08178c116e022b01228010417c603ef052e8128c14ce06c102fd400ae117e01d30417822f4063e002a8035c405c0ec208b3040181ea41a7e0daf0550822f4003e09a504178167c1c5a09a3042680e2c1426099f04338230c117e031f045c82f9c09ce10110305835a4067e08b701158091400820be301f980fbc07b20ab902ae801ac14e60a5d02d981774180e057b034e81b0200d70169071182bca00830629010c822d2004710170459836bc1176059f045e8007c134a082f04cf8219c15420761040181ea41a7e08c3045f80c7c059e002300e9800ae1caa0d3504408226408b210328011c0954059e101703b0822cc100607a9069f836bc154208bd000f82694105e08bb02cf838b41346084d01c58284c13ba093904cf8219c12e2097b0461822fc063e08b905f38139c1ede10110305835a40a3e088101a380cfc066a08b7027f808ac00820179053980dd41c9a0e57014180a34113203eb01df4007e1b5e1017045982a840ec2080303d4834fc118608bd045f80c7c0046084d000f801ac1b2a0bcd012082bbc10ce022f045b8289400560b4b027b815440bca05df012f8146c0a3e0abf0785827ec0822041505488113614ba03a1853b834ea04bf0867055081ea40ec205f702fa817cc14860b4d050b822d414ba0211010c80f5c11820413024383f8a00570867045b82894109a08010401822c4195e0c7d0498831bc197e08b3055081d840f520d3f0461822f4117e031f03d381d7c13ba0a130521825f414e60a77053c81f7c071e02bd01628097c1172044d0417800ac071603a08015c22fc0fbe01cf04338230c051207a703d481d840ebe08990072800641ef6057500158251c074a0003066a8036419b6011105c840e86105e08b905508219c116e0a2505098290c14f207df053b829cc0f52076101df80e8408b203d1020882204096a000b052e80d340bbe1003028881542089b01cf053c829dc14e600f104a78307c1ffe0ff9000b8111e17220e7881dfc350c105d025f845f822cc15420a130521829e40fbe01cf053b829cc12fa09dd049c8219c10020803063e824c418de0cbf03d381ea40ec2075f02d38139c1ede0f8b019282204068e00ed0743830140056089904a78251c0026082f066a80e8419b60411049682e44096a01b1865b8260c1aad006b880b8230c117e001f01448008c109a0daf045982a840ec2080303d4834fc117a031f018b80b3c04a20255012480fa41696042703ef806c414f205ad045c805a403fe006b02268097c1132058d032781a240a36086701df83514143a0a6b0521809bc0aea0a1702234097e118601ff049d822fc051208bd018f822cc0f4e08b1040081d7c08b60461023180d641102082f075d83a3c1606025f0684812740942051b028f80c9c09ca0ecc8250c230c117a0501027b827fc204208b70433808ac204e0ee0824ec22cc11860969050e827e4143e0efd043383504116e098f0557808b4189e08b50187805ec1356048380a080ba2089b08b303ef816b414f20aa1046181ea40ec208bd01be80dec1ab20a6b04fe827ec13ea0331044c8146c0d1208670137815d4088f0e7f0216c08bc14ba030f01eb83b6a084f08bf06c8839241eae0f290076820bc11020b77059440fa6059e084d045982a840ec2080303d4834fc118608bd045f80c7c1426038f03ef806c40b5a08b907c580ea6066a0bd881c7c2134142608bf014481d84100607a9069f836441c920f5707948393401da082f044c82204071203cd069b834740c160611045c83a341182049d029d4007e202e08c3045e822fc063e08b306d7822ec003e035386ca8090415de016b8433808bc116e00ef851283daa003f10170459836bc1176059f00118213415420761040181ea41a7e08c3045e822fc063e02cf012a80924003e07df0250829e41172016907d181784116e022b015582d2c12760da5027e80d6c0a36051f01bf82afc06a60f0b04408219c04e200ef07dc8395c02d608988155c22dc0fbe08b3045f8284c0a420a4304b4805e409fe051f04f882bec1e960898800fc0924059e10170459836bc1176059f00118213415420761040181ea4003d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a30459822ec1b1e0761040181ea41a7e093b027e8360c143a089902ba808bc1b4607df045f8039405160d4501b5836bc1542059f028d8182c0a3e09a3042682cdc12f609790400822c4195e0c7d0498831bc197e031f03d381d7c062e0247016784154005e002b0726805a411720a33053b8137409d2043f045a80bbc0c620ab904e382fa40aba) (ReplayFast.packedGroup 1 0x3060b8208670461822f4117e031f03d481d8402d20a43071181784142e0a5d045b83e7c090e0b528035c405c117a08c3000f8267c10ce09a50417800441696))))
def a4 : List (Nat × Nat) := [(8,0x3f81f00f006102c010a0680300140090040), (15,0x3f81f00f006102c00d00600280120080030), (17,0x11804c01e40b00350100064028008), (21,0x17807c03c01b00d706803001600af04401fc0d00550240100050019), (32,0x1da0c005681c40da040), (53,0xb883f81f00f006102c00d006002b0140090040), (96,0x7f03f41f00f407803b01d20e106c035c1aa0d006002c015a0a6050027811c08803e018008002e), (98,0x3f817c09e04201d008803c01c009002800c004), (119,0x3b81c20d7067832415e04e), (181,0x1c20d706483000fe071037813808002e), (216,0x326169c1740a204f008803c01d), (425,0x17007803841ae0c906002000fe0710340140080030), (442,0x1800b402a8100032015), (464,0x3841a00b0056827411c088), (468,0x3541920a404c8230110085), (531,0xbc03e01800ad044021010007f034015c080019), (534,0xbf03f81de0da05802bc15a0a604f027012408e04502000fe076038817806e02e), (547,0x16f813c09c049022810c01e00e0048014006), (550,0x3841b40d005d02c015a09e0490238114088), (577,0x2f40fa03e01ec0e405a027813409603a), (592,0x17e0a703f81e00c9063830016e0b0047021c10007602f015c0a0040)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cf012482be400f20077067b82e9c00a60dc301e28074c1caa02b101368012a078b031f06ca80b3c0b3e0827049c82154166604e707b78217c1ad20e0306aa840bc1092026b0429827040b8a0e4701418374a0057031f049c82a1c15020a35051c82904147a002b0414820ec1062074b03c981fd4045a0d9502cf83864060202cf012a80e2403a60e55069a820ac105a0d3701df8210c1da20e59010983d641ad2051f06aa80a0c050e0837027f827041cca0d4707d183762077f045704f08277c0d720fb50246817ec09ae038f82e682e220713059f041c82ccc09ce0f6f04218380c205e082b010980e0e0b8a0f6c8015c0c7c150e0a8104bf828f401e2094f0015816bc0b5a059f02d3821cc0ee207bb04078232c120e022d06ca807c4048e02cf01248093412320e55069a80acc05620f4d073a801dc15f206b9045280a0c050e027301bcc1234006e0ead02178135c010a000f025780d46004e034784b7802ca005700f1018f8278413be0a870540828d412fe0a390520828f400560873070c80cb403a601f1043d81ae41f4a0fb502fd817f410da05cd02f18085c14ba0bcd0167839541a6a02b104318219404e6045700da40cb61c32087105998139c1ede0bd9043d8380c205e086301a38084c01fa026b02e2801ae00620c2c8015c253c01e2031f049c82a1c146a097f051c82904147a0d9501678094c04920c3706e78303c00f20077057c80154006e00350015801ac111a0d3701998241c17aa032500e9823b409da0e350163c085c12b60b3900b1401ae063e006b00e983d7c056602b10146809cc012e087f045680aae08ca02758199835d2012f09e104ef8117406ba038306d88113c065a0b888035c01ac1146088b022e80d74066603828015c253c150e097f007880c7c1b2a0249003b800dc00f20053057c8303c1b9e0c37012980b3c146a0a390520828f4005608a5044d81e8c0eb6087f069b8228c1ebe0e690456809740d720fa5059c83ab40bfa089f01048178412b6016500a0822820057094f0543825fc01e2031f06ca8092400ee0037061b80b3c048e0a35051c800ac012e0e75022b834dc120e01d301588009c1c6a02730007835d2012f094f0543825fc01e2031f06ca8092400ee0035001b801e400aa0053057c8303c1b9e0c37012a80b3c048e022d04f08277c12720a81051a828e414820a3d004b8074c1ebe02b301588009c0506028d01398003c055605fd07d1817840216045706fa810ba0217088904b380b1a012f0d95012a8094c1272009707d18178404ea006b8273801ac0215009786ca8094c1272060302fe81ae400d6076f046481edc121e0ba70109839741b86009706b4813b409c20e5a804bc243c042607b7046481dbc04aa0301047c8399c12ce020106748255c012e0c388035c3dbc00d605bf0073c256c110d002b84a782a1c12fe00f1018f8365404920077001a800dc00f20055002982be4181e0dcf061b8095404a602cf012380c04045a09e104ef828d4145a0a390520828f412ea096f04cb82664005600e7073a8115c1a6e090700e980ac41c6a0273035c806d406930d2902fd4039e063e09e104ef824e414820a3d00738074c1ebe02b3015880a0c051a02730155817ec0bfa0aa307d181784058e045705d88135c085e02ef819e82e22058f0895044483e941e4902ab82638133c0d7204cb022782254085e036d0106c003c1b2500e7849c82a1c15020a35051c82904147a00e707d181784041a027583b7823240f6e026f87938399a041b04e700358042e1c06102e8073c277413c209df04f182a1c146a0a390520828f40c0605fd02638133c0d720c5b00358325c0ede08c903db8222c121e0c83066a8106c04260bbb072e832b419b602f70496803e41ad9006b849c83dbc1b7e05c502df81d5c1106079f01098221c18ae0ea500b1400ae01e204ad062e839d408ae0d3704838074c1c6a06b9000fc123409ad001186d78405c117e08bd03b081ea4100608c3045980c7c1a7e0aa1000f825e412f6099f04d28268c10ce082f04268004416960a1d01d182cdc00560289008581f7c14f205ad06d1805a414860b4d00ff8285c116a0177044c808340556057501178091400820211003580c640592030f03278044c0a360419013780f5c16b1006b844c8230c03fe08bf0144820bc04ea08b900e5838cc056602710073801aa04eb08c104618219c11320575050b81f7c14f2080303d481d84117e0af702e0822041cae02750163817bc14ba063303188121c15720687035640b1e14b60aaf035680f9c08320113025f40aae07460a1d02f280d5414de0d45012fc14041dc1020d844c822cc15420867050e829e414860a170461807fc0b5a03a303d481d84117a0317012a8193c0a360d45013780d540bbe042d02ba405de06b20af48085c230c117e02890433820bc169603a3045e80c7c116601cf021380c64057a02c900608042c1132001907bd8307c0b5a08b305508219c143a0a43050b82264118608bf0144820bc074608bd018f81ea40ec2016900ff8193c0a360d45013780de406aa05df01e9815d414ba03e5011781064096e030e8085c0af40216001b00adc0d640051010b816480c6407460a1d049d8230c1a8a0b690250803d603f608b68060c03d401da006b81858220200571017045e8007c134a082f03b0822cc100607a9069f8268c109a099f043380044169603a3059b828741276097b04bc836bc154208c3045f80c7c1176059f027e8363c1b460d83028d8147c1a8a089903ef80dac01ca05750117801ac048a00c100e982ea4005500c1845e82134008208c3043382d2c074608bb06c781d84100607a9069f824ec09fa0d83050e822640aea08bf01458182c1b4607df02cf82a84063e08b9026e822d4042208c10060818fc0ca20569055c819a41c9a063102cc80c641f46026e8060c22e4118205c104618219c169603a3050e822640aea07df04268200c0f5200c10519829dc087e0d2d0318822041572055d02bc8030e001a03508060c03041181) (ReplayFast.packedGroup 3 0x3e981168259c183200b505cd80434022a008f04cc83c8a07cf0d6905d780f9609d6061681efc02440169014b848b8167c1c320893069b824341b2a0249012a8210411a207c7040d81df412720c0f057c801e400ee08ab05d38014c08ae03bf06e18249c029601e7030183e8c0bc203d187dc824020297092701098386411260d37048680c04108208d103e38206c0efa014b075680f1604c202d1017e4052e124e0213070c8224c1a6e030101168271405a60085067980bdc020e0e1104f8814641ad20d55048082aec0296014106fb4012e129e00e9061b400ae12720011054382a04150a0a3504bf828e414820a3d06d780c7c00560827042b8211c0f2e084f03a781fe401e2094f02cf838641b2a))
def a5 : List (Nat × Nat) := [(8,0x1fc0f807803081600680300140090040), (15,0x8003f41820be05c02d4140040), (21,0xfe07c03c01920c206082140fe07903881a00c00560280120080019), (37,0x4a015006801a80b4052019), (53,0xfc05a02000fa074036017007803801a80b4052014), (75,0x3d81c20d806b83401820b7053028013208804281800ac036), (96,0xc0056829811007902000e4050019), (97,0x5a0270130095049021006a019), (115,0xcc05a00d005a00d), (122,0x19c0c003f817c0ae040), (133,0xa703841b00d706803381920c105a01f00e406e03301900c005e02b0140090034017808800c004), (165,0x3e01e00e106803241820a8050023011008504001fc0f007103401800ac050024010007003401800bc05a008), (173,0x2300b704b821c0b0038010006402c008), (187,0x36016e0a9050026410e018), (262,0x8c026012a05802a80e0032016), (303,0x1fc0f0067032418e0be05802bc14c08e04381fc0e202e), (311,0xa7035c1a80ce06482b80fe07103301780ac0540280120084022009002800c004), (314,0xfd07a03041700b5052026410a034), (341,0x7e83d01820b5052026410a034), (355,0x14c07e83841b00d006603040e2060028013408802d), (375,0xda06082fc16e0b504a8248114085), (406,0xf807803841b00d706803241820ae054028011808804282000f207103401800a804801c00b805a029), (419,0x9702b80dc03e01800bc054021), (420,0x4001fa0e106c03401740a004f0248114060), (424,0x25c11805702600dc05801f00e006002f0150064028008), (444,0x9704602000fd07a03041700b705a82b814009803901b80cc05802a810808003801a00c005e02d01480940440190090028010006), (449,0x5f01f80e106e835410007d03c81b006a02d), (452,0x2f80f807803841ae0d006483041500a0046022010a08003c81c40d006002a012005a028), (455,0xfd07083741b40c105f82dc12408a), (479,0x7e83841b00d7068030416e0b505002140c0040), (482,0x17c07e02000fe07d03981b00b8055), (488,0x14e07c03380fe07802f014008c02f), (495,0x25c0ae03700c005e02d013009401c00d), (498,0xf807803a41cc0c906282a010a068), (499,0x7c03c01cc0d806b833c1920a804402140d0048), (500,0x2f817109703f015c08003f81f40e206c02a814009e04201800bc05a0260128088032012005002000c004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3170180828e414820a8702cf8386412720a810542828d412fe0a3d06e7836a415f20dd506eb8376c174e037904b68066c0fba0de9043f800c400fa005306e18075c1b9a007106e8837040d72055d82f0817f203af0a35051c80ea203370973018f8365404920da906ea8375c1b9e093906ed82be41a06025301678167c1c3209e106a48075c00e207f1035c82ccc1f4a0b3901df817ec0fca07db02e68085c02c6011f05eb8066c069a03248038c25cc04920af906e78092c049a02cf011680c7c12720213013480adc05060287003880284010a0af102acc270419da04ed06aa401c612da00710756814ee010a00b480ebc1fa41e7a01d705768377a06f30ddb06eb8375415f20dcf011680c7c0b3e0939003c801dc186e005307958377c1bca0dcd03ee81f6c077e07f10109809a4056e0283075680b4c1bba02fb00f38076c03ca00f9030182efc1f460099808a80c4200570011054382a04145a0a390520836bc0056009905db82484124a0877048a82dec01e2059f049d813f40a36051f055f807d40c2e08a9056880a2c1f9e0326804cc00ac00220a870540828b412fe0a390520836bc01320929048b821e410820eb102cf808b4129e04fd028d8147c157e01f5030b822ac159600e107e58259c1ed60900804cc00ac00220a87054082a1412fe0a3d06d7802640b5e05ad02cf8169c1236087303b881eec101e08cb042b820ec17020907018f808b401e2094f049d807c41b2a0919012380b3c0492024d035c83d34056602b1069a8395400ee02830143809cc114a0379044640d46001e03508294c25bc004d0099801580044150e0a810542828b414720a41004c82184104e0857042382d24063e00f104a7813f41b2a051b028f80924157e0c0f00fa8212a0133002b000882a1c15020a2d04bf828e414820daf004c821f4108a091b068f8405401e2094f027e8146c0a3e0abf00fa8185c115e0acb06078092404860231025ec3dac12090099801580044150e0a810516828e414820a3d06d780c7c01320829041d82c6c1b2a0f31027e80c5c059e028b0344834d40a36051f07d18074c157e0839030b82b341e090099818f800ac00220a870540825fc14820a3d06d7803c4129e0099043981ef40ee6077103dd8203c11960b8106ca824ec0492004b0607801e400ee088d0452800dc00660035022b8315c174e04b5025e824640a4306b90246817ec09ae051182e6812fe0b6a0b88825ec223408ae031f0540821cc1b2a025501298232c0ee607bd051a82904147a021300f88241c1daa0bff0250817ec0c0604cb07d182f9408360faf025bc3ee411f504b5849d8140c160d04a182e2816fc1a4e08ec804cc0c7c150e0a810516825fc14720a41051e8026416fa093b027e8146c0a3e0abf00fa82194051604a1043d82ccc1f4a04a3843882c1410d904a1828d8147c157e061705668270c0ff60753043481e6c129e00f107b18084c03e202cf01298092410e20e4d003b8350409d20f05012d821b40bc20ead04ad821bc090f014100b340266129e00f1018f82a1c145a097f051c82904147a022d06ca80b3c04aa024906e78303c15f20079003b8014c00aa0033001a802640d720b3307d2817f41f4605e102438074c05660283024e822841b420b78824ec259c1e4904878516828e411460da105b34026601e2094f018f8365404920c0f004c807c41a42047786d0822b2013300f104a780c7c1b2a02490607809540132089b03d181d6c11460b1705d3813f41b86051b028f82afc0c2e0acd078283e8c0bc2046387dc82282013302490025803c4129e0c0f004c8095404a60da1022b82d9c1a420e2301098372c1c620a0f03a181d8c18ae0ba706e182ffc0546060307d1817841f72076c8151c17140b7e0d2703b4402661e5a0b5c8015c0044150e0a810542825fc14820a3d06d7800ac176e092104928216c10ee091500788253c0b3e0099068d80a8c1d9e05fd059981784121608ff011b8259c1f9608a901df82244186e042d815f83c420133091502cf82edc129e0921007882a1410b60a87051a828e414820a3d004c830dc05fe02bf072a8242c166604e707b88380c0b8a102e804cc24540b3e092105db803c41502087705428216c150e097f0520828f411220099035c83e94077e05fd0478822a40bc2095b07db823fa01330921051c82904150e091502cf83864146a0891069b8242c03a60bb704a7803c41502087705428216c102e0779046781f0c1272097f051e8248c1b92026907f480c0c057e02c905d28303c15f200770029822a4174e003506e18115c013205e106b4817f413e204eb02658398201330923040b81de4119e07c3047f83ee41f46020102168180c1776009900f380be2005709e104ef824e400220a87054082a14146a097f051c82904147a0daf0015824a40f0a082303e78235410c2087d04228246c01e2094f02cf83864202a014b019180c84164a05fd0495817340b6a05c702e7817840bc60a5d047b82414131a095b01188259c048602530124833a402ca0af904cb8116e13320459809f82efa0297059f080a82114129e09290078808fc0492004b06078225c115e0d3701df8244403e2092a8015c0044150e0a810542828d4145a097f051c82904147a0daf00158245c10f2085d02cf80fec029606bf07c6817f416660fa5059c83e8c0bc2090d04798085c12b60bcd01298095402c6043f87dc8054e023e0aea80a5c21e4122e03fb04b382104129e022d02cf8386410ba08d103e38206c0efa093906ca80c0404aa024901258012c11260d3704868052c01c208ab01df8249c04260261003d8409400a6005105d38370c085a0fb900c08178409ea0baf01f38054c08670acb02ac410b61f4601f901008180c177e01e70213c0b5c080700f9017b409860426024b012680c0412ce094f0116827741272003500378306407d200b505cd80434022a008500488023c1332002107058369c02620bb9013083fda07f7059f048080fae1ed60baf056580f9a07d30213012680c0407d1) (ReplayFast.packedGroup 3 0xe300710075803cc01c60ddf06f2837841baa0dd706ed837340fba07db01df81fc40426026901f2825cc12da09490039801d4013a00b10812803e4022a0ff281f2c1fc404d20213018f83654049a02490180808b407ca095f0028802c4016a007b008680454011e0b9b070580bd413220d0e81f2c1fc404d20213018f836540492025501808167c12720ba701f2801ec00a60dc302ac8159c0ad30ddd070280bf207cb093905d381fc404d2031f06ca809540602022d02cf801bc0ad209c30143833bc09fe051b01f28147a0ad307f102cf8370c06f2056780f38180c1f4605e107dc81f9a06f3021306ee80bf4033702d10756401c6063e0d95012480954059e))
def a6 : List (Nat × Nat) := [(21,0xfe07c03c01920c206081a00c00560280120080019), (56,0x2f812e09603f81f00f007083601ae0d006483041620ae05602a01480a0046022010a08003f81e40e206e03401800ac050024010006002f01680a4030004), (76,0x17e07f02000fe07a037017805e01f), (165,0xfe07c03c01c20d706803241820a8052028011808804282000fc07103401800a004001800bc05a019), (169,0x1b00d70680324110055026812008e045), (205,0x7f03e81ec0d406602100b40520250110048014006), (235,0x1aa0c90588290132085), (304,0x5c41f80ae056021410007f03e81c40aa050027810807203001780b4052025011006402400a), (337,0x14c07083741aa08b036014008802d), (424,0x4b82300ae04c02540dc05802a80f807003001780a8032008), (444,0x17c07e02000fe07d03a01c40cc05c02100b40520250110048014006), (500,0x5c41f80ae04001fc0fa07102a814009e04201800bc05a0260128088032012005002000c004), (501,0x1f00f007083601ae0cf06482a011c08804281a009c048), (509,0xf807803841ae0c9054023811008503c01a009c048), (513,0x17c07e02000fa07a036017007602d), (531,0x17c07e02000fe07d036017007602d), (534,0x9483e00f2076034015406a019), (537,0x74839c1bc0d0067832818c08e), (543,0xa703601ae0d0067032411007f02f01540a004f026812008a02f), (556,0x27813409604201d008803c01c009002800c004), (557,0x4f026812c08403a011008403c019009002800c004), (561,0x14e06702d80fe05e028011806c02f), (571,0xfc06b832414c08e044021c0f8036), (579,0x14c06601b00d6050027813408800c), (590,0x29c0d7067033019207203701980c805e02b014009e048017808800c004), (592,0x2980e106e83581aa06c02b014008802d), (593,0x7203501980c506102b810802e), (602,0xa3032410e056024011c084027), (603,0x14e06b03380fe05e02b014008c02f), (606,0x7f03b81c20d706482380fc04e), (607,0xfd07083741820bf05b827012408a), (648,0x7e83841ba0c105f82dc12408a), (656,0xfd07083601a00c105c02dc16a0a004902280c0040), (660,0x8c02600b003800c805001e008), (669,0x12e05701b80d603001780b404c00e), (686,0x8003841b00d7068033c140060), (692,0x17c07e02000fe07d03a01c40d80660320170084022009002800c004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x939044b800c40096000b013880204035e02bf0067838f41b260b87006480ad41ffe001700d9803fc01ee0285067e806a4034e0bbf005f8173c0256098f04da81084084608f701a2818840c36065702b3c1a4c0d610505849582a1410c208d503e78322c1046078500788073c129e09dd04f08277c13c60a8704bf82904147a02cf01248012c00ee0af9015b8225c006a0cd502618129c095a0cdb0694817fc201e0b45075f81abc0d6209350561809cc0c820cc5015a80a1419a102b185428075410c200f104bf8290403e2092b0158808fc042e021b047b810ce0b8e03448158c24ac0d720a850430803c4039e094f04f08277c150e097f0520828f4059e0249015882f5c1d820077015b809cc112e003702618129c095a042f069480cf40bfe03fb85a281ac202970a850430803c413c209df049c82a1c146a097f051c82904147a101500a58346c06420b2502fe824ac0b9a05b5059983e9417120911047b8256c056e016f0124834bc048604ed0118814640a3e09050567817940c2e0ba105608135c064a0457022e8003c069902b7854282184150e097f051e8404c009604d702468225a0297101500788253c13c209df011f80b3c049202b108098012c00ee0897001b834dc1a3a091100f8824ac0d72048d00da80adc0bf5012f854382a04150a0a350516825fc14720a41051e804bc02960bb70422820a41082031f007283654065b02cf06c84052e0b3e00e100a5821dc10fa0847043c80c7c1c92032d0167807c4179a087b010b83e9410d9014b80708253c009e0c0f005c8052c12420929076e80fea029700e104a78303c049200dd015f800640b3e014b07ab80a441a360d7302fe8249410c2101502f080c8e16ea02428097c167c150e0a810542828d4145a097f051c82904147a012f05db82114105208270420820b4063e028900e783654060202cf01c4839541eb2082b01df8210a025f059f0097821dc10fa0847043c82194063e00f1072480cb4057e01f10025821ec077e08628097c167c064609210494821741156012f07c683e94077e08f30449806ee042e004b00c0c09241799012f81fd8259c125201fb0490808b411a207c7040d81df4129e059f070c824e41b2a0317012a8092400960893069b80efc121a092700c0806ec07ce012f01f540f9e1312099904ab8079400060db880c0c259c03f6059f0772806040bc204f505d780f9c0e7e043281f5c0c3c189e0ff1008a83fb20647014b0457807541151014b82cf8386402960925042d80a24064601fb01f583b3c166603bf0485812f61122042d002540fae124a0289040b81de4119e07c300788253c0b3e0e49018c80afc200a0c4f003c801dc186e0053001a822441a6e03bf04858248c1fd20bba8191c167c07d608fe80a5c167c03aa0861080a8052c0646032102fe824ac0bc203bf04828225c046203e5802580a360492024280eac0c7c1c92007181678365200570011054382a04150a0a350516825fc14720a41051e836bc005608e303b281d9c0f5e08e704708323c0f5a08c50435820cc10a208dd018f808b406be0cad06ca82274062e02cf012a8092403aa00f104a78012c00e20af9003c801dc110a0b150749800cc08ae0369066b80c9c19b605050285824b411b20fb907d180804051a05fd02ff83a7c0afe08e502888113a051b089d022b82a0410d608e7040382014145a0a3d026381ae418b6044f01c3823940836028d065b83fc41aad01d583f18168c1d2d0071812480b3c113a08e3047080c7c106607af03b3803c4129e004b003c801dc110a0e93001b8115c00e201d5074f816740b3602b104728236c04e606b90246806d40bfe02b7826b812b41a510071844e8221408ae02cf047182384063e07af03b380efc11ca01f1046d83a441c460ed5072682e24051a0c5b062f8113a00570011054382a04145a0a390520836bc00560071015b820a4107607d503fb82c6c0b3e035b06a4824ec1e6204fd01938146c00ca03e4815bc2a1c15020a2d051c82904147a04bd040e81fbc122e08790758816b406b60d49049d813f4056e0327028d8013c07c904bd854382a04145a0a390520828f4097a091b048a81fac10e60b8101af816b41e6e051586ac82292097b0a870540828b414720a41051e8167c056e056700278145410320b7b03f6838fc127604fd01ad812f20acf0b7d03ec824ec09fa035b028d8147c064e0559855f835920a2b0a870540828b414720a41002780d7c104a0d1f03f9824ec09fa035b06a4812f60a36032701f2c2b440771035f807180c7c1b2a024906d440ade01e607dd058b83cdc1b4900f386a482c6409fa0f2f079a401c6150e0a81051c82904147a007105db821141052083b03ea82104063e059f070c837a41a920d9500eb820ac105a02cf028a820e200e30a87054082a14145a097f051c828f400e20921049481fbc122e0879042e816b41bd20d4901fd8224c1156096700278308c01720b9e8038c24e4150e0a810542825fc14720a41051e801c41236091503f5821cc0ee207bb04078232c10ae031f02d6837a41b2a088d016780924049600310075801f400ee0af906d48014c12e608a5079982bec178e09f10483814640a3e0271056780adc0c2e028304e082bc40412007580428028200e30a87054082a1412fe0a390520828f40b3e0e1900388249410b6087703f68390c1c7e01d70448822a4121600eb01458013c04e20b9f015f8037403060e5706b98346c06be05fd01bf83e8c0bc209f1081b823fa00e30a39052082a1c0b3e0e190540828b412fe0a3d0038821f40fb2031f06f48352403ae08630432821c404e20e57016782bbc0482007381ea821ba00e3059f054382a14145a097f051c82904147a00710430840540fe60eb706a48225c115e004f05cf80924048602310119812f200e3059f054382a04150a0a39051e80c7c1b2a0249003881f5c1bd20d4904248212c01d60da88038c0c7c1b2a024b012680c04045a0a39052082a1c0b3e0e19049c82a04150a0a3504bf828f400e1) (ReplayFast.packedGroup 3 0x3de0c060bbf00f3803e405f100c98078800ac039e094f06d780044025e0a870542828b412fe0a41051e8075410c200c9000c8303c05220081015f805bc03920249060d83d5c056a092b068d803dc0b5a05a706c982444032601bf00e0804ec120a05e7027c817fc168605c701218085c11ed00f7880a82ccc1f4a05fd01218244411ee023104ad8063c120a05e700e04032600220a8500158075410c201cf04f08277c150e097f0520828f41b5e08af00a5816b40b4e091101588346c0642092b02828032408ae048d026b8129c095a0d2902ff8403c168a0b8903578177c043603228064c24ac122208af046a81f3c1046078500788073c129e))
def a7 : List (Nat × Nat) := [(21,0x3f81f00f006103040d006002b0140090040), (56,0xbc83c010007f03881a00a002f), (57,0x1c20d706482b811c07f03881bc09c02e), (58,0x12c05601b00d603001780b404800c), (100,0xfe07c03c01920c206082140f207103401800a004802000bc052019), (121,0x3e01e00d806b83401920c105b8238110084034012006c018), (123,0x5f01f80e106f03601a00a004001f40f407403001680aa042016808803c01c009002800c004), (151,0x7f03e01e00e106b83241820b104281a00c00570280120080019), (192,0x9483c00fe07103601a00a0030), (221,0x7802a00fe071034014009a03501800b4052019), (234,0x3e01e007f03c81c40d005702800bc052019), (326,0x9483c00e206e03601a00a0030), (347,0x25010007f03f41820be05881f80d004001c00bc052019), (406,0x17107c02000fe079034015c070019), (431,0x3c015c0a803f81e40e206802800dc05e029), (498,0x7802a00e206e03601a00a003501800b4052019), (499,0x7d02a814006002d00e806401c008), (501,0xbf03f810007f03e81d80dc05e02100bc04401c009002800c004), (509,0x4001fa0f406f837017e0bc04e024811407c), (537,0x7e83b01c20d0066832410a04c), (606,0x7c03c01680a803c81d80e006802a80b4052019), (650,0x1b00d605c0280132088043815806c018), (684,0x3e01e00e906282a014e068), (691,0x8003f81fa0f407903a81b80da05e02e80f807a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f805480282019302890722803241e560f3f0738837b201930e450064837b41ba201cb05eb837ba0193028907468391c1bd60f6f05e381f6a012309e104ef800ac00220a870540828e414820a3d06d7804bc01220bb70422820a41082031f011680a24039e0d95018b80b3c1b220f57015c803b4105a082b0064814160d72014b025382d4405f304ad009dc34a4188d00c9842083b440b4e0e728048c277400560011054082a14146a097f06d78024410ee087d0423821e4063e0e49016782f341ec60217010d83f7410f50091801580044150e0a810542825fc14820a3d06d780324124208d1049482174194e0091035f83e34035a0bcd009d809de1fce01db8070822aa035b0217010d810cc11e5013b8116823440f8e081b03be8253c13ba09e104ef824e413c602550124809340096089302468052c094e04af0256834a40bfe100f00ff82e24131e05df0556824041f720967060c825140166017b066a83404010a0083066d80544194a095b0498833a418de0cbf05e1402460192092904908253c00220a8706ca809240122013580708303a012300c9000882a1c150a085d0490824a41b2a024900258224c049a0255018b808b411a207c7040d81df413c209df049c800ac1502097f0520828f41b5e08ab009d816bc0b5a05a70486802440d72048d00a58129c095e04ad0694817fc201e01ff05c482d14061e031104c78177c05260297048083ee412ce0c1904a2806e401660d09078f80214010602e88048c03241b5e013b02d3824341242092906ca8092c049a02490180808b400220a85042e823440f8e081b03be8253c13ba002b054382a0412fe092701098000c03b6001704af801441b4e01350158801ec016a00b100d680244011e011507fb4076e1b5e0011051e825fc15020a8700158032412420a85042e824a41b2a08ab009d816bc0b5a05a7048680be4124e0213009782774146a0a3905208076c0bfe027700ef823cc068a04e102a182b5c0c5a0ab1055d814740a8e0dfc813bc24a41272077d040d81f1c11a20921011683654062e0927042e82434000604f9014b80a4c03fe021301248012c112604570125809540602094f04f08277c04ee04bd070883854201e04d701cd82e24095a007b00508177c1e3e00ab05f9824020007098900014076e150a085d04908249c0426090d0543824a41b2a024900258224c11560457012380c5c045a08d103e38206c0efa094f049c828d412fe0a390520828f4098e04cb08078000c09f201c7014e80a4c052e05050007809dc1c7a01db05df81446021a02d701884141610ba092104938084c121a08ab0494836540492004b04498092c062e03010116823440f8e081b03be8253c1c220e1501cd801ec013a00a1002a8269c010a00a900558113c06220ce9000d80b54132e0f1a813bc249c048e0301046881f1c1036077d049c8003c13e20e3d07f7809dc15e20bbb04e28021405ee0cf3007c82efc028a014d00f2c150c11e5000384cc8255c03ca0002817cc249c0426024900258224c08ae03170494808b411a207c7040d81df413ba093902fc8079c05f202b1025e8135c095e04ad027c8071c05260297018883c7c05ae02d50704413e61fe203eb00fe807dc177d04bd8180824e4091e0303070580bdc14ae02d705df80fee002601fd008a83c72027700c9045580044150e0a85042e8248412520d9501248012c112609e104ef82904147a0daf009d81ae405df014b0288817ea027700c90008828d4150e0a85042e8248412520d9501248012c11260a4107b78243404b20247018b80c04045a08d103e38206c0efa0daf0015804bc13ba0a8104bf828e4147a0927010980bbc0bf6032300ef80ac402750323842e82484124e0213047980d1409c20fc3028c40bbe00220a85006482174124209270109828d4150e092906ca8092400960893052083dbc121a0a3907b2822ac08ae0259012380c5c0602022d046881f1c1036077d06d7800ac025e09dd04f08277c12720a8104bf828f403ce02b1009d817f403fe0aa3017c80fac052e0303026b80bbc1c21030384f08277c12720bb102478262c1c160f51017b40be61312099904ab8000e000601c3808282c72027709e103e38277413be077d066a8336c150a085d04908249c04260a350449829041ede090d00e6828e41eca08ab022b824a4045a08d106338206c129e09e3054382a04098e04cb009d8071c0526029707088003c0666033d04f8838f40a32051f070182b3c086e0dff06fe810741e1a04f906688006c198e01c3049b8061c1c7502b18126809240602094f000b8257c00a20da7009a80f9c016200b5003d804540443008f001a830e202770929049383fc4039a08ab0449823440f8e081b03be8253c13ba0939009d809ec085e000f0199827c41c7a0519028f82b3c1bfe0dfd0786813e4003601bd0016807dc1bf1013b817a804141fde01fd01f540326129e002b000882a1c150a0a3504bf828e414820a3d06d7803c401920925042d80a2402760fe50454404ee124a028900788073c13c209df009d8346c06360ecf01108169c121602b1015f80ad41e220273044881234029604a70256834a40bfe100f01fd40ac6199a081703bc8233c0f86094f04ee8278413be09e30025801e400ee0af904488014c006a0cd502468052c19b604a70256834a40bfe100f05a283afc0d5e06b1049a82b0c0c820cc506648334c156a09bf06654088613c209df0599817f40bf6090b055181734171204bd00a5c115c003d013b849280a2401e201cf04a78278413be0e49018180c64057a02bf08028012c00f20077057c8224400a60037001a834dc08ae090b009d816b41ffe014b035c8123409ae04a70257812b41a5205ff06238403c046e100b05c44052e124a0289040b81de4119e07c3049c8248c04d20bbb0627807dc177e00f9017d80be40442021d00f380d1411e1013b822b8278413be09390290803de124a1005018c80c0c0512081703bc8233c0f860923013483fa417760c4f00ff807dc01ed) (ReplayFast.packedGroup 3 0x16c60462090502f282e840b3a08af02d7c013c052205a385d182e7a0b3b09e104ef8166e08ba058d85c48135a0aff01cb04ad80b3c04a60249012580ad41a5e0af9005080a14051e011b05ce415e6047e0521816783aea019309e104ef82a1c15020a35051c82904147a031f011680a2406be0d95018b80b3c0492024b006481ae41d16052102d68167c05f307dd074181f6c029604a7025780be20a4306b90144808b4063e09e104ef828e414820a3d07d2817f40bf601ff055180c3c022e052100e582f5c1e5604d7024682e840fb60a6b01be41486150e0a8504bf828e4147a085506f5823ac006200eb010b8256c00fa))
def a8 : List (Nat × Nat) := [(1,0x2e207d02a80b403a019), (72,0xfe07c03c01920c206082140d00600280120080019), (100,0x7f03e01e00e1064830416208503f81e40e2068030015c0a004802000bc052018), (123,0x17907f03f01e00e106c034014008003c81c00cc064030015c0aa02f016806400c004), (151,0x2580ac03600fc06002f016809c04800c), (154,0x9402a00d003701780a4032008), (157,0x2fc10007f03f41c20d005d028013c09204502000fe07903b01b80ae03e), (165,0x8003f41820be05b82d4140040), (214,0x1fa0f8070834019208503c01c40da02d), (225,0x17104e01f40b802d010007402800c), (237,0x1f00b603c00e4052019), (242,0x7c03701a00ca06202300f004c), (272,0x2f80fc04001fc0fa06c033017008402d01580a404a02200f007002400a), (315,0x1f00b605401fc0f006802b80bc052019), (344,0x17107e02b815008604001fc0fa06e03601a00b805702a814008403001780b405202200c8048014007), (375,0x10007e83841b00d006082dc16a0a004902280c0040), (380,0x17e0bc04001fc0fd07c03841ac0d40680304140098049022810007f03c81d80dc06802b810006c018), (385,0x5f01f80da06082f416a08504001fc0fa06c02e015408402200e0048014006), (401,0x1f80f807803701b00d006482b011808804281e0098048), (509,0x5c413c07f02b80bc03e019), (606,0x17107e030417a0b504282000fe07d03601700ae05502100bc04401c00c8048014006), (636,0xbf03f810007f03e81d80dc05702100bc04401c009002800c004), (642,0xbf03f81fa0e1068030416e0b5054028012408a04001fc0f2076037015c080028), (648,0x17e07f02000fe07d037017807602f), (656,0xb883e010007903a01a00ae038), (700,0x7c03c010007903a01c40d806802b8140070030), (703,0x2e20fd07c03841ba0ac05401e40e806c034015c0aa050026810807003001780b40520240110048014004), (710,0x4001b40c105e02e016e0a004e0248114040), (717,0x4001b40c105e02dc14009c04c8248114040), (718,0x2000da06082f016e0a004e026410a040), (721,0x1f00a803c81d80e806802c00e006e03501800b4052026), (727,0x1f00a803c81d00d005802b80e006e03501800bc05a029), (728,0x2000fe07e83e01c20df06d03041500a004e026412408a04281f80f207403881bc0d005802b810007003501800bc05a029)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3d052083a2c122201b702d680244044a059f00788253c0396093b046a81f3c104607850543828d4147208af016180aa4050a028f07ae83ab4010201af02d88002c1e26001b00d9806a4034e05cf00958148c11ee02430271808c40a7a09050310813dc16d20ecd028e416c6147a0a41049583a2c12220a850430825fc1a3e093b0540821f4044a0a8707ae802041ffe00a700d781f4411aa07cf03c38208c0f0a0a35044b81234029604a70256834a40bfe05230121808c4120a05df05c480e1406860d930013806cc12ea01a7004e80284134e0109067f81676024a0d148291c347c127608d503e78208c0f0a0a3505208085c0436020f047b82bc40a7a044b84a98001c071304e3067040b0e115e092b0745824440fa2078707888225c029604a7025680b0c06a30d2902ff40896044a0209012140b0e1256078703e8822bc094e04ad06948115c091a00f104a78072c1a3e093b046a81f3c10460785015a8097404e6026d035581ac404360b45012182624070a03430118808a4044a0f5b048283d7415e20ead068b804e40bce01c904a982fac19c1009180788253c0396093b0540821f4150a08610543825fc147202470167809540492024d08098012c181e0077003c80adc115e0037002980154098604af011f80ad4050a0f5d011280214012200b30014c25bc0051023f844b821f404ba027307ae810bc044a008501a8406de01e20a3d052080c8412560e8b04888346c1502087d05428218412fe0a39080a82c941f4a0b3902e6816d411ee095b00db805bc0492016301218047c04620233828f806e609ee090480dbc253c1502087d03e881e1c150e0c0f00db403ce1502087d054282184150e097f051c82904147a00f303f9816b4202a0323011f822bc059e0249002780a4401c60ebb05cf80acc112e01ab05878244201e7093b0540821f4150a086103e8820940f0e0a87051a828b412fe0a390520828f4129e01cf0078803cc125606b9074582444037205ad016180904047e02310119808a4042e021b0482823dc09ee0be102a8815540bca05c7029e8148c174206af028b8137c0d560273056e83aec174a0ab9015f8013c00aa0605015b822bc05f3044b05b440b0e01e201cf04a7824ec1502087d05428218411aa07cf041181e14150e097f051c8091c059e0255012483b041d7602b305eb801dc00f202b7012e809cc051e0897001b8015409860ead021780894001e009106c9406e60d7200f10540821f4150a086103e881e1c12fe0a41051e840540bfa05fb011f82a8c0b9a02cf012483d5c036f02b705c4822ba01e700f100e78253c127608d503e78208c0f0a0f6300f88084c048e02cf012a809241222057907ab80acc188a1013003b801e40b4e025b045780a3c112e0033002a83d74181a0225004882ff406b20c588048c24ec003601b900db82da4184a0904800fc2a1c15020a850516825fc14720a41051e80c7c05120091000f8211c16fa07d902d680c8c10ca00e30079821ec1d160fa50438821b403960217015980b3c179900f383ec80a24063e0f63006480b3c10c60e8d0587821c2003f0a3d0520825fc145a0a85054082a1c01220289018f808b406be0d95018b80b3c058606b907458007c0b5a059f03c581d1c05f1001f851e829041d1606b90144828b4147205fd00ff80c3c022e00f3000f803ac1d76027105b380c8c1c8e0f388191c28e4147a0d5a800fc28f41e56001f0191403ce0fba00f300a583a0c0fb502c3818f83654059e0a81054380d7c147a0a4104bf828b4150a0091051c83914058607d705a48356c109502c3818f83654059e0e45054082a1c06be0a3d0520825fc145a0a85004880a24147202c301c4803241a420d5b045640e2614720a3d079580e241d1a0d2106ac822b207130a3d051c83cac06460b0f01be83bcc06b20b668191c28e4147a0eef05ae40b0e063e0d9501678391404960249012a8094c062e022d014481f4c0fc2074503c481f7416320ef103f8803cc1276051f0109838dc09d20d4103f28256c02c605c500f48180c09f201ff0019836ac025e030e8048c0c7c129e01cf0078807541c92084703cd821a40ea607fb05be80afc059a02cf049d801dc15de024107b182f440066086f0113808bc10f604f707b583ab41d160f5302a8821c403fe0bee803ec00ac00220a87054082a1412fe0a390520828f41b5e0091003e821dc10fa0847043c820a40fb2031f0144816b41bd2086300758032410f60e8b07d2821c410da027100d6c085c0af100c987b180b3c1c8d007d854382a14146a0a390520828f400fa0bb7042281f54104e0841018f816b41bd20d95041580b3c01920e8b0740820e2019302cf018082104063e0843073983a340711007d854382a14146a097f051c82904147a007d0490824a40fde085d02d6837a411260031006481afc1f1a05fd02fd806b41f4a0aa302e682f3411e6024901258256c013a00ff02ce822ac0573004f05cf4032610ba003102d6824a412420d95018b8092c019206b900d683e940bfa05fb0479807fc154605cd04ad8027401fe059d0455809fe053606888064c092c062e0301042e800c4124209290116823440f8e081b03be824e4124e00fd010983194204a0bb5077d8014c00a2008504ad813e411e603230149816fc0b960af10486809fc05e9007d84f08277c150e0a8504bf828e414820a3d00648249410b607ed0144816b41bd208910075800c405720d1b0767817f40bf60e8b055181734121601cb0138801f4056902b983f6816b41bd208910018803ac13c209df01618248c0d720e8b02fe817ec12160aa302e68072c04e202b9003ec0afc00fa004f0454811740b3a0f9301abc0d5c174102c383f6837a41122003100758391c04d602bf016183df400fa045d02bfc013c115100c984f08277c12720a870542825fc14720a41051e803240f0a082303e78235410c207f302d6837a4202a0897075e803ac00620579068d80c84164a05fd0495817340b6a05c702e0823dc122201cb02bf816c40485) (ReplayFast.packedGroup 2 0xa85000f821841502087d068f8346c0642092b051e829041d16091100db816b40122022502cf803c4129e01cb049d823540f9e082303c282a1c145a012b000c80a44181e02b500408072404ba026d06c98001c03260af100df807041386022900968140c04860905010b8179c0a6e08f68095c25fc150a001f043082a0410fa0d1f068d80c841256))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd290142806240bfe01930121808c41eb6090507a98179c038901938488824ac0fa20787051a82904147a0217010d823dc0a7a06af027182d14034e034301c2404ae12fe) (ReplayFast.packedGroup 0 0xc9c130c094e04af025683d74047e))))
def a9 : List (Nat × Nat) := [(15,0x1fc0f807803841920c105882100fe07903881a00c00570280120080029), (20,0x8c02600b003800c805801e008), (62,0x7f03e01e00c9061030410a0680300140090040), (72,0xb884001fc0fd07c03241820b104c021c0fc07903881a00ae0550280100052019), (100,0x7c03c010007d03c81d80e206802800d405a029), (121,0x3f81f00f007083241840c1058821c10007e03c81c40d006002b8140080029), (149,0xbc03f81f00f007083241820b104202040f207103401800ae0500240100052019), (201,0x2e01560aa04b825011808003f81fa0f807803841ac0d406803241820bf05c02dc16a0b105702a01480a004c024811408703f01f00f207103501a00cc06002c015c0aa050024010807003601a00c005e02d0110070032012005002000c004), (214,0xf807802000f207403881a00ae05002680e006002d), (219,0x3f81e00e106c03241820b104382040fc07903881a00c00500240100052019), (220,0x1fc0c9063821c0fc04e), (274,0x17007801c40d606802800c005e02d), (281,0x1fc0d8068032418808804381f809c048), (319,0x17e07f02000fe07102f015c06e02f), (348,0x12805401a006e03501800bc05a029), (380,0xf7067832417e0b7053022010e006), (401,0x3601820b7058826410e018), (424,0x4001fa0e106f03401740a004f0248114060), (427,0xfd06d030417a0b704c825c12408a), (452,0x2520cd064831410802400a0030010005), (549,0x4a419a0c906282100aa02d0120064010005), (703,0x1e00b603800bc052027), (718,0x13d03901a80cc0550228108044005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x213048680524052e0293014e8071c01c2000300e68092400960893013b8115c04960255012380c5c129e07c9040e8319c0efe0a2d051c8290400aa006f011a8006c06c20359011883c7c08aa041b020e83344038a095300038028419c60e3d005480494186101c580378000c039a024b012380c5c0602094f049d82a1412fe0a3d066b8071419b6000f011d808a409ad023b854382a14146a0a3d0265817e4070a0ebf049a824dc198e0ab107c8806ba046b093b05b480c9c1202050307dc408c600de000300e68115c04960247018b80c04129e093b000d80d6413fa051f028d82afc1dd60f9100e28003c035e022982478384a038b002d071e825d4013a00a104d3802a4177e01b7816a80c42035f0e61013d810ba02930003012580924062e094f027c8254c000e003306d58028419c6005300d7802a4024a014584cb830ea025b0d9500018073404260259012480c5c129e093b0116828b412fe0a3906d4801dc00f200dd0019800d400a6005500e380a7405260af106d082714010a02d30188833cc021a0117008a8113c177e001b04fe8061c02920f53070040416146a0a870542821740492004b044983b540b4e0213012580934062e094f0758824ec12520a81043c808b40f9208d103e38207418ce077f040d81df412fe0a390520828f408ae012d014d8071c053a0293014b806dc039201c5003d836ac1d5a09c5004280b4c016e00b5067980434022a096b04b38027c12020105027b82efc1a82014504794071610f2005500378071203930a41051e8131c171205b302fd4071610ba024b0109840940b4e0253049d824a410f2022d03e481dfc08aa044f020d8006c06c209fd052e8146c0a3e0d4102d9839fc157e04e904798180c1202095b00b180274014202f1005483c3a036f093b04bf828e414820077003c800cc006a0ead002a8335c05a60cdb01888045c08aa044f020d8107406c209fd075f833440a36051f049a82afc1989012d854382a1410ba024900258224c08ae0a35076a8169c04960317049d82a0410f2092903e4823440f8e077f040d81df412fe0a41051e80374036e05fd02fd807fc154605bf062782e2411e602d101698135c12b6048f05d8802741f3605e500378270c19de012d0480406de12fe0a85054381df4103607c70468824a415020879042e824ec01ba00e101248012c11260457051a83b540b4e031704a7828b414720a41051e8131c099601b704ba82664004a04f90019836ac19c600550274836840a32051f00dfc27f41e1901b78449809241276085d043c824a40f9208d103e381dfc1036077d00d7801ec1736003704b38258c17ca0901020d839fc14ba036102f280e1a035f024b018b801bc204a04f904a982e3c19d100dd812580924062e094f003b801e4006604f904cc8255c020a0ce90048c02ac013d001f803e800ac00220a87054082a1412fe0a390520828f41b5e001f04928216c10ee0b7b004881fb40b5a0323006e8346c1d9e05fb074583e940b9a0fd304fe83e4c06fe046507e640376115200e303f6816b405120b7b006e8248c0d720e8b07d2817f412160fd300ff8072c09ee05030159823fc05920fb8806ec22a401c6004f03f680a2401ba0891023282c3c1f26090b000e83a34030b02c506b9403761c8e02bf05cf402460056001f049280a2400fa0b7b000882a0410ee0a85042d82a1c14820a3d06d7803c401220d1b076783a2c01ba05ad07d2817f4030a0fd300ff8224409ee05030025823fc0327018307dc40376003e0daf0008828f4148209250015801f416f60091076783a2c12160d1b00788073c129e093b014482a0410ee0a85042d81f140ef60a87051a828b412fe0a39006e80af4057e02c10162840141ffe004b003b801e403260ff50448800cc00aa043b00a583684094e04af0256834a40bfe01ff00d9823fc046e01ae80d9c24ec0bbe0b6905c48006c070a034306c9406be10ee081703bc8233c0f8608ff02f78259c131e0e0d005940376003e0daf0008828f4148209250015801f416f60091076783a2c1216031b068d803c4039e094f049d80a241502087705428216c0f8a077b0543828d4145a097f051c83c44056a0891013981234030a059f00c98020401ba0fff07fa8115c029604a70256834a40bfe06ab0358807fc155e0b4502f780e14068604f706c98006c064e0443021b8069e158e0f9080c9c2244091a0e8b04858253c16f6092503e281dec181e0077003c822a4006e0055022b8052c036a042f021b812b4170a044506948294c1f2a05fe80c2c3a2c16f6092507d2817f40bf60fd300ff82a8c09fa04f70281823fc0bde0fb905378061402960ff48048c03c4039e094f049280a241502087705428216c150e0a2d04bf828f405660319015e80afc058a02cd08028012c00ee007907fa8224400660055022b8024403260fff02d68069a03270a81043b82a1c01e2094f04bf801e400a60a85042d801dc006a003300258224412760925014481f140ef6081703bc8233c0f860a41051e8064c124606b900a58129c095e04ad0694817fc188e01ff011a8313c1fd602db016e82efa01230891022b824941216009102d38069e06b20f9880c9c24ec124a081703bc8233c0f860a2d0520813e417760237011d8313c11fe01ff0079c13dc0aa1009183e18233c102e093b03bc830341122092504858169c17fa001b07cc4007e00fa002b000882a04150a097f051c82904147a0daf000f8218410fa0d1f007980c8412560e8b0488802440fe605ad080a83e94167208f700c98090c04620905027b83d8203270a850430823dc12b60a81043e81fcc064608af002782a1c12fe0a390520828f404a6024900b182e7c023e0897028f81194025709fd01be40246003e0a3d052080c8412560e8b04888072c1a360d1f049d82a0410fa0a85043081f4411aa07cf03c38208c0f0a0a8704bf8253c01e201b702d68167c01220225009580af4059602bf016080b341ffe101300258303c00ee0079015b8225c115e003700198014c0325) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93b0116823440f8e081b03be828b412fe0a390520828f41b5e0927010980414121a0003009680524052602970054801ec1b560ead01f482714010a02d30480802dc016a0cf3027b80434022e011504b582efc1e42014d026b8155c0aaa05f5031b82b2c0a3500a98494825fc150a0a8703be8206c0f8e08d10540821e410ba022d0758824ec124e) (ReplayFast.packedGroup 1 0x82c3ab405c602e105df402a6003e0011054382a1410ba0921049482a0410f20d9501248012c1126002b013b8115c0496024d04a7801f41d62))))
def a10 : List (Nat × Nat) := [(15,0xfe07c03c01920c206081e40d00600280120080029), (72,0x2580ac03600f006002f016809c01e00c), (84,0x3f81f80f807803241840c104001a00c00500240100052019), (110,0xb883f81580a804001fc0fa07603701b00d0057028010807003001780b405202200c8048014006), (121,0x7703781a00cf064823810e04e), (130,0x1fc0f6072033010805a029012808803c01c009002800c004), (149,0x6c031c1700a004c822010e018), (162,0x17e07f02000fe07d03b01b80cc06402100f804402100e006402400a), (164,0x2e20fe05602a010808003f81f40ec06e03601a00ae055028010807203001780b405202200c8048014006), (194,0x17905b01fc0ec03801b80bc052016), (201,0x9483380fe05e028013c08c02f), (211,0x3b41580a8052821c05a029), (215,0x7e03e01c80d405e02e016a0a404a01f40aa034), (217,0x8c03841be0dc06783241820bf05e02dc16a0a6050026012408c045022010e05802b80e0038019), (219,0x17e07f02000fe07d03701780b603e), (223,0xfe07c03a41ac0c705f02e016e0a604381fc0ae036), (228,0x3841b00d506082fc16e0b104e0248114060), (282,0x14e07c032414c096047022010e07f03c01780a002f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e10426822dc14fa0a8305778219c06be025507dc8226409fe0afb028f8146c13e20abf00fa82d2a00270007045f822f41186031f045981e9c1162080103af80044145a097f051c829041b5e094f00788004c039e01d5072482c9c10ce02bf016680b3c00f20077053e82f3415de024105e882134042e0213010d8083c116e02270117800cc116a08c107b58171c20b60345045c82d2c127604f705d382bc417ba0139000c834aa00270007045f803c4129e08bd046180c7c116607a70458820040ebe0011051a828b412fe0a390520828f41b5e08bb02cf805a41f4605e102f1822dc04560aef012380b3c04a6025501248004c164e0867003c801dc14fa084d0025800cc006a0881003e8315c174e008100e9822e41ede0bff05a5813f4096a03b105fc8350402f2017f01ad822d412d6096f010b804fc02c6101d010240206117e02b3069a80a1c17b9007d84a0801be128a01788009c25fc117e08bd018f822dc15de0249012a822ec01e2094f045981e9c1162080103af828b414720a4107dc813fc0a3e051b055f80f240c2e0c0f003c82be415a20899058383684174e093905a54001e00220a390520828f41b5e0a810543800ac000e08e303b381ebc11ce08e10435820cc063e028901168075406be0d9503f182274062e02cf022e8004c11ca06b9003780c8c06b201d101c080acc01d6088501978052c171204af02da8311a00df06b903f18117411c60b1500378236c03960e3305eb809cc110a033302468358c0295006f83f1816a41ed1001383f181174150e08330471828f41d420e8d019183da411b50007801580044150e0a81051c82904147a0daf003e8001c176e08450414821041636031f014483654062e02cf01298004c0faa05ad0191820b40d1201fb00ff820dc0c0605fd027b8133c0d72051f06d280dec10860571073b4004e150e084505db82a041052022d042080a24063e079503a682904147a0d9107ab803b4105a082b028282a1c10820845014482edc063e0e4d06c8803b410560d1d07ab820b41e5201cf03ca81d34150a08270540820a4146a0a390520828f410860ed1010983d640b4e0ed5077380724003e083504ad8058c09d2051f028c813f40025001f82d3816fc1a8204dd0595840bc002709ff00df4001e00fa002b000882a1c15020a850516825fc14720a41051e836bc003e09210494821e410ba0eb1000381fbc0b5a032304558004c0d720e8b07d2817f411e60f4f00ff8085c09ee050305e68240404aa0fb88009c24a40536087900878013c0fde0eb1049d82484045a08d103e38206c0efa0f8d04938365416fe03170124809340d12031305cf801ec183201ff016880b4c11260ead048082c3c138604f7029b83d3a000f007d000f83ac412760011054282174150208790494820741242002b0543828d4145a097f051c82904147a0daf013b8004c0d7e031d07c683a2c121a000705e680894042e021b047983e940b8e053d02d68167c0bfe053f028b8143c09be01ff0556801bc01d2089302468052c17be06ab025682b6c15ba05ef055c81524138603b3017c8181200df021704798086c12520f8d02e3814fc155a053d027180734063a06bf043c809dc129e0eb1049d808b411a207c7040d81df400de089300258002c00620081005c8033c1d120d9300138006c12ea096f0193833841be20cfd0058802d4060e010d004a8031c019a02650140802fc0d6a04210211802a615b606928037c085c11e6021b02e3814fc155a092900ff814f409be04e301078253c1d62093b03e4823440f8e081d03bf8206c0efa048d00a582f7c0d5604a7025682e2415b60add0084817bc1312038501a182ae405be09c301d982bc41d5a01b304a98337a000f0a3d0520824a41f1a0e8b048680c740d7e0a870540821e404ee094f049d808b4150a085d03e4823440f8e077f040d81df4146a0a2d04bf828e4048e02550124809340096089302468052c094e04af0256834a40bf605ff02d68167c03fe00a900a680a4c052e03050084806a41126025500e68253c12760a85042e82a0410f207c9046881f1c0efe081b03be828b4147200550037808d4003600068084c085c043608f305ef814fc0d560aaf056d802ae15ba06928003c091c1e3204ad02578092c049a0a810542825fc014200850041802ac1d4e01c504a98001c013a0ce302ce80422038b0cff00e282efa014300a100e3c25ac016501c58542828d412fe0a3d04c78261c1712010901c280d0c013a002d84ba800b2029b0a3d051c825fc145a0a35054382a0410f20a85042e8091c04aa02490494809dc0096089300a5802a403fe077f03e48129c095a0d2902578093404ae03170486807341276022d046881f1c1036077d0186805341b560c190058802dc1202096300418177c17120989009682efa029b0259012a82434039a0a81043c828b414720053002a80534046a0189000d807020153092900ff81dfc0f9202770253812b41a52004b04498123408ae090d00e68253c00ee007907ff800dc00aa01b3011a817bc088a0a5305c282e62002700110543800ac003e09290540821e404ee094f003e83ac412760921011682a1410ba07c9046881f1c0efe081b03be825fc14820a3d06d783654062e024701248093400960893005481ae41d16014b04868129c095e04ad0694817ec0bfe05ad00ff80c3c06220293014b804140026014d00d4c01ec016e0085075640536121a01cd044980954048e094f049d82a1410ba0a81043c81f2411a207c703bf8206c0efa0a350516828e4148200550037808d400360f19009280824042e021b0107823cc15e20eeb029e4049600de01cd051e8052c091a024b012b8091c129e0a8504bf804b4029a095300038027401420ce3071e826a4010a012505dc4053619fe0e0f04d480422025b048d051a828f4131e018704da80b94171206b101c280d0c0ca601a88009c0734095a0929046881f1c1036077d000180b5c05aa02d3078f8004c1e2d010580e68253c00ee0ff907ff800cc0209) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8183ef8154c1ab1001d83ef816b40f520b4b004082bec16620899000e8163c161100958461822fc051207df045e80c7c1166022d06ca80c5c059e025503448226415f6008105a5824ec20c20359079780c9a010308bf019980cd4110208b900e582f5a003308bf045e8230c063e0a41051e822cc0fbe05ad00b4828b412fe0a39045d80cdc1f46) (ReplayFast.packedGroup 1 0x17f05ad045f822f41186031f046081b04042600c902fd82ecc110205c5045a80ce412b60b3100b1827f42031))))
def a11 : List (Nat × Nat) := [(3,0x1fc0f807803081820680300140090040), (9,0x3f81f00f006101a00c00500240100052019), (12,0x1fc0f807803841800b103401800ac0500240100052018), (14,0x5e01f00e106f83241800a0044021810006802b8100052018), (15,0x3f81f00f4070835419a0c905f02e016e0a0044021c0fe06002b8150090036), (22,0x8c02600b001900b005001a008), (55,0x14e06701b80bc050027809c01c007), (62,0xa703380dc05e028013c04e007), (64,0x2fc1780a704a01fc0f806c03241800b7050022010e07103401780ae05002000c005a018), (74,0x1fc0f807803601a00c0050023811006802f015c0a004802000bc052018), (80,0x9704b015c0ac03701b007c03001780b4054024), (84,0x3f81f60f206d032c17407a), (85,0x3f81f60f5075036817407a), (95,0x5301fc0fc07c03c01c20d506803241800a004c822010e07603401800a004802000b4052018), (130,0x12808c02a013007f03d81c80d006602b815408403801800b405202200c8048014006), (146,0x5c42000fd06e03501820b705a82c413009204502100fe07c03d81c80d806602b815408404001c80d005e02d014809c04401c00c8048014006), (150,0xaa04001fa0dc06a030417e0b705a82c412408a03f81f00f605b02c015c0aa01c), (227,0x9702b80dc03e01800bc05400d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa87054082a14140609e104ef8033417ce05c3030680724028e04d7004a8262c016d0187811681aec14f6045f0550817ec0bfa0aa3000f82a1c150a0a3504bf83e8c140609e104ef824e4061e0689008b8045409ae00af004a837d41076090704a7803c400ee016781cd834da015f0827042b81e5c109e074f03fc8253c0bc20853007882be400f20ba70029802bc1b890095835d829ec154205fb053382a1c15020a850516817f415460a0304f08277c08be00cd05f381834028e0b33004a802de14ba0a8b005b4051e13c601d7039680e7a019b083900258222a016f0a0305508278413c60be702738181c0ce2051f022a8114c076e0587039580dc2012b0a7b052a83174094a088d007e83cea003f09e104ef8134409a6001b853382e2200270daf0008828f414820a3904bf8001c117e08bd0461822cc063e0013041782a0c164e084d06ca80c5c059e001703ef80cdc0b5a028900b4807fc0d120899057d8118402ee0b4b019982f1c11020e81045c4005e000e08bd0461822fc063e00110009820bc164e0d95012c8093404aa02cf012380c5c045a0a830426829fc116607a9045882004145a097f051c829041b5e009501448073c1b220f2907ab8393401da0899044083474002e093b04ee84184074e0da101938006c06c20359000f8169c11720e8d012e809b41182010900a3807ec03fa01f7045b80334021a00830189802dc05c6014d00ff815440aae09c306bb405361a22006880a3c230c189e030f00e080434022a09b900664042614a20485020d82e14086900cd83d381ea40ec2075f066e831a4100208030660831b418ea08b106578328c17e20c770658824bc19060cbd0643832dc1936092d05298336c19660147066b4007e002e0007045f822f41186031f00088004c105e0b2706ca80b3c1b5e009507ab8226412760a390459808b404aa1061051680e9c064e035901b08006c1b42028907268364401da0881068e83ca4039e025901298091c062e0a83042681e9c0f52076103af8337418d2080304588200414820a3d00b48147c0a3601ff01e18313c061e01c104ec80434022a09b90660831b418ea001f0746809b4118204b900da8177c017f0bf1064d832c401030c8706414007e118608bf014480c7c03fe0c4f04dc808b4061e011700868276411020d1d044c822cc0f4e08b1045c8007c09d208b5010b8256c02c6016707738274c118201b505f8832c419060c87064d82aac155e018d017580ba2002f0007045f822f41186031f00088004c105e0b2706ca80b3c1b5e00950144839341b2200ed0440834741eae089907948073c04b2024d012a8091c062e022d05418213414fe08b303d481d84146a0a2d04bf828e414820a3d05a5824e4071a0d37045c83a3404ba026d0460806d4010205ad02cf8005c189e00bf0066817cc0bbe05e5000e4005e169608b1065781e9c0f52076103af833741006080100fe807dc02120d29000c8044419b60cd5000b8251c12be0f190659832dc02730cbd0497831dc01d60ca28088c31f412620c6f065f824b403620b908084c1e9c0f52076103af83374100608b104008293c14ae0c9b06438320c196200e3066d83354002e094704af83c6419660cbb0636831d417e200eb80868305a01c70c7b063b824bc197a092d065a83604197500bf85a5822c4195e07a703d481d840ebe0cdd04618200c1002030f00868045c022a0ca3063b824bc197a00bf0694832dc0032092d06598336c19aa001704a383c62017f07a703d481d840ebe0cdd0401822c410020a4f052b80e1c06ce01c100c38326c190e0c83065882fc418ea0c6d065d824b419660cdb078c8251c19a90081845f8230c117a031f06ca80b3c1b2200ed044080a241c9a0d1d07ab822641e5201b5049c8073c04b20255012980c5c045a07a903b0805a403fe0c4f01878045c022a00bf0040800641f5e00cd83d3822c41002075f045b8259c1dca017b080480fb2010308bf018f83ca41166058902ee8178c0102051e805fc1ea40ec205c70694822d418ba05e5033240256117a08c3045f80c7c164e0d95012a8094c059e031705418213411660a2d051c82904147a08bb02cf805a41f4605e102ee8178c116e0fb9027f8147c0a3603c301e380ef401020b4b06d0807ba010308bf018f81ea40ec204e10273827c409da08b5045c8085c12b6016300e98395403be01e3069a822041182089905cc8106c003b0a5d000cc127c201d00138003822fc117a08c3018f822cc116208010008828d4145a097f051c82904147a0daf000981f7c0b5a0169000c80a2403fe00950433829f4109a001d05e682bbc04820bd107b18085c0436020f045b8089c118208b502f08416c0b8e053d045c80d140a7e04df00e582d2c0a8e093b028d83c2c1a460359044c8038c056602cd00e0806f403120ef8800ec001c00220a3d0520828e4145a001306d7822cc0fbe05ad000c822fc117a08c3018f805a403fe00950433829f4109a0b270144828d412fe031701678094c04aa0249012580074127609dd00408226401c60ebb0159806ac117200bf02e0817ec01d600cd0115822dc0bca04f7028f8350409d208b5010b8256c02c6016704d981104129a00fb8019801da019b00110520828d4000e08bf045e822cc11860daf0009800640512031f051e81f7c0b5a016900ff828e4145a00950433829f4062e024b0167800741276097f04268095404920081044c8038c1d7602b300d5822e404a600bf02e0817ec01d6065104ee8093c164e08010401822c4195e0c7d0498831bc197e07a703af80c3c062a011104ec8033406720b3102bb80d5413fa04dd0272813a40a3608b5030b8085c12b6016304e18059c136a09d30220803461d5a0b008066c22fc113200e304ee81f7c0b5a07a703d481d840ebe0881023c82c0c00620b9f058980dec19ae00d101aa80cec06620cdb0066803ec172100eb84268230c063e07a70458820040ebe02ed010980bcc04b606a3018a840ac044e02230063c256c1f3500bf8459802fc0fbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x907041c820340ede08c903db8178415f2026e805bc29ec154205fb02fe82a8c003e0a3505018278413be0d37076a8072409ae0bb10214829ac08a50095835d829ec08be0aa102fd817f41546001f054382a1412fe0939004a8209c10ae07f9042a82124129e0af9003b817840b7e003b024e8214a012b06bb053d8117c154205fb02fe82a8c003e) (ReplayFast.packedGroup 1 0x12b045f0550817ec0bfa0aa3000f82a1c1502097f07d1824e4045a0d95018b8095404920187015780a9405160283014380254016e))))
def a12 : List (Nat × Nat) := [(9,0xfe07c03c01840680300140090040), (11,0x1fc0f807803080d00600280120080019), (12,0x1fa0dc05a828013a085), (13,0x6e83681820bf05e82dc12408a), (14,0x1fa0dc06d02e816a0a004f0248114085), (15,0x2000dd06d03041700b7058028010a040), (64,0xd8c677), (74,0x10007f03e41e00e106c03241820b7050021810a08003f81e40e206803001580a8050024010005e019), (87,0xa704a01c20df06482b015007903701a00bc056028012007e03001780b0032004), (95,0x62106d03081800ba02d010808003a), (99,0x4b015807203601a80cc04d02100f005a0290110048014006), (102,0x9403501680a8034015005a019), (104,0x9402a00e406a034019808403801800b4052022009002800c005), (113,0xc9459305d0288138022), (117,0x12e05701fc0dc03b01800bc05a00e), (125,0x12805401a007003001680a4010005), (132,0xfd07a03501760b805b82d41300920420154068019), (136,0x326164c1740a204f027004401e), (156,0x64c2de84b81740ae05101fc0dc03001780b404400e), (166,0x2980e406a0330190084036014009c044006), (179,0x3541920b5046022010a025)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf057e8212a019b00cd02738147c09fe0fb90732807be009608888080c094404a602cf018b80c04045a09390046829ec0d7601d103b2820140f5a08c5046e82274037a010f014582364061e010104b383eec03f20201023382cfc0c0205fd026882394153e048f024483fc411ae08510108807ac1c4e095b0133809a4163e0e6f02778236a0203089d014580394020201d300c48221203a309e104ef8023414f606bb05508280c0bfa05fb07d182a8c01da067b028d82f9c0a3209ed02708290c12d2054b053680cac1f42040f039d8073e09aa01cd8533817620203022d049c8023414f606bb00e681d94100a07ad04628237411b6089d0442806f41d52010f007280a2c11b208e5018783fc41f76026b00fc808040c0205bf046b8389c02020bbf000a8018600c200d880e6c023414f606bb05508280c0bfa05fb07d1803b40cf60be700ba8228a01db0aa304f08277c09a204d305ca8299c18160a6f008b812ea00d300130046829ec0d76045f003480afc059202cf06ca81f0c119e08e103bc8205c122a0b7b0550806f4127205fd02fd823fc1f4605dd07dc8007c09fe097f054382edc129e00f1057c801e4012f0ba70583402360b4205ab046e401a614f60013035d801a4162a0b8105bd82a84037a099f0116836540bfa05fb05bc80c04062e0253012a80924049a024f07d18259c1f72017b04d8813fc12a2009705b38023401da0a85054382d241636094f00788373c15f20079003b82c1c00660ba703c681d0c149a09ea8076c117c14f606bb026882cfc09120d2105a48079c042601cc8046c074c16ba00ed013880aec05060287004682a14150e0b49009ec012c1635008d85ae809c416f209670116805ec12a20b81058a83ee409fe09b104cf8117c14f606bb02688134c095604af060c802cc0622099b003e8275c137609af0583804f402aa0d1700e782d24011a0dfb024a81cdc1a420e2700a84073e04e20043007f83e0a012f06bb053d82c54154205fb022f82ccc0b7e05c5069082d940422009705ae8073414720a85028f82d2409d20d2680e6c117c14f606bb02688134c091e04af00d9c0bd4055a030e804bc34840422026b07b68389c16920103004ac2a1409a10069822f829ec0d76093904ef82784012a00970470823741b2a0301018b809540492024d0127801a403660a87061081344167e085106fa8123c11ca02130300809a4039701e7017a406ce133e08c503d6820140eca09e104ef829ec1066094f007882be400f2007700298072c14820a8502fd80efc10a201b304724072e118a07ad040281d9414f604d1059f837d4091208e50300821440367026900f380de200d30a7b046e806f411b209670116823140f5a080503b28074c110a00ed013880aec051602830143806cc150e04d1026982e54095604af025683a74183201c507d1817740622017b003e82e2413a60cf902488126415e200690428800d41f0501c58300817f41a520a9f04728235c038301030713406f61536055c80d9c267c118a07ad040281d9414f6083304a782be4009600770428800ec150a0dfb05788134411ca02d30103805be092a02fa804bc074c13c209df049c8117c14f606bb0550817f40bf60aa3000f825fc150a0a8105438025c0f8608cf05db81de4102e085b048a803c40bc205e3047f808dc12ce00cf06fa80efc09ae0923025782e2404d201e702e480aec11e2028301438256c043a008507f580bfc02de0183005c80bf402c600b1008d83a62010b021d04b3808dc138a008501698050419e200b28067c29ec1122004b0138800c4019e0f83007e803fc124604d70253834a2012f06bb053d8117c154205fb02fe82a8c003e0a87054082a14146a097f07d18278413be093901168365406020317012a80924012e01b3015780ab4054a028b014180a1c037a0827042b81e5c109e074f03fc82be40bc20ba7029a8214a037b06bb053d8117c154205fb02fe82a8c003e0a87054083e8c140609e104ef806f4107605e106fa80efc1cca04d70421813fc171201e701098147c0a36033d07b6827cc0cee042e80dec08b414f60aa102fd817f41546001f0543825fc1f4609e104ef8253c1b9e0af9003c801dc00aa01bd03b881eec11960ead00e08129c095e04ad069480c4405a6091880e0c278413be04d70227806fe14d60bb080dec00d4045a0a7b0550817f40bf60aa307d18278413be093902f0837d4077e04d705c4817240ba2049d03d981dac118e03790481406ce04920255018b83e8c14f6030f008b802bc09ae014b06fa81dc40f76080f0465820ec123200f1057c8000c07d5009781268092404aa0257012380c5c045a06bb053d82a840bfa0fa302fd8280c03a6093900a38042c055e02ad015280a2c0506028700d88253c1b9e0af9003c806a400ee0055042b81e5c109e074f0424802bc00760097000580c4415e20bbd0013406c61f460a030550820ec105605e10732813fc0a3e04e10276820d4035701e307c4406a60492025507d18373c00960af9044681d5c1106079f05d3817841b86018d87dc8222202170fa300e980c3c062a00af0085820ac01da0189813880aea02170aa100e98253c01e20dcf002582be400f20077015d8223400a6003504ec809a40bc2010a80a3c280c154209e302b982f9c17b2060d039880e7a012b09e104ef8117c14f606bb004a8238411ba08db06ca80c5c04aa024901268092c028e0a41054282a1c0bfa05fb0428820cc0b86004b00e482214030f0df5026b4051e045a099f046e823140f5a080503b28278413be0939053d8134409a60ea90255812bc11ca014702fd81804153e0a9b07d1817741bea08d7046c80c3c17120885010883ee41832028b01438124409320e9b04a2820cc19f20ea300344051e14f600b782d98007a012b09e104ef8117c14f606bb05508280c0bfa05fb05518007c12fe0a81054380254176e091504858253c01e205e102f18197c09ce05c3047f8147c03920a5d011b8259c0b0e04d7054583f2c08a50095835d829ec0129) (ReplayFast.packedGroup 3 0xaf80f3812bc0ad202870187401a60026008d053d81aec00d200af058a82dec162e0aa106ca80a2c0bfa031707d181a22015f008d053d81aec015e08e1048a822a403a201bd00a3c039412fe0a81054382edc11fe094f0085c08dc0203096707e5402be011a0a7b035d83654062e01010520828e4146a0a85054082a1c0bfa0fa300fb806f4015e08d9044e8033605160f9c8057c1aec14f6008d02fe83e8c0bf60249012a80b3c04ae031701168267c127200af00fa8033402160147015780ab4050e01a900d8407de1076035f0452407d608ce0fa304f08277c1272008d053d81aec037a0df5026b8045c061e02af014580a1c105a089b03d181d6c0ffe08a1057c81512019b01bd0066402be1f46))
def a13 : List (Nat × Nat) := [(48,0x13605b01d807c03801b80bc02c007), (52,0xfe07803841840c104302000fe07903401800ac050024010005e019), (66,0x15c07f03e81ac09e04d01f00c005e02d), (70,0xf907083640ac048), (74,0x4001820bc05c02b4140040), (75,0x3180ac048023810804e022009002800c004), (87,0x17e0be03f81f80dd06082fc16e08003f81f40f207403881b80d806402f0154084022009002800c004), (91,0x4001c20dd06a83041700b7058028010a040), (102,0x17e07f02000fe07902f013c06e02f), (103,0x8003c01c20dd06082e016e0b4054027812408a03c81c00d005502000b4052019), (118,0x10007f037c1ba0c105c02d81600a004281fc08002f), (128,0x5702a00fe06e034013c07003701800bc052008), (133,0x2b815007f034013c07003701800bc052008), (158,0x9402a010c08403400d405a019), (163,0x3c019c0c105881fc0f207003400dc05e019), (183,0x2f80fc06082f415a08003e81e80e806c), (195,0x8003841be0d706082f81700b50500248114040), (196,0x17804001e40ec06802c0154070035), (198,0x14e06702d00fe05e028011806802f), (213,0x2a80dd06a01e40e8055026811006a019), (217,0x5f82f80fe07e03e410007f03e81e40dc06c02f017007c03c), (222,0x4001c20d806b833c140060), (223,0x6f83681820bd05a825c12408a), (224,0x2f80fc06e82f410007d03a01c409a035), (226,0x2f810007083781b00c805e82e814009e04902281000740388180090035), (229,0x17c07e037410007d03a01b00aa03c), (230,0x3f01ba0da06a033017a05c), (231,0x8003f01ba0da06a03301820be05802800b8040), (247,0x12806702d015006802700b4052019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa81047081aec14f601bd046c808ac0bf6020900e8c2a0403a10229835d829ec011a08dd00de82364051600e50470818040bfa0a9f046b808a404630467023682214106609a5057780924160602308114c2a0411c20229016783de2030f08e1011582274051600e5053d8004c0d76099f06ca8043c12ce03170124805d41f76031300fc808040c0205fd052082a7c11ae01870236820cc04db094f06074061e049a02cf044e803940eca07ad066e82314100a0a7b02688134c172a02290533812ec01660a5704d78326c1a620c870648832ac01c60bf1066d831d419ae0c6d04a5832ec19d2099906594051e13ce09e50046829ec0d760aa10500817f40bf60fa300a3809b412fe0a85054082a1c108e0865043b821cc1052028b00de813f410de051b011582bbc0cf60317012480c3c0096011300c38218a04db0aa307d182804154209e704f28023414f606bb01338245410e60efd052182994181604d3033d8146c04d70501027b827fc1dc10147804681aec14f60aa102fd817f404d609150454806f4028e02668135c1aec14f6008d0550817f41f4605fb049d8267c1b2a0317012a8092402ea08a5044d81e8c0eb607ff00de8099c11420a85054383ee41096082d04a7803c400ee00790019809a6174e04b48133c2a8c14020aa104f38279414f606bb027e8178c0a36067b0132c1344172a01b0812bc24ec011a0a7b035d8117c0352001b0520828e4145a0a8702fe83e8c04ae08e104358237410660d9501b4806f401e202550124823641dae0f0707dc4095e00360a870516825fc147206bb053d8117c0352008d012b821dc10e6082906d0806f4129e00f101da821bc00f2025d812482bba04af06bb053d8023400360a4102fe817ec15460a870516825fc1472045f00d48277413ce09e5012b82454176e0da101b48197c037a04fd02f18253c01e203b5047f8147c0a360593003c808dc12ce0abf02b1802e401620fcb07c78045c08a605c9070f8135a04af06bb053d8023400360a4102fe817ec15460fa3054382a14145a097f051c8117c127609e704f28365404aa024901268095c0ee207bb04078232c10ae083b00258253c01e200770446801e40066003701da82e9c096a04b702f282da409ee0bb1028d8135c0cee0445021b4095e1546045f053d81aec1b420369032f806f40bc603b5012b820dc04b7094f012cc03c400f1025780d48279c13ca0967060c8308c022e0453026b80916151601b1853382972003706bb053d8117c0352093b00468354409a604af000d828bc14760a9b05508236411c208dd011580da40cbe01b104358259c133e0d9507d180954049a0fb900588142c03a703b50193406c606d209e704f2829ec0c0205950057c299c154a0b88800dc279c13ca0a7b02fe817ec1546001a8034c004c011a0a7b035d801a4015e01b1058a82e0416fa0b7b058b82a84037a0a810145817f40bf60b7907d1808ac03a60aef04b8826941636046d05028184c09a6051b02598090e09fe0b2c80e9c0a2c01ca0a7b035d80c04062e02cf012480c3c022604d502698119c08da0b5d058d8012c1692049502498348404d602bb07138074c04470b8b05b2406c60026006900578023414f606bb049c8277c13c201b10470821ac11ba089d0540806f4051608d901158088c153e08d7011882cec1ef209a50236820ca046306bb053d8023411ba01bd046c808ac051600e50540823140f5a080503b280c5c04920231030083e8c0bba05e3018780c54022604d50269837d41742046d044282394106602d1016982694129e0079003b8379c047f0059011dc00ec15e10231812480b3c0602028b007282a0414f606bb01148119c08da088504198012c134a094f003c801dc10a20de7002c800ec046205cd07da808d609260fe08118c23140f5a080503b282394042201eb0135815a204530a81053d8134c172a0db50258834a411b608e500e98089e04d202ba8111c23840d760a7b004682374037a08d9011582a0413c209df02fe817ec1f4605dd00fa8082608ce046d0442820cc134a0aef018b80924061e004b0089821441d6604d480d8c278413be00130034802bc011a0a7b035d82a840bfa0fa300d8825fc150a0a8105438211c10ee08730432820a4037a028b0437808ac15de0317012480c3c0096011304318119c030d01b1800981aec14f6008d0550817f40bf60aa30501801a4015e01b1043b82454115201f500de8039405160467033d823fc11220be7028c83ef4121604ed04918074c04e201e7015d80b2c1f1101b1835d829ec011a0aa102fe817ec15460fa30501802bc036202090439807d408da067b041d8146c0a3209a504f682bbc1486020f82a5823ea041306bb053d82a840bfa05fb05518280c13c201bd02f1807f403ea046d033d8146413da04e1052183e84040a022b041b83ec4040f09a505e64081604820fd50122407fe0422084280fec277c10de0aef04b88268c06560fab0423406c60d760a7b004682a840bfa05fb055183e8c140602cf00d8821cc114a01f5007280a2c08ce067b044682f9c120e01fb80e98062203630255012b81aec14f60aa102fe817ec15460a0304f0806f4036201fb00fa8119c0cf6051b05f38146409fe09ed0270813b41486096907d082d8411d209030444807ac04d60f8880fdc074c059e031704f08277c10ca086f007280a2c0456030f015d8044c04d20f4280d8c0954062e0a030550829ec0d7601b100fa819ec0a360be7028c813fc11f209ed0115807de1c9e0a4280fac278413be01d182688134c14ce0c0a80d8c280c15420a7b035d8219410de08710145808ac17ce030f033d8044c09a500af8046829ec0d76045f00d4821ac015e0b7c80d4c2a04095604d28057c278413be0939053d82a84140605fd02fd83e8c1546001f04bf828d4150a0a8105438211c10ee079b043481d4c0ff608730414806f4129e00f10437808ac15de0301018b80954049200790025801dc00fa086301cd800d4077e0df5069b821ec09ae08710109809a4015d) (ReplayFast.packedGroup 3 0x104c08b412ce017b04a883ee4035200e5008b8135c0d4e006705a482d9c1a4201070109809ec0395006780d48277c13c2006700c3403961f7209b1011680c3c06220c1904e58276c01c90187826b8091408a90067849c8278c136203b700338266c00aa0b0703c982e9a028f06bb053d8117c0352008d0550817f40bf60aa307d18007c09a60b8105bd812bc0cbe01bd01168365416f20317012a80934061e031107dc8306401ae09cb04ed826c409fe00e5803e80a84054e0b068034c004c011a0a7b035d801a413d209e504f3824ec13ba025700a38238411ba089d00de80394051608d901158061c10d60a81011483e8c0bba0209054f8235c0462026f8470829ec09a60f79008982cba0413))
def a14 : List (Nat × Nat) := [(13,0x3e41e00e106082dc16008704001fc0d006002b0140090040), (51,0x2000f607303741b40c606082f81700b7054028013c086042815809004702000d805e00a), (52,0x3f81e00e1061030410007f03c81a00c00560280120080019), (87,0x6e834c1820bf05e82dc12408a), (114,0xbf053825c0fe07b033818c0ae04001fc0f007102f01580a004f02400f806c02f), (163,0x3f81f20f007083241820b7058021810007f03c01a00c0056028012008002f), (195,0x4001ec0dd06d030417c0b805b829814009e0490228080036), (212,0x4001820b805b82bc140040), (216,0x3741b40bd05d027812408a), (232,0x2000dd06d03041700af0500248114040), (233,0x6302dc12c08e044021c04e006), (250,0x2000dd06d03041700b0057828010a040), (251,0xa7034019c0b0050023011006e02f014009e046), (253,0x17804001e40ec06802a80e006a019), (254,0xb803c01a00ce05802b814009e044021810a08003f81c40d002e), (255,0x1f80a803881b409a028), (258,0x2e00fc078033015008003881b80d0050), (259,0xb803c00fe07103601a00a0029), (260,0x2fc17c0a704b82000fe07b03d41cc0dd06d035019c0c606082e016e0ac054028013c08604001fc0f007102f01580a004f024010006c02f), (263,0x1be0d6063823c0ac04e), (273,0x1c20dd04302100a804c), (275,0x17804001f40f207603401600aa038), (282,0x8003f41b40c105802bc15a0a004e0248114040), (285,0x3901a80cc04201a80a404a022009002800c004), (287,0x72035010806e035014809c04a022009002800c004), (289,0x1fc0d7067032418e08003f81d80dc05e028013c07c00e), (300,0x12805401e40d00300148098032008), (301,0x9402a00f206801800a404c019), (302,0x9483c010007f03881a009e030), (306,0x4001ba0da06082e01600a004f0248114040), (307,0xf9070837c1ba0d806b83241820b004381e4090040), (308,0x64821c0ac048023810804e022009002800c004), (309,0x7f03c01920c705f02c015e08e04381fc0e202e), (310,0x9402a00d003801b80bc052019), (311,0x4001fc0f007083441900c105c02c010007f03b01b80d005e0280120080037)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28f85a481aec14f601bd05bc808ac154205fd02f1817ec15460fa3069280a3c14f601bd0550817f40bf60aa3026a83b8408220eb3027d82b4c14960a4702c940a1e169206bb053d80234037a0b790550817f40bc605fb055183e8c16820d25014380a3e098204b3018780c440cc2029501478292c148e0a4d03d58164c15e204ff062540a3e169209eb06a782bfa050f0a7b055082d04037a05fd02fd82a8c09aa0eb3052681eac174e0dc300bc825a403fb0ef505214079e129e09a5053d82a840bfa05e300de817ec154609df04f08280c03ce088900fe80924179a028702548302c1a5205c907d840a1e13c209df053d806f40bfa05fb0551813541b8e0eb307b98214a03fb09e104ef8253c14f601bd02fe817ec154600770025800f4050e085280f3c280c13c209df049c8269414f601bd0550817f40bf60aa307d1808ac15de0317012a809241bce0dcf003b801e400b6005900f3812cc1816030f050881724052a0a4304b4805e402f60f2504d88370c12a2003b03cf82e9a03cf0a0304f08277c12720a7b0550817f40bc601bd02fd82a8c09aa0dc7053382974151a041904b4805e402f609b1027f8370c12a2051f05d38138409ce07b703e58079c0bb101f785be81e6c10d2075303fd821bc10520863049c8280c045609a504a7807f404aa024906f3801e400960ba7002c8211c1b860a1300fb40a2614f601bd0550817f40bf60aa3043282c5c0f4a075d04168228410fe0a0304d28253c15de0249003b8012c007a084b0143c284c1d660a430142c381c09a90271800981aec14f6008d0550817f40bc601bd00a38023c0bf60aa307d1801a409a204d305ca82e0c04ae0113025d807d404e2028385028184c0cfe027382c28146a04e30b7901158299c163609a504a78038415de0317012a80924061e031106f38373c00ee0079033080a540532005b033f81a0c0c0e060d03538348405a602d5064d8321c1906027105038282414160a0f03a181d8c082a0ead06d982d2415aa048901f98313416b90271858d8373c16f20d2504f58292c148e0a4d03d58164c195a0ead027f82d2402f2048904b282d7402220b03066c4095e10ca01f5058b4051e011e0013035d829ec011a0aa102fe83e8c00d20147040c81dec0f8a091505bd822a41a7e01bd047f808dc12ce025704bf82a04150e0bb70136c253c04510257835d829ec037a08ff045481dec154205fb02fe803b408e20467023682244107e099d013680bfc030600b907dc8392c09fe0923028d8147c0c1a09ed02708139c13e60a4304788242c1fa2027900a783dfa028f06bb053d80234154205fd07d1817ec045a0d95018b8092404e201470238811b404ae08a50136820ea04af027106ca8092404aa099f053d82a840bfa0fa302fd806f40bc60273012b809b416360a030141840dc106d0283858d8280c0f2a0a7b0550817f40bf60aa304f68138409ce0a43041a820e41f42040f00e7c078c039d025786ca8092404620b1b041b81d3414060967012b80a0606560faa8139c2c5c113607a303ad81ffc105a08a1049c8253c15f20fb9003c82e9c00a60dc28138c365404920a7b051c82a1415020a870138822940462083a8138c365404920aa102fe83e8c0bf601bd012b820dc046208a0812bc3654049a0249012a8094c045a096707dc805ec136204ff04a88147c048a0231061182c6c0f2607f5003e824e4012d0245858b8212c09c204e702768227c1cc608a280a3c134c01da011705c082c5c061e0661033f804d60c26011b858d8035e129e01348047c004c0d760a7b004682a840bfa05fb055183e8c00d2045f00d48035c16fa075503ce81ff410ee079b043481d4c0ff60873049c8280c003e065f00de825fc150a0a87033f81a0c10de084704148181c0c1a022b05778253c0c6a0301018b8094c04aa024900258218c077e0df505cb818f40c9a087b026b821c4157202130253812bc171201e704e280bf4061e05c9017a80b6405a2086d03158256c02860163030c813b4023603e3028f8023c09fe007b04e68351a01af0013035d829ec08be01a9004682a840bfa05fb0551801a4028e097f054282a1c01ae081903bd81f14122a0bb7032f806f40bc6094f033f81a0c11fe06070306808dc12ce0c3d00428061c045300e107e54021611fe0237031a8216c0f8a077b040c8129c095e0b8906948170c0b9209230485823c404f6021d0042818ac010e014300a7818f415720209830c80b640d29014f84a78224401d20fc880a1c050c0a590087804380f8a01af001300348051c150e0a85051a825fc147206bb053d8117c0352008d0550817f40bf60aa307d1808b41b2a0301018b8094c04aa024901268035c102207bd03b981dc40f76080f046582e0410ae083b049c8012c129e088d01188082411f605e505d88135c094e04af05c4834a4061e0311019e817240ba20919033180b4c05aa08ed07ed819fc0d06095b0303818340c7a016300b282ae409da052b01928053c07360d010028801ea0413083b01248012c111a0b810129808b408be0aa307d18023414f606bb04b380824045102318070836a20453077303de82a8c15420a7b02f782ec40a9a04d7028f8129c171204e10276834a40ba208ed07ed8349a0413083b01248012c111a045f00d482954149e0a6b05378135c0296091901048198c18a206828104c20ec129e077303de81dc40f760cdd04658203c10220249018b8313c1fe202d5064f8321419020cab007182fc419b60c75066a831b400a20cbb003d832cc13320b9a806bc117c0d760a7b004682a840bfa05fb055183e8c0cbe01bd02f1819fc0d06060703068035c0f66080903b58231c106e0b7903b68202c0f6a0853066e8253c1272004b06348222419720b9701df837d40c7a064d0635823e4120604d706398079c042604a705c480bf4067a05c9016a80b4405ae08e906678328412b60ca900b1831fc09da011b064a80c94193a039b049a801ec00a60cc8806bc06a412ce0fb9027f8147c0ade020907ce8035c1845) (ReplayFast.packedGroup 2 0xce680f6c138409ce0835041c8078e03c605d88000c2f0c1af60b9104ab8000403da0b1c80f3c29ec15420013035d802340bfa0fa300a3806f40bc6027102388119c08da008f0144807dc134a094f00f382de416ba022b057780c5c04aa024906f38373c00ee0079002582c0c007a003b002d80164169202870514828c4051e0a0b020c8130407ed))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1812a82c6c1406079503a681e4c0e960a7b00de820dc154205fd02f1817ec154604d506e38299c1d66084304138040c00020cdb066a8005412c2007d00f68251c15d6) (ReplayFast.packedGroup 0 0x143c25a407fa0e2700bc803f409fe0827028f827cc07ed))))
def a15 : List (Nat × Nat) := [(0,0x2df05c42000e106c035c1920c105f02e41600a804301fc0dc06002f014009004001b80d4050019), (66,0xfe07c83d41e00e607203841ba0da06703081820bf05b82b81580a804f01fc0e006801800bc052019), (67,0x5d02b81580ab051022805e02d), (71,0xfe07803841920c206082dc10c08003f81a00c00560280120080019), (107,0x4a015006801b80bc052019), (141,0x9402a010c08403400dc05e019), (154,0x2500f9074832410c08403400dc05e019), (161,0x6d03381980cb061022809e04d), (163,0xfe07803841920c2060821810007f03401800ac050024010005e019), (167,0x7802d015007d03a01c00d005501800b4052019), (231,0x10007e03741b40d4066030417c0b0050015409a040), (241,0x7e03741b40d406602700aa04d), (243,0x7f03c01c20d706483081820b004302000fe07103401800ac0500240100052019), (246,0xfc06e83681920c5054027010a028), (251,0x78035c1a00ce06482d01600ae054028013c08604001fc0e206802f01580a004801c00dc05c019), (254,0x34017c0bd05802bc15a0a6050023811002e), (260,0xfe07e03c81dc0ec07583681940ba05501fc0fa06a), (276,0x5702a00fe06e03400dc06002f014806401c008), (280,0x9403c015c0a804001fc0e206801b80bc052019), (290,0x2980dd064831416c0ac04301c40a0036), (299,0x8003741b40c105c02d81600a0043010006c02e), (310,0x2b815007f03701a006e03001780a403200e), (312,0x7f03c01c20d706483081820b8058021810007f03881a00c00560280120080019), (313,0xf7074037c1b00d70680324110048), (320,0x6803381600ae056828013c08a044021810a00e), (321,0x4001f20df06c035c1a00c905c02a40f0048), (322,0x8003041780b005782b41480a0047823008002c), (323,0x2f814e07e03741b00d706803381920bf05e02c015e0a8047823011008504001f40e807103701780a004f026812006a028), (324,0x4001e00e106c035c1920c105c82d81680b0054021810007f03881a00c004001c00d805c019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b1014b8262401160fa3018780c44052a0af104e980b8405c6017b04b282efa011704b1025481ebc0ece0a7b0300817f41b6a0d29053181724147608db047283a5411ae011f0562813ca0087045f044e811b41066047104a782384134a06bb053d806f411b20aef0124801e400b6046704428012c10a20301043582a040f5e07670260811fc092a0493004780a6c11ca0a2f054f8178c1f3e0ee1046b818040cba0e27013e81a12002b00010009801a4118a0c8f06568019410d60a81047081aec14f6008d046e806f411b2022b058a81ebc0ece080503b2806a409a204d305ca82274096604b10047828ec153e0f79046b80c5c0496029104198037c07a603f9000a83e8c0bba0df5013780c4418160ba1044280a64052a0491024c8239410a20211016980b5c1346095b004f802740116004306894005611c20b15035d82a0414f604d1004681d9c0f5e08dd05ca8023c153e08d7012582314191e0cad0148820cc01be0a3b0269812c40352089d00de823640f5a0807040281d940c0201d10533834a4154a0aa7055480a5c002a0e78806fc0e2c052600d984d182142002b089d000a8258411c208d7047280844106602510258812cc150208dd040381ebc079a03d303048183c074a040701fc839440266059902cb8196c0cc2066b01b982ae401b2037704e28186401be062b0621822120523024b035d829ec011a076703d782374150204d105ca8023c153e08d70269812c40352089d00de823640f5a0807040281d94134a02a102ee837d405220c0a8150c038404a20a7b035d82a0409a604b1025982e5409a201a903008074414ce0aa5014b8336c19aa0057071480054026600d9014ec19840b31029b8070809240f5a080703d781d9c100a076506f38335419b6029702488122c10a2004b044240a5e18fa09310637832fc02220bc306bd4019611c20d9501248019408be046d044e809ee01ae08328032c23841b2a024d012480954062e06bb053d8023411ba01bd046c81ebc0ece0065052082a1415020a8702fe82144106600d707d18012c113a0885032f837d40cfe0683026b82af4022e061505678039200cb08e106ca8092c049a099f035d829ec011a08dd00de82364162a07af03b38134409a60b95008b8023c14760a9f046b809ec1066029301e983a8c0812089d0032830620527038b01c980e3410a20e53044240a2612b60b62813dc1aec14f6008d03b381ebc11ba04d105ca8023c153e08d70470836540496024d012a80944062e030104cf80a2404f605e302ee837d414ba029185d082214092204990472808441d35027b835d829ec011a076703d78237409a20b95004782a7c11ae04d3008b806f411b2096704cf82c540f5a0807040281d940c020a6701488295c0b660fb50552816dc11b608e50108809ec04020111066d8335400a20b57025581ccc113a02f700708005406120d72813dc08ac1f72030f033081a0c0b32027b039a8389a052307af03b380744003e0c190147c013c11390289853d81aec09a6011705ca8134411c20d9501268092404aa0317004682374037a08d903d68201c0f5e0767040281d9401ae089d032f806a4095a067f034183064157a0051030a83354159e0cdb007283e8c04020601053380442050f067f034181664028f0acf055e81852011f05fd02fd8178c0bba01b08000c01a40e420013004681c140d760729053d81c0c0e1a06f7038781c9c0e3206ef0550817f40bf60fa3055181c2c011e06e700a381b7c0002081903bd81f1410ee091505bd807441a7e0a8100de811c408de0467023681bf411fe06e9036781b94112206d7041f8028c134206dd042d8284c1d660a430375813541f4203fd02028103409660c0b06da81c94124606db01fb80fc40daa071703768172414c605d103808242c185e039904f981bec11e206cb0383809e40da206f3028f8050c043e071b02c283e1c0b0e0581037c81c440473071f037a81b34020706ff03614028e107e06d7044881b9414f601bd047f81bf4154205fd02f1821dc1502081903bd81f141a7e05fb05518074416f606df037381c2c0e0a0729038681bdc0e1e071903778028c098204a902598302c1b6a06eb069481bb4142205c90531817440e02090b03928248c148606fb047881b2c0e0e0279061780ff4080a040d00a18053c0db606d5038b81be40dba085b01fb80fc40732039704f98087c0c5e06d103798147c0e220ab702c283e1c0b0e0581021281c7c0dea06cd037f81b8c0d8900a3841f829ec037a08ff0550817f40bc60877054081f140bf60aa303bd8074411520b7b040c813541b8e0a6707598248c14ba085b008182634151a004b00188060c0146095b0105823c4047204e1020b81464043b0ad106154028e014e085b04a782dec1272081703bc8233c0f86009d00518087419f608f1000a8015c12c20271827082bac19c9020b847f825ac12b601790478807de09fe01e782708147a0147009d00518082c0115000180a38023c002606bb053d80234154205fd07d18000412fe0a85054082a1c108e0b7d03aa81e7410ca079b043481d4c0ff608730414824e4037a094f0070821bc04560aef018b809540492004b06f3801dc00f2086305d3800d400b2046706fa8370c09ae017f008980c3c0622029507a240006028e0013035d829ec011a0aa102fe817ec15460fa30000821cc102207bd03b982e041a7e01d10233811b4111a083b04d28079c144a0fa70521823b412ba0a1105098302c10ae04d50025800c4042e00ff05c94079e107609a5047d817bc15de0bfb01248284c009608568000c051c011e0013035d829ec011a0aa102fe817ec15460fa300de8178c04e204710233811b4051201f700f3820dc106207f503fb81d340f2a082b01158329c12660c7906388330c00020aef04d183f64104e0fa107e08081409aa05c906054000614f601bd041b808ac16360a0303ca81d34154205fd02f1817ec15460301012a80004098204a90605836d41a520a1102e4820e410860a43041a809e4050d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9e5000ac134409a60b950533830420003006900098023414f606bb000081d94100a076703d78201c11c20c8f03d68231411ba0b150656806f4127208d901158019410d60a81000a811c408ce045f023682214113a083304d28253c15de0317012a809240496004b06f3801dc00f20851066a800ec007a005905098336c008604d501f7812a40966) (ReplayFast.packedGroup 1 0x2670035048382ffc0941008b835d829ec0bfa09e704f28023c1bea0a8b00328212c0096087e8032c197c06d204528021c2a8c13ce))))
def a16 : List (Nat × Nat) := [(0,0x3f81e00e1061030410c08003f81a00c00560280120080019), (10,0x4001be0dd06d03041700b00500248114040), (33,0x10006f83741820b8058028010e040), (50,0x7c835c17c0b805b82c810e036), (69,0x2500f907083601ae0d006082f817a0b805602a010e06803000d8052019), (71,0x4001c20d806b834017a0ba0500248114060), (81,0xff07e03ac1b80cc04001e00e106c035c1920c206082d81680a804301fc0e006803001780a004802000c005c019), (108,0xc805601c4090031), (111,0x12c06402f41520a504281c409a048), (129,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583280d2), (153,0xa605101c20dd06b03240d805602a014009004201680a404a004), (163,0x3d41e00e9064031c150068), (243,0x6c034019a0c9063022010a048), (251,0xd806b834019a0c90440214090047), (261,0xa703c01b00d7068033819208804281c00dc05e028012005a00d), (270,0x7482d81500a7051021806e029), (284,0x8003fc1fc0fd07e03e81f00f707b03d01e00ef07703b01d60ea07383981ca0e407103801be0de06e036c1b40d706b03541a80d3069033019407b034812c046), (312,0x4a41b00d70680334192088043021409002600b0038010007), (317,0x94032015006802400dc05e019), (323,0x2000f907b03c01bc0d806b83481900b805401e00d0056), (324,0x9602b00e204d01e00c005a024), (327,0x1900b602400bc052027), (331,0x326164c2e20ba051027813807f02780dc044019), (333,0x64c0b883201820bd05d02a013c08603f81a009e04801b80c0052019), (334,0x7c83781b00d706903180ee056)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f051d8360a0037004504628323c195a08dd04708000413ba09e704f2827a400d200130046829ec0d760039041982a1c179e001b026882e54011e0a9f07bc8235c0602024b0023821ac074603cf01e98183c009a0b3f06108123c072208e50428808441cd5004d853d8134c09620b9502688018c1109004781258094c060206bb053d8279413ce0833054381344172a008f054f8235c118a07ad040281d941276099f002382cfc1bea0c210247823940c0208510108807ac1c4e095b00b182724013a093f01c88302419ee004c8023c0c040d760a7b04f28279c10660a87026882e54011e0a9f046b8134c13d20bcf00de82774110a004701d1812c4079e03d303078018e01fe0049844282eb410a1004784428236412ce099f0126809540602089d053d81aec10660a8702698044c172a04d104f28279c13d20bcf0115823140f5a080503b28277412760c23025d80eac00c60a4f052b8262c1b0603cf01e98142c0c1e0fb900be807e419360c870648832ac01c60cdb066b8252c1dfe004904aa8056402ae012101ce833a4166a049504cc830e411c90039835d829ec011a08dd00de823640f5a08e1040281d9413ba09e704f2827a4134a0aef01808094c0496004705438006c09a204d305ca82274011e0a9f046b800e410d604b1009482214167e0df506108122c11ca0601042880a5c04220db500f58256c19b608db00b18047419ad0129853d8134c096204d105ca8023c153e08d7003f803fe166a049104728302c0bba060100e2836d4012f0279046d401fe134a0851007f83d22007300e1008982a1c049a024904d28253c0f5a080503b28013c00fe0c190258800e4110a0c210117400e60f5a080503b2800c4007200968023c1aec14f6008d046e806f411b208e104d282bbc0492094f03d6820140eca09dd04f38279413d20047044e803841db2007705408134409a60b950258804a4110a04890117c122c10a2029700aac00cc1ff901298070809240f5a080503b28012c1606009784288335c09220297066d4011e11ba093b004681aec0036065f01b4828e4145a067f034182af40c2a050707e340116000209dd049d8004c011a0a7b035d82a84140205fd02fd83e8c008a047102338117c08da0097041d820ac105a01bd027e8147c008e0829054080a62008f083f041b808ac0fea079303a5820c41b2a010f04b380c5c04aa017b00bc81a24062209bb04e98272c052a013700aa82e9c1a2e094b00028011c02520ce304aa820d40217052f00a84025e14f6094f0117825fc150a0a81004b824541152087700de8042c11fd0097804b821cc037a02a88117c280415420a7b011782454115201bd027e823fc0a3e0299015dc21dc056f099d00878035c009e02b3811b830d205330a7b02fe817ec154609dd04f382794143a02a505218135412ba0a65029c83acc0651022f84a7829ec154205fd02fd82a8c1f460a01011781354054a0097043982194037a0113014c4025e154205fd07d1824ec055e08a500de813f4012d02a584f382794143a0ecb060540a66134a093b03cd821a40ea607fb0431821bc04560aef018b809540492030f0188801dc00f20b03014c80a5400760ba70578812d41895009784d28253c1b2a02af012a8092410fe089b03d181d6c0ffe08a1003c82c0c012e0fb88117c269414f60aa102fe817ec15460fa305008279c13ca04c1053380a94114a0efd04468290c055e087301598092415de0241047d808bc0bca02b586db8104a0567087304a7801e4009603b1077a8215a055f0d950156c092401ad02a5853d82a840bf60a6702fe82a8c140209dd04f382794037a04fd07598147c054a02a9050e8290c12ba0ed28154c2694108e0863043780a9e04ba004a8152c2694129e0d9501248035c05430077043f80a7e0062084a8022c004c0d760a7b004682a840bfa05fb055180004140209e704f2801a403a2004304bf82a14150e004505db821dc122a094f00de813f40bc608ff028d808dc12ce060703068022c09ae02930114c08a411510293843b81aec0cbe008503414022e10ee06bb053d806f411fe0967011b82edc129e0a8704bf817f413ce09e502618023c1bea0a8b0448803a41f960065045440116002606bb053d80004011a0aa102fe817ec00860a8705428279c13ca0aa300e883e8c140209dd049d801a40116083b041881d2c0f2607f504148209c037a04fd011683654106e051f018b80954049a096707dc805ec052604d7008b80c3c06220c1903308276c13a60b070341803941eaa0ba702b7801141dd608388149c2a1c105206bb053d80234107601bd041b8259c049a0317011682a14104e07f503c981d2c106205fd07d182774127609e704f28130c011e0df50545820ac0526010f061181a2406220063058380a5413a60ba7068b8254c025203ca8149c01941059008b800981aec14f60001004682a840bfa05fb002182a1c150a0a2d04bf8279c13ca0aa300e883e8c1402006904a78022c0f36086903a981fec10e6084700de813f410de051b011582bbc0c1a0317012a809241f22004b0431837d409ae027d04328044c01c2030f0188801dc00f2029f014c80a5400660035074c81a0c05230647043d409f6140209e704f283684171204430099c298c0871008b800981aec14f60001004682a840bfa05fb002182a1c150a0a2d04f382794154601d107d18280413ba0069011683654062e025501248093401ae008b026b829bc022e030f0099822940bde0b890331813dc0b8605c9033f8147c120e08ed0137c183416090133811681aec14f6008d0550817f41f46011701878035c0bf60aa305008279c13ca01bd027e819840a3600e503068228410a60f9106d082e24009604430531810e41111008b85438092401ae025501298253c150a0a2d04bf81aec14f6008d0550817f40bf60aa307d182804127609e704f28130c0116077103dd8203c119608a5042b8012c111a0bb1024680d840bca0919047d812dc04260503019380ed41b56007b062b80fa40265) (ReplayFast.packedGroup 2 0xa1701f78011c153e08d7010c801340c020bc107d180034061e0311014a8035415e2002f04e98018e12de017a8026c12c4095208c503d6820140eca0d2906da8174411ca08db013c815a2008f08dd00de82364118a07ad040281d940bfa05fb07d1834a4061e0311047280a541d3100398540824ec13ce09e504f4829ec09820491023f83d1c052e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x89d041980abc129e09a5043582bbc15020301018b8091c04aa024901268012c16060edf003c801dc10a20cd7002c800ec007a0cdb001c81354022604a9025880a5c1312) (ReplayFast.packedGroup 0 0xdc1eb4118a08dd0656806f411b2022b000d811c408de0467022f811b4110a))))
def a17 : List (Nat × Nat) := [(13,0x67608003f81f20f007083601900c20608288140092045021c10808003f81c40d006002b01400900400110064014006), (34,0x3f81e00e1064830818208003f81a00c00560280120080019), (36,0x7203201680ac0528288108048), (49,0xa703380dc05e028013c094021), (63,0x12c06402f4158071026812006a029), (69,0xf907803841b00d7068030417a0b805882b810e07f03801a00c0019), (75,0x1a80c803e81d4090035), (133,0x2940dd06683140d405a026012c08400a), (153,0x6e82f01700b5059029013a034), (170,0x592049022810802d014809402400a), (276,0x1e00b605702a00fe07003701a006002f014806401c008), (311,0x1f20e906a03301920c506102100aa04d), (318,0x1ba0da06b83241820bf05e02e016e0b5052023810e034), (328,0x1f20f505a82b80f802e), (329,0x3f81f20f007303901c20dd06d03601ae0ce061030417e0b805b82b81580a804f01fc0f007003400c0052019), (332,0x2000e106c035c1a00c506082e41600af044021c0c0040), (335,0x16c0ac01b00d4052025), (336,0x4a016c0b405602a00d003801b00c0052008), (338,0x1ba0da068030417e0b00578280110087), (339,0x7802a010007f03881a009e03501800b4052019), (342,0x5c415006801b80bc052019), (343,0x3c015008003f81c40d005001b80bc052019), (345,0x9482b80fe04f01f00c005e026), (346,0x77036817c0bd05802bc13c09c049023811402e), (347,0xae05401fc0d004f01b80bc052019), (349,0x1e00ae05401fc0e006802780dc052019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8300e2c04fc1b7901bb84d28100401ae096700c18092402f20bcd027f834640b2603f10337828c40a350159800981aec14f60493026a80234154205fb02e683e941d1609a500de817f415460fa302368117c08e20e1705a28056413ba0a01027e8146c0a3e06750306813c40d660d1905e680924049a007907158047c0303089f0027c013c10d901598550829ec1f420fd705be82c5c02020b788094c17341f4a09a5055180274023a0e1703ac81d44021e0768808ec1e840f62010f03cc402ee134a0a7b0550817f40bc601bd02fd82a8c0f9a0783044a820841a7e00bb075981354025202a5008e821ea0253082103c181f34134a094f053d827ac14260a4304b483874065605c901fe823d4021e03f701f88401c043201808087c2694037500bb841081e0c0f9a0d3f044a8269414f60aa102fd817f4013a085f00188012c04920bcd010b823d40b9205bf04878002c069a00bb04f5813f40532051e805dc138417aa05190045c2b04073d003980008004c011a0a7b035d800e40ece07af04038238411ba031f011e80c74037a08e5046c83ed4008e01d102e3821ac11ae096700a180134113a008b041982a1c09a20b95059a81a9c0d3206a90428819f40d06008703048183c0cb6063500e24022e10d6010f053d8253c134a00e1002783f2c01620a87005d81344166a0b3f0034c01fc1109004d835d8197c008a06828023c3ed414f605fb0300829040bc60ba102684011614f605cd0353816320073000100098023414f606bb0550817f40bf60fa30551801140072083f041d81fdc0e9a0795018e806f41a7e01d10421820dc105205c7074583a14133e0835041c82a14104e095b010b82f3404a60255021f834ba00730013035d829ec011a00010550817f40bf6004505518253c007209e504f382804008601d104bf82a14008e09150045821dc037a04fd02f18135c11fe051b011b8259c0c0e060d01148129c05260d2907674011e0d760a7b004682a840bf605fd002182a14145a097f05518279413ce01d1002280c7c047a031d00268027400d208a50023821ca00d30a0104ee81aec14f60aa102fd817f4037a04fd028d8147c0c0e060d0034821ec0b8e0e8b02514033e023e08708034c24ec13d2011d032381a0c0b1603270033c01540771004d835d829ec011a0aa102fd817f400860a85051a825fc140209dd04f3827941546004d0261829bc094e0b890094834a404ae0eaf02e4813f40a36051f030683bb2009b06bb053d80234154205fb02fe8010c150a097f026b801a4009a0a0104f3827940d760a7b004682a840bfa05fb0551813f40bc6036900478197c0a360ba102c982a2c0d06060d02b282b7c0ac20065039e81952008b0aa30543828140c2604d1026982e541682051b0533829bc14ba07c503de80c7c0b0a067e801cc253c1542000100098023414f606bb001c825fc15020045048a821dc037a08ff011b8259c04520013035d829ec011a0aa102fe80114122a05e300de8000400720a81043b82dec0f8a077b0542825fc147205fb055183e8c0cbe006706fa80efc09ae0ecf033f81a0c0c0e060d00424019e122a065f043b823fc12ce0237042d82dec0f8a077b03bc8253c1542008d053d81aec112200e9002583f2c03060fb9027f8146c0a3e060703068139c00ce090b006780a4a008b001300468000415420039054082a1412fe0a39035d829ec0bf605fd018f808f4063a0045026b80564013a02bd042382df410f6087302e38173c0c8e086d03418256c042e058505e68147c04a602bf82768058a057b008d0550817f40bf6009d05378045c09760a93015f82a840bf605fd00de804740b8e0647034181acc0b0a0b73028f82f3404a60249006b80912013b02bd0423821ec10c605c700258027410d902bd815e81784057f08a50023c215c12320047006b40af6129e011d02e3808bc01c200d707e58092412ce0bcd042980aa6042e08e88117c212c10fe01bb044f405660d760a7b0550817f414de0a810542825fc0bf604a7012b8197c0d060159011780a4202b306bb053d82a840bfa0a6f02fd82a8c02b2075503ce804a204af07bd03b9834a41231022f8253812bc15020a8504bf8253c0d760a7b0550817f40bf60aa300de8197c0cfe06830303818340c7a0647031a834840f9a0783042f8207c0f0208d303e5820841206093905c48021c1572096704c481724138a08f500a18256c042e0bcd03158093419d20619060c8265c0d2a02e5017380144177d0159835d829ec154205fd0537817ec154601bd032f819fc0d0606070306818d402b2012903a48283414160783035281a5c0c7601c5809082ae202b3094f03c88291c149207b503d0830f408a20967007483f2a025304a705c4834a40b92085f044a806ec11e9009d810b80602008b0a810542825fc0d760a7b0550817f40bf60aa30261801a4013a0045009481ef40ee608a5048c82e8401ae004f00878179401720157860c823ea025306bb053d82a840bf605fd00de8178c023a06a7024081a640d52067d034182e0c0c0e060d032d803fc1a520635055c828341416012184e28186201ff094f03da803fc0f49011d84a7822b4120600ff807080402013b0a7b03aa81e7410f6087302408023a00d30a7b0246811f40f9a0783004782462008b0aa102fd80114009b088d042b824640096004782e3809241f5a08ec8022c2a840bf60a6704a7817f4154601bd02f18197c0cfe0683030381a9c0f9a078304818225410420a5d04b3803a4187a0a8b07e581152007306bb053d817f40bf60aa302688134c172a0a67053782e0c0072077b03e28297200730a7b035d8134c14de0b95026882a8c063e031d04d2800e4008a02570089812ec03ea0d21059a82cfc0b8e049b05a482d7416ca004b00188256c042e0b928022c269414f600ed05888348401ae0b3502e38092416920fad05b2400e609a2001f05c0834840cbe001b835381a0a000300130046829ec0d76000104f48279413ce093b04ee801140eca080504708323c0035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1290249813541672070707d281bec1d16070102e682694129e01bd037e8178c0e460715018f81c841f46070b055181b3c0dd20729038681bdc0e1e0727038c81bbc02b2079105228296414960a4705248278413ce0a4d03a081e3c0f5607a103d281ed40f7207b1036581b8c02260143008781bb4097606f900dd81b7c046e0bcd068c80a4c057a011f051880fbc189a0ac903218304c0583058503424047e0a36051902c28047c0d0a0643027840af60e2606dd036681bfc0dd606d7037381b940e0a07030303819d40c1a066f061581c74189a071f02c981b540da603f5027f80f6c0dea0b5e8149c1bc4023e06f2811bc253c04aa024906f3801e416060059066c82e9c052e0dc30656808a602fe) (ReplayFast.packedGroup 0 0xacc08f4063a00bb0550817f40bf6))))
def a18 : List (Nat × Nat) := [(0,0x1fc0f0070830818208003f81a00c00560280120080019), (13,0x10007e83e41ec0dd06c02f4170078), (28,0x1fc0f007083081820b803f81a00c00560280120080019), (34,0x8003f41ea0e106e83681820b805b8248114040), (35,0x8003f41c20dc06c035c1820b804902280c0040), (38,0x1fa0f907083741b40d806b83041700b704902280f0040), (39,0x1980ae02600dc052027), (51,0x7302d815c0a8053828805e029), (52,0x12c06402f41680ac0388134090029), (69,0x3a41680ac0540294144024), (78,0x3c01c20df06e82d81680ae05602a00fe07c03881b80d005602800c0052019), (93,0x8003f01e00e106c035c1920c206082e416c0b405802a013007f03e01c40dc06803001580a004802000e0052019), (103,0x1a80c5057013408a02e), (127,0x6702d815c0a804981fc0dc06801800bc052019), (135,0x3c015007f03881a00a004d01a80b4052019), (142,0x7803301680ac054024c0fe0710340140052019), (143,0x2000fd07c83a01be0d806b83501a00cc064830811008403c015409a048), (144,0x1f40ee07603ac1940aa), (148,0xfd07803841be0dd06c035c1a00c105b02d01600ac05401fc0f807103701a00c00560280100052019), (171,0x12e06b033815c07102b00f805e026), (172,0x2000fe07c83c01c20d806b83241840c105c82d81680b0054028013008a04081fc0e206803001580a004802000e0052019), (192,0x1980b60570130052027), (226,0x69f06d013c09a04b), (276,0xcee14e06d03380dc05e028013c09a046), (279,0x1e00cc05b02d01580a803f81c40d005001b00c0052019), (299,0x3841ba0d605d02780f8056), (329,0x7140aa04d), (340,0x19c0cc03881b409c02d), (351,0x2980cc064831410a06c02e014009a00c), (352,0x10007c83d01d00df06c035c18e078)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a5069f8256c19d2099704cc800940042019d00bf8065c03f2048b05df8403c00660ce300ca82c82033b083d01248012c111e087504b380934045a091f04d28253c11be05a5040a81f04119a081303df81dd41276005106d382c84016a007b027f8146c0ce6009301308352a032f095b047e8092404aa083d03e08237c0eee0815069f8244c191a08cd040981efc0eea017f00fc8378c177e0cdb049c800cc19c60cd500cac048c1645017f847e820f4134a0913046f82334102607bf03ba8357402f604ff009f8342c177e0b0706d5405c600ee0af9003c800cc0226005305d38336c1b860fb900fc808041e05003984538247c0f8208df03bb820541a7e0913001c835a409ea01710477807ac18c604e702b182c8406d2059280b8c20540f8204e1029c82c84029f0a1f0521400e6114e0249012a80c0410ea083d04898237c191a081503e081ddc119a081303df81dd411fa0967001c8216402e2088f02448053c09b602030551812b40be10171842c821d411fa096701168247c107a09a504a78244c11be0c8d040a81f040eee08cd040981efc0eea00e90581801dc15f2007905d3800ec007a005306e18357402fa01f901008034c11de0a1b00898336c1bc60a5104c481244177e03ef01fb8187c0113008901f04034e042201eb00a0815a404c60af0801cc21d411fa096704538092404aa091f041e82694129e07c1046f81ddc102a0d3f048983234119a081303df81dd40096021304478034c0072014f010182a8c1aba05f1027f829b40a3e0165829c8290a029f0d3f00a78293c14ca0a4301958056609fa015381b481642029f014f052d8295c154a0ebf02ca8166419b6036901b6813fc1b4e0cd480a7c032c17120eb904c580d94070e059104fb813ec18790039812980c04123e094f046f820540f8208cd040981efc0eea08ef00f58256c18c60ce900b18265c1332002102748147c09fa04ff05908369c12720fef062b82724007100d3848f8084c11fa09670124809540602083d04d28244c11be0c8d040a81f040eee08cd040981efc0eea0077057c801e400660035002982e9c1b860d5d00fc80804013a00d306f1804de19b60113866a8035613ba0cd68069c26240bae0bbf05dd8100a01970b89075c8028e06ca044e804ec1efc119a081303ba8315c123e0213012980c0411de01eb04ad8318c0ad20163001cc068c18010027800981aec14f6008d0000800e408e2045f02368027411c208dd044e820cc047a01bd04a78269411b200a305408004c0072047102368027408be089d000082384047a083304a7826940d760a7b004682374037a08d9005180c7411ca0fb5039180c7c0e4204670442823140f5a080703d781d9c100a07650373811bc0e0a0729038681bbc01fa0a2f051b828ec153e08d700878050c10a206f9024981354022604b10605812a4131205cd01c281c240c02000d07d18047c080203f901ec81b7c0daa00cb049d82774069606450355834640c460bcd01238094c04aa0249003b82c0c00f2003b05d38340c00b2002700ec8065c033a0b1f04b5805e4029e0b068013c24ec1b26002701b5825bc029e03268065c238410660885046b8043c10a2094f04d28236401460807008f80f6c0db203d90006826240dd606dd046e823140f5a07af03b3820140eca06d7038181c3c0e320b15049c827bc13e2033f036980fbc0de60701046d834640c460bcd018b8091c04a6025501248093c1bce0077003c83354174e003b002c8336c125a00cb009b805e402fe096f04b280504027e002f057882efc01aa02dd01864032e0e1606c903768235c11b206fd038a82314191e0cad044281eb4100e080503b281b940d9e06e90393816140b0e0581038f81b340dfe014f04b782594005e0027065b8035401a60cbd018681b84125e0153063b80654194609a900654054e12d60711046b81bec0dee0b1f00b28066402e2071b037a81b1a029f017900bd8142402820ab90094c271c15e1011f81fb80fc413de0ac70626403f61f6a0a7b007e817ea014708330080821aa013b0013001c811bc0d9e04710374811b408be046700008023414f606bb038181c9c154205fd07d180274122a08a900de823fc01760a810454829ec037a08ff005d81f140ef60aa102fe817ec154600a3007ec17341c2d00a38454829ec037a08ff005d81bf4154205fd02f181f140ef60819069f82244107e070b02fd82a8c0dae06e7037281c140e52070d037b81c3c0e3206ef039283b3c1246072106178029c1d6606eb026a8044c0dda0d4f0605836d4054a0a430531817440b9207010485827ac1cbe040f01fe810340d960707037d823c404f20293036a81b7c014606db038b8050c0e3609a1037c81b7407ee03f104f9800f4043e051f036881c441f0e058502c381604047100bb815d820fa014f0891041f8216c1342004b0018803f4014e0c530478816fc1216027900a740276002606bb053d80234154205fd02fd82a8c0072046d022f8119c08e20001011e80c74013a081103de81dcc114a083b044682464129e09a507d28173411da010f042b82a14092604d505378302c168a0257043982a4401ae0fcb0124825a4179a0fd7068c80fd40d6606430626402760002031d018f8004c0d760a7b004682a840bfa05fb055183e8c0072046d00de802740fee074d03ca8210c1a7e0e8b07d282ce40b9a0839041a8047c02520a850540802ea02530a7b055083a2c10720b3907d281e540e9a0e170094802ee01760826808fc277409fa011f01378147a025307950550829ec16360fa107eb402ee1052099f041a8256c042e0bcd012980954167a01530732402760002031d011e8004c011a06bb053d82a840bf605fd001c811b408be046704d2802ec150a0a81004e402ee0002031d011e8004c011a06bb053d82a840bf605fd001c811b408be04670237811c401760fa500948124c02b2074904ef8281c1416075903b48043c1f5203f703118313202b30013035d829ec011a00390238811bc08ce045f0236805640001) (ReplayFast.packedGroup 2 0x9a5043a808b411fa096700758247c042608a704a78244c11be081503e082334102607bf03ba8357409fe051f00728350409c20117008a82424164204db01f380da4020e044f0705801541b560bbe8012c1dd40f7e0813046681ddc0f82081506468237c1226083d04a78269410ea02550124823f4045a024d04b3803ac02e2004b044781af40d6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x83d03ba81efc102608cd03bb81f04102a0c8d046f8244c129e09a5043a823f4045a09670075805c401e208a7069f80654040601f901008378c19b60159066a40656107a) (ReplayFast.packedGroup 0 0x676033a007b001082e6a032f))))
def a19 : List (Nat × Nat) := [(18,0x2e210107c83801b80d006703081820ae05402800fe07103401800ac050026812005a019), (19,0xfe07803841840c103f81a00c00560280120080019), (28,0x2e20fe07e03d81c00dd06c03401840c105c02c015c0a805002000fe07103401800ac050024010006c019), (68,0x7502e815c0ab051022807602f), (78,0xb883f01c00dd06602000fe07103301900c005002400b400c004), (81,0x7b035c17c0b805b829813e036), (83,0x1e00e106e82d01580a803e81c00d0019), (93,0xf005702a00fe070034013c06e019), (101,0x3d81b40d706082e016e0b5058029814009c0490228080036), (105,0x5f01f80dd04001fc0fa071033019009e04d025810806a022009002800c004), (106,0x568045021c014004), (126,0x10007e83841b00d706803041600af04902280c0040), (137,0x568045002800c004), (143,0x5e02d01600ad05502a014409504600d4058029), (148,0x1e606a0330190084022009002800c004), (155,0x164812408a009002800c004), (167,0x34019e0b00500230110087), (169,0x7b03781b00d706302dc10e056), (172,0x7b03781b00d706482dc10e056), (178,0x6e834019a0c5058028011c088), (184,0x37705382500d706703241840a8051024811407f03401580a004f024010807403801800bc05a0290110048014008), (191,0x14e094038019c0a803f81c40dc06803001780ac050026812007402d00f007001c006), (202,0x5f82f814e09704a01fc0fc07b03801b00d006703341820b805802b81500a004402000fe07803881a00c005e02b014009004001b00b4032006), (203,0x2fc17c0a704b82500fe07e03d81c00d8068033819a0c206082e01600ae054028013808003f81c40d006002b014009004001b00b4032006), (206,0x2e212808083f01f20e006b834015c0a804402000fe07103701a00c0050027812007203001780b405202600c8038010007)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cd03df81dd4020e04890245811f41762052500078150c0a8205b902de818b4121202f704e28000c026302d705744003e04960301048f8253c0eee07c103ba81efc19ba081504098057c18a60e21001b8352c001e0bd4801ac009c107a091d04d28004c0d7a08fd0577809240096088f035b8247c04260253012380c04004a00b1023d8253c119a0c8d06448321c19060cad046f8244c0b4a07c103bb820541a7e081303df81dd411de095b0098824ec13ba04fd050e80394114e00e1003b801e400660035001b8016c00b20cd706c180c9c013a0cdb01b580d6c02fe0a3700cb8136c0952029704c480e140682034304848364c03be016300cc815a2032f048b023e83afa02ff047b028d8290c0ce60f9f025481314052e0a5f0217404c6107a024900258223c0d6e091f0109811ec0d7a09a504a782334191a0c8906438320c195a08df040a81f040eee081303df81dd416420939004f8136c096204a902558229c01c20de7003b801e419aa0035002c8336c013a100f014b4027e0f8208150590823bc12b6024b035b8247c0d7a05a503bb834fc191a08cd040981efc0eea010702448122c08fa0c53004f804c41212064b06a5404c612b60253018083224190e0c83065683374000601df0705832cc05ee0163017a832ec135e01a106368328c18ea0c7705f8824bc19560cbd0640832d4190a0cdb064e8335414ae096107108265c19d100b1835b8247c08f606bd048e820f4134a08df0489816940f820777040a834fc1b2a02af012980924114e04ab032f8136c01ca0b21003682164009602130447802c411de013104ad804fc1ad1006d8453812ac107a094f0646820540f82077704668204c0f7e07750244811fc0922088f007482be400f20cd500368336c089e0365075f404c6049206b7048f81af4107a004b00838223c091200208072c2874075a0da08058c2a74095604db07d38102c1dc60df305ea40086107a024900258223c123e0213047e8259c049602550180808b4134a094f046f8244c0b4a07c103bb820541a7e0c8d04668204c0f7e077504ad8314c19d2009f0019800d4132e09990041805c401620021049d8369c1642013107fb82eec0c9a02f700ef8352a004b0013023d81af40d6e0027048e820f4134a094f046f8244c0b4a07c103bb820541a7e087506ca80abc049208a7032f80094145e0a37054e82a6411de08fd00498216400a604fd01b4805641b420d61002a829bc00f204db0074803160912088e8029c247411be091302d281adc0d7a087506ca820f4055e08a7032f823bc01260859048f8084411fa0249012a811ec134a094f0646820540f82077704668204c0f7e077505908014c01d200f1044781224072a0f7505e481834016b0ac303404014e12720af9003c8401c19aa0ba700298336c1b860fb900fc808041bc60a5104c481244177e0bc901fb82acc01110093843a823f412ce024d012480954045a083d04d28253c0f8208df03bb820541a7e0913064682334102607bf03ba8256c01d60ce900b88265c133200930590824ec02b2020300bf4024e107a094f04d2821d411fa096704ad833a41332099701248012c111e022d0126803ac04aa091f046f82334102607bf03ba824e401620051005a801ec006e0093069b80984121100b1847e82334102607bf03ba8031402fd002580098009c122606bd041e8247410ea02af04538197c1b2a024d01248094c0d6e091f023d8237c0b4a07c103bb820541a7e002506b482ebc0ce60197042c800e409c20b4d050f82c8200730859046f81f040eee0815069f8244c1ad20875041e8253c01ca00390074825a412be088f0521802c409120a1700ac8136c043f05e905c44065e107a09a504a78244c102a07c103bb8012c0426088f00cb82c8403d304e1009f8076612b608ee80cbc287c02b20a4306d0817ac0bd20055075c82ec400f60a5f00cac00dc085d013f8477813b409ce01630091c077c12110039842c8237c0f820777040a834fc12260d69048e821d4045a091f041e82694129e08ef01088039401d2088f001c81224164209f307df4039611be07c103bb820541a7e0d69048e820f4134a0af9003c801540162036905b4402c6123a091f04778084410b207c1046f81ddc102a0d3f064682334102607bf03ba82c8419aa09f307eb83efc19b60a230248811fc1d7d0039850f805641b4205eb02f48015417621001005840096122608a7032f8093404920255012980c5c10ea047b041e8253c11be05a503e081ddc102a0d3f047e8259c004a0859001c82d3401ca00e904478122409b604ad0195813f4022b036906b04039610ea08fd04b38244c114e065f041e8269411be05a503e081ddc102a0d3f064682334102607bf03ba82be400f2005300728080c03f2020100ac8335406560cdb05278378a01cb0875041e8269415f208fd04b38244c114e065f023d81af411be05a504668204c0f7e077506ae813fc1b86051b05d3819e4160600e504478045c18390039842c821d411fa096704898229c0cbe06b7048f811ec0d7a083d04a78237c0b4a07c103bb820541a7e011500748223c091204db0256812bc183200510029800e404060159059080cac1fad0115842c823f4122608a7032f821d40d6e091f023d81af4107a09a5046f816940f820777040a834fc191a08cd040981efc0eea0af9003c8014c0072020300fc8080402b20b21066a8284c1fae1007066d83e0409220de2801cc23bc04220875047e8259c122608a7032f808b411be05a504668204c0f7e077506ae805ec09fe0dc3009f8146c0a3e0ba7033c8048c12aa00e500b180434022a01e906854009610ea08fd04b38237c122605a5035b81af408f608a7032f800e4049a0249012a80c5c0602022d041e82694129e077703e081dd40f7e0cdd0634820541a7e0c8d04668204c01d6017100788009411de019d00ca8065c03f2020100ddc2944149e0a5306608327403470c6d0642831d419020cab05f84067610ea09670124808b4107a09a504a7801440339) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91d04d281af411fa0aef01248012c111e02550115811ec0d6e094f04668323419120c870641832b40b4a07c103bb820541a7e081303df81dd4164204e107d38147c0a3209690510813fc0c1a067306ae805f403f2020100078136c095608a70070838a400ee0cd5001b8336c1c720bd48007c285409c20a9d048f824740426030104d281f040eee) (ReplayFast.packedGroup 1 0x20f093b04ee813f4143a00e5028f8146c169a08a7055f83e4401c20077003c800cc00b60cd706c1805fc19b5000f846f82a74107a))))
def a20 : List (Nat × Nat) := [(7,0x2020f907803801ae0ce06683081820b005782a014008603f81a00c0050024010005a019), (16,0x17107e03e41c00ce06102b015008003f81c40d006002b014009a04801e00bc05a019), (18,0x10107f03c01840c105802b81500a003f81a00c00560280120080019), (26,0x4041fc0f006703301840c105802a014007f03401800ac050024010005a019), (28,0x25c12807e03d81e00e006c034019e0cc06103041700b705802b81500a003f81a00c00560240100058019), (41,0x8083e41e00e006703301840c105802b815008c04301fc0d006002b0140090019), (54,0x2500f6070035c1840c105e82e015e0ad05402180d006001b00c005e019), (73,0x2e20fc07b03801b00ce06102dc15c0a804602000fe07103401800ac050026812005a019), (79,0x17108083e41c00d706603241840c105e82d410c07f03601800a004f01800b4032008), (88,0x4041f20f007003081820b005782a014007f03401800ac050024010005e019), (90,0x7c83d81da0e80728360170078), (98,0x1c00c105e82b40c0034), (114,0x1ae0c905b82bc110087), (131,0x32605c425010107f03e41e00e006c035c1a00ce06683241820b505802bc1500a2050024811408804381fc0d0060027812006803001700b405202200c8048014008), (138,0xfe07b03801b00d7067031816e09e04381fc0ac04f), (145,0x1c00d403e81800ba04d), (152,0xca03f81f40f606a02d013009604200f007002400a), (159,0x5301c00cc064831410a07d03601800a000c), (191,0x1930b2617108083f81f20f006c034019c0c9063030416a0b005782981480a2050027811c08803f813c09003701a00b8044019), (202,0xf405e02e016a09401a00b4052025), (203,0xddc593061030417a0b50510278084022), (206,0x2e210107e03e41c00d706802b815008804001fc0e2068030014009e04801c80b4032007), (209,0xd885d106102e808403a), (221,0xddc5a5061028813a05a02100e804401e), (236,0xe0066018005a00d), (244,0x2980e0064831410a07d03601800a002d), (271,0xdf06b833c1820bf05b827012408a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77704668204c0f7e077500258223c01f200e10157801dc00f208750019800dc07620419066b810dc19b60a95075f403e6122605a503e081ddc114e006500ac8106c016305e905d54020e123e091d0270827cc11de021105e68094c027e01e906a682162004b04c90538828fc1456000f035e82474107a09a5046f8244c0b4a07c103bb820541a7e08fd011582bbc049a0025027e8146c0c0e066d06b080da413f608a701578359c1ad50025848e820f4134a06bd047e82bbc04920255012980c04045604cd0264829c414ea0a3f0519828ac12fa000f035b8247c129e08df0489816940f820777040a834fc191a08cd040981efc0eea0b210012800d419d2003f042c8017c07de03f7010a80f5c07b20fbf05d583afc09c20625066d8147c0a320cd5027d813fc0cda0e29055c805e4114e055f01018165406da0da7067380ebc1acd005f84a78401c072a005380748223a007f08fd01158247c119a0c8d06448321c19060cad03e08237c0eee0815069f81dd40f7e0cdd04098084c03d2051f027f805e402fa095704ad807e404020cb30477832dc197a092f063b831ec19560c8106428327414b6052506518150c05ae00f902de80bda006b096104b28366a004b07c1040a82c84123a083d04d281af411fa0aef012680954001e047b046f8244c0b4a0777069f83234119a081303df81dd410ea0d6b00298229c09c2065f028f813ec09fe0c3d07dc8113c0402036d06bc8369c1cf1000f835b8247c08f606bd048e820f4134a08df0489816940f820777040a834fc191a08cd040981efc0eea0a410516828d4150a0a8102638132c10b2087507b18084c055e025301248229c0096065f04478003c1ad204f505d7818340ce601e905908019406d20da100ac83e440836041f020e8164c00aa05e90217815ac1b56090902b08335c03160cdb064e824b4190a0cbb0640831b419560c7505f880434010602d7007c833aa001f083d01248012c111e091304538197c049a0255043a808b4123e09a504a782334191a0c8906438320c195a08df02d281f040eee0815069f8204c0f7e0775047e8024c12ce08ef0075805c4033a000f027e836841a8200550484801ec1b5603e88007c23f4114e0875041e8237c102a07c103bb82334102607bf03ba82c8419aa093902708336c0a3e04fb027f830f41f72044f022a807e404020365020d83c040221000980138004c0d6e091f023d81af4123a083d04d28253c11be091302d281f040eee0815069f83234119a081303df81dd4004a00b1000482a64144a0d69027a82ebc1486066d0306819cc13da0b21049d80394114e00e1000782164169a0a17047780844179a0249003b801e407620d83077b812a418160ebf02f48336c0b32011302ad824fc09e1000f83e0820541642093b048e820f4134a094f064681ddc119a081303df81dd41ec60249003b801e400960033001b80ec4111e0cd706c18336c032e04db0217812a414be0ebe8004c004c004e0025005881adc123e047b035e82474107a09a504a782334191a0c8906438320c195a08df0489816940f820777040a834fc102607bf03ba823f404560aef01248003c10b20035049d8277409fa0a1d007282d34114e08ef00708084400ee007901d8801641b06032701b580d6c02be088f02448354c09b604b30004828dc00bd0009824480384048e0317023d81af4129e05a505218147c0a36017f050b819b40ce60cdb02178044c0012034f001f800bc0ad6099704cc830cc0b31015f84a78092401c20077023d81adc1606003d066b8336c02ba04db025480a5c142e005f81f782f2400bb060d002dc2b141825003580138003c10b2091d041e82694002606bd047e82bbc04aa022b0012811ec11be091302d281f040eee0815069f82c841426005b054e82d3409c20bfb04b48147c09fe0d5d00be80804006a048901ca83e02006b08df054e816940f820777040a834fc164204e1028c819b410b20b4d0509809240d6e091f023d81af4107a094f064682334102607bf03ba8223c01d20077003c8401c00760bd507c082984001a04c5023f812541d7e0a5d066d8149419aa0de704a18017400be08a7022780d74069a05b902a1805840069005b80138003c10b207c1040a82c8414260939048e820f4134a0013035e823f415de0249001281adc123e047b046f81ddc1a7e0c8d04668204c0f7e077504778084400b6048901ca8136c179204b10254812ac09d608a70192803841bce033d0083c3c5419a9005b801382474002606b7048f823bc0422000f042c81f04102a0b210509824e4107a09a5035e823f415de02490180800940162047b04a782334191a0c8906438320c195a08df0489816940eee0d3f040981efc0eea088f0074801dc00f21007001d8041c114e0de7002d8016419aa0cdb00af828bc02c604db05e4812c4095204eb014b80666064a033f0484809e403be056880b1c247411fa022b048f83234191208df040a82334102604c5023f8125409220f9f06b38038c1d7e04fb06558262c18260c8106f18139c1c160c9880afc284c17f60fbf00aec11fc092202968083c009c107a094f048e82694002606bd047e82bbc0492088f0074801e40d6e091f0477808440f82081505908003c10b203010115800940162047b046f8244c0b4a04ab01d78136c08fe049502488041c145e0f9f06b3813ec182604e70484809e41a710107841e8253c0492088f0074801e4075e065f0255801dc007607c1040a82c84200e08ef05098095404a60301047e81adc123e047b035e8237c0eee0d3f064682334102607bf03ba83f5c17f60969075f8336c19aa094506f3801f41286005d00be8113c0402035d001a804fc12b2015d061c400d6127202470180816940a3e051901928160c0ce6000d001780d3413320bbb017b8077c03d6057a8007c009c123a083d04d28004c0d7a08fd057780924004a00b104a782334191a0c8906438320c195a08df0489816940f820777040a834fc102607bf03ba8012c111e0035054e8041c001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87505e9821640aa20d330058400de0f82081505908244c09ea0a2b048e820f4134a094f02d281ddc1a7e0037042c803e410ea00e504538038400f203b105e28367c07ae0ab905d58157c0bd20598807cc28ac123a083d04d28253c122602af0453803e41b42088f002a803a400f1003783e08205416420a71053a828ac123a083d04d28253c191a) (ReplayFast.packedGroup 0 0xb18577809041ec6))))
def a21 : List (Nat × Nat) := [(4,0x8083f81e00c206082c01500a003f81a00c00560280120080019), (7,0x4041f20f007003081820b105401fc0d006002b0140090019), (18,0x10107f03e41e00e006703081820a805081fc0d006002b0140090019), (26,0xddc0c20510278138092045021809e042011004801e00a), (27,0x2500f907b03d01e00e6072038019e0c9061030417c0bc05c02c01500a104202000fe06803001580a0019), (31,0x5f029c14c07e03801b00d7068033818409e04e023010a08003f81c40c005002400b401c00d), (41,0x1c00b403000e4052019), (45,0x3b41d00e506c032418c048), (46,0x3e41da0e506c032418c048), (47,0x2500e0056829410a06803000c0052019), (65,0x1f80f007203801920c505e02c010a07f03401800a0030), (88,0x2e00f0070035c1a00cf06303041600a1049023811408003f81f40e2068030014006002e), (131,0xddc0c205d028813c09c049022810c0420110048014006), (174,0x64c2c985c41820bd056828813c07f02780dc044019), (204,0x17c07e03801880a404e823011008504001fc0fa07103601980c8060026810806a022009002800c004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91f068c8124c10b20031010b823bc153a0d4105218147c0a36090904ae814e409c6067503378002c0d6a0593067082b940ac20cd700c58378c19b50005854082474107a09a504a781f0411be0777040a834fc191a08cd040981efc0eea04d1026982e5409620055057780c74123e048d05e58125c111e0859075f8043c00960031066d823bc02260a9d00028254c0712051e802ac20f401c2094f04668323419120c870641832b4102a07c103bb8204c0f7e07750124801dc00660859024480574111e0cdb05818044a0067083d0646820540f82077704668204c0f7e07750025800cc111e0cd700cb8336a004b002704898237c001e04fd049d8247411fa022b0004820f4134a094f0009816940f820777040a834fc10ea0967013680084114e065f01b4805640b260d6102f6829bc1b0604d3026b8114c00aa03b30520828d4150a0ae7028d821640c1a0ab900128060c0492017b057782f34063e031d010b8086c0d06091f047781a9c01370527029f40096107a094f0025801e4111e00f1021581a0a001f0027048e823f404560009041e82694122608df0646820540f82077704668204c0f7e0775000982c84001e0aef05e680c7c063a0d5f048f83464004a097d051e828fc14ea0a71001a8026c01d2021700a8800fc017100e9848f8237c0b4a07c103bb820541a7e0859024980fc407de03d905a7827cc072e063b00af8147a007f003f0477402e617420c0b026c4026e1a32083d04a781694102a08750010809b4114e065f0341819fc157a06470322819240c760607044782424157200e900058026c10b2049301f88136407de03dd008b8401c016700b900594026e01d2094f0025800c4171a009b05c340096123e0d1903e082054164208fd0115820f4134a094f046f8244c0b4a0777069f8009414820a8505408216410ea021704b3823bc068a00210270816ec0baa051f027d830f404da08a700b08197c1712018680b0c229c0cbe010d81b2812b4089d0025848f834640f82081505908357c11fa083d04a78237c122605a503bb834fc004a009302378117c114e0151010b82164092603f1026a80fbc07b204b101fe827cc072e0c03052180434027e0c1300afc13ec15710151848f8237c0b4a07c103bb820541a7e08ef054e8138417f60345028f814640a8205bb02ea813ec0c1a067505aa82e840d650093868c81f040eee04d1026982f2c092e0c0b042c8085c00f708ef0036c2a74007f05bb01a2400960f8208150590823f40456083d04d281ddc10ea096700108134c17960859010b823bc153a0e1b07d34008610ea083d02388117c1f9608a68007c009c0f8208150590823f40012091d041e82694129e0913064681ddc119a081303df81dd4002603010129809540492024d00128003c12fa0a2b0519828fc14ea0a71001a833a40042003f042c801ec114e045f0036401ee049200e106f3835ec1b35006d848e823f40456083d04d28253c11be05a503e081ddc102a0d3f0453812ac0cbe04d9003681224111e00e9003c80ebc1ace0f9f0028c13ec0a35003f83ba81efc102608cd03bb81f04102a0c8d047e800d404920255012980c041642022b041e8237c0b4a0d3f00258256c111e08ef0233813840a3e04ff00bc808041af20cdb066a838a4114e04ab026c81234007d002183ba81efc102608cd03bb81f04102a0c8d047e800d41642083d04d2821d41ad608a7022f8014410b20057026c8129c022e0020802bc20f4191a081503e081ddc119a081303df81dd40912047f044783afc01d20cdb057c8335200a30913047e820f41ad608a7032f821d4045609a504a78237c0b4a0c8d040a81f040eee08cd040981efc0eea004b00758223c02e200f103418191c007f091f018e800fa004b024d01248095404a60939047e808ac107a09a504a78237c122605a503e081ddc102a0d3f064682334102607bf03ba82904146a0a8505408216410ea0d6b00258259c114e088f00758117c0cbe0171007882e5c0cfe068304848181c0c1a063d032382ae4123e09c5018e8084c04c2009300f4801ec11de051f0028813fc1a020fb900be807e40a4e01508007c09340492002703e082054164208fd000482474107a09a504a78004c11be091302d28003c10b20a13002f8009400ae031f018e8247c179604930238811bc08be04d501f780fdc00f208a702588188c0c3a03fd01ff80fe400b20c0307eb80434027e0ab9027d819740c09013f832d803e60c760684802bc2474107a08fd012682164004a09a5012481f04102a0b21002f8284c059e030104a782334191a0c8906438320c195a08df0489816940eee0d3f040981efc0eea00570254812c4095608a700708379c00ee0079066a8016419b6015d075f8134407de03f702378119c07fa03d9044783f5c169a003b007c8188c1806010d009f814341ac2065b032e82ae2027f0939046f816940f820777040a834fc064a033f04848304c09f60ab9032d818ec0d0a028b00fd404360b4a066f02898358201f3091d047780864127208cd040981efc0eea091f0317813ac03310057841e80934004a07c1040a82c8414260249018082694129e08cd064683224190e0c83065681ddc1a7e081303df81dd409aa04d30249811fc092a049102388117c123e007904538015c19aa0cdb00ae8038c13160bfb06558378c153a0c93016a8077401630211017b40096191a081503e081ddc119a081303df81dd410ea0d6b04538117c1aa204d305ca81244022e04ad0010c30641d7e0051073c4003e0492083d04d283234102a07c103bb82334102607bf03ba8012c111e046702688134c091a048902478003c035204b104538065c01c20cdb06f383352001f091f018e809340f8208150590823f4107a08df03bb821d41ad6096700108229c11de04ad054e80cac1f4d0009801382474107a09a500098237c122605a503e081ddc102a0d3f035b81af408f6091f00078002414560a3f026481334004a0d69027a82ebc0c0e066d0306819cc010600370124836540161) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd000580e140ba60908805ec229c11fa022b04668204c0f7e077506ae805f403f2020100a082efc15e200bd014a8036a006308df048981694127609dd027e81f040eee0815069f80394114e000502338223c107a00e1050e82a04123a09a504a783234119a081303df81dd4149e0a5704c5812c41b060363026a80ec400f20249057782f34063a) (ReplayFast.packedGroup 1 0xb80258135407620059001e800ec19ae0ba7042c812a409660327066d812d4169a036b075f823bc13120a1701f78086400ba0bc9005e825bc005e))))
def a22 : List (Nat × Nat) := [(2,0x4001f20f0070036018c0c206082e015e0a805002100fe068030014009e04802000dc032006), (4,0x2020fe07803081820a803f81a00c00560280120080019), (5,0x6ee0a704d825011808003e41e00e006c035c19c0c906303081820bc05b02c015e0a8051028013c098049023811408804382100fe07103401800ac050024010808003801b80d40520270128088032012005002000c004), (7,0x3f81e00ce061030415008603f81a00c00560280120080019), (16,0xf907003041720ae05401fc0dc06803000c001c008), (18,0x7f03c019c0c206082b81500a003f81a00c00560280120080019), (24,0x8003e41e00e0061030415e0a8050027c10e07f03401800ac0500278120080019), (25,0x12807003081820bd054027810806803000b404a019), (31,0xfd07603801b60d006482140c004c), (40,0x74039c1b00d70680324110048), (42,0xb883801840c105e82a013c08403f81a00c004f01b80c0032006), (43,0x4a01c00c206082f415a0a804f027010c06803000c005e019), (54,0x3f41d80db066832410a04c), (61,0x7e83b01c00db06482140c004c), (73,0x4001fa0f907003241820b805802bc14008503881b40c0040), (77,0x7603ac1b80d0066823009804b), (88,0x17c07e02000fa07a038817009a03c), (89,0x9482b80dc03e01800bc05400e), (92,0x8003f41b40c105c02c015e09e04e0248114040), (116,0x2000f907603801ae0d006103041600af04f027011808503e018009002c), (124,0x8003f41f20f607983a01b0078), (134,0x7b035c1820b805b829813e036), (159,0x8003f41f20f307403601ae078), (176,0xf9070035c1820b8053027c0c0036)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x1709a504a783234119a081303df81dd4048e0251012a8092400aa0079003b82c0c0015
def a23 : List (Nat × Nat) := [(5,0x17108003e41e00e006c035c19c0c906303081820b605802bc1500a20500278130092047022811008704201fc0e206803001580a004f024010007003701a80a4032006)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2098 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2098 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2098 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2098 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2098 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2098 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2098 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2098 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2098 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2098 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2098 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2098 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2098 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2098 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2098 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2098 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2098 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2098 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2098 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2098 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2098 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2098 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2098 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2098 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2098 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2098 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2098 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2098 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2098 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2098 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2098 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2098 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2098 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2098 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2098 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2098 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2098 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2098 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2098 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2098 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2098 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2098 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2098 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2098 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2098 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2098 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2098 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2098 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2098 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2098 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2098 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2098 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2098 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2098 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2098 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2098 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2098 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2098 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2098 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2098 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2098 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2098 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2098 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2098 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2098 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2098 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2098 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2098 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2098 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2098 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2098 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2098 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2098 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2098 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2098 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2098 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2098 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2098 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2098 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2098 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2098 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2098 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2098 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2098 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2098 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2098 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2098 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2098 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2098 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2098 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2098 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2098 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2098 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2098 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2098 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2098 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2098 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2098 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2098 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2098 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2098 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2098 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2098 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2098 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2098 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2098 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2098 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2098 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2098 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2098 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2098 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2098 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2098 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2098 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2098 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2098 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2098 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2098 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2098 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2098 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2098 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2098 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2098 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2098 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2098 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2098 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2098 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2098 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2098 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2098 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2098 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2098 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2098 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2098 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2098 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2098 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2098 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2098 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2098 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2098 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2098 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2098 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2098 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2098 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2098 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2098 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2098 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2098 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2098 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2098 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2098 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2098 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2098 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2098 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2098 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2098 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2098 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2098 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2098 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2098 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2098 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2098 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 61, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2098 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10429) : outRef i%2≠0 → outRef i/2<2098 ∧ newAt (outRef i/2)=i := by
  by_cases he0_81 : i<5184
  · by_cases he0_40 : i<2560
    · by_cases he0_20 : i<1280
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
          · by_cases he15_17 : i<1088
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · by_cases he18_19 : i<1216
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
                · have h := routePg19 ⟨i-1216,by omega⟩
                  rw [show 1216+(i-1216)=i by omega] at h
                  exact h
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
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
              · by_cases he28_29 : i<1856
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
        · by_cases he30_35 : i<2240
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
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
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
        · by_cases he50_55 : i<3520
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
              · by_cases he53_54 : i<3456
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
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
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
        · by_cases he70_75 : i<4800
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
          · by_cases he75_78 : i<4992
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
  · by_cases he81_122 : i<7808
    · by_cases he81_101 : i<6464
      · by_cases he81_91 : i<5824
        · by_cases he81_86 : i<5504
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
              · by_cases he84_85 : i<5440
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
        · by_cases he91_96 : i<6144
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
      · by_cases he101_111 : i<7104
        · by_cases he101_106 : i<6784
          · by_cases he101_103 : i<6592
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
    · by_cases he122_142 : i<9088
      · by_cases he122_132 : i<8448
        · by_cases he122_127 : i<8128
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
          · by_cases he127_129 : i<8256
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
        · by_cases he132_137 : i<8768
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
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
      · by_cases he142_152 : i<9728
        · by_cases he142_147 : i<9408
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
        · by_cases he152_157 : i<10048
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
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
          · by_cases he157_160 : i<10240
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
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10429 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10429 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10429 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10429 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10429 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10429 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10429 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10429 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10429 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10429 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10429 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10429 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10429 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10429 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10429 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10429 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10429 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10429 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10429 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10429 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10429 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10429 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10429 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10429 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10429 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10429 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10429 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10429 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10429 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10429 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10429 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10429 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 50, newAt (2048+i.val)<10429 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2098) : newAt i<10429 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
