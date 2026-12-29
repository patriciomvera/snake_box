import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x38e853214a452814b50d2ab14feb347034c0ceaad5aac8cba06242373884230386022f3858cb9024cd650474d5c0ac42b30ad82dc0b1c70a1fd87f4060082b087c21e1ff47fc08687f01fbc21908602161f947e4085470c1c1c74404181051c381011c207001bfc10003fc0fe1bd80fd else 0x63192186309235585d6162da52175830a5c260d8152954a513fa4a013e9960727fcfa55c9ca2525f57235c88a243f1d5e427dcfa2578eac91e48def1ec87931e688092094e49546881c545c81b3904823ab216091a80d2d1afc6b21c5c741364c73a363950d1ce4d8c541d5051604607) else (if page < 3 then 0x6cd1b336e71b996c91b236ea9b9409602560951bab09442506e6024f6e4024e6e35b3e6cbc13e04edb4104ddb3f04d81356cc41346cac1336ca9b29ad36b42ac9aafaab28bf851a0c0d30114d3531d4ca53314c92ef8bb45cecbb72ec939c6540bbb4f393cd2ecd7365cd0bb64e79728 else 0x729caeb72d8a9d72d4ae98261cb47f78ad87f75ca5ae4eb74ab3e09a1ef9b781f447c6211dbb3ae8eb92adceace7fbdb0d1b346d21d547547d99f731910646ae46b72ab345ce173c5df1889ba16e82b90adc44e813d5b42747db3774a9d207462b70ad3ab43ab2dcc30e103850e4838c)) else (if page < 6 then (if page < 5 then 0x736ebbfaeeabacae96b94add6b53ad22b2cac02ad03174c6331e8c7231a20f986b8bcb7bd8bc282b4bc57b8cbc07b8a1ab2f25ef32f05ef082a8bc4829dee17ba609d2de1fff77ea15e2dfcb777821ffc2dedffa77e5e022bf8aa27318aa12bf0af82a7dcc17fc4adb2a6dca82b69fed else 0x8301796906ebd7ab924417e4d56f5a1565f8029682805d65e59ca43e5a060148a4967d59f200f9062bd1ae56b76ad52b49ac06ad152414b4529d49d8b794447c3541550d5f048c114387c0d4148dd143c7c2117b78ade254a8de217876b3aabc62d83ac0e9c738502e40b50864205cd9) else (if page < 7 then 0xab5192d64a99618de61af86c21b791b6be7af86bd3aef6ba8ae5eb78ab4d8a4627d89a639e16f63558de859a44363a644285b6bb7614641faf82bd2af06bbcaebaba7ae5ab77ad56b4aab497db83a17fe5fe57dd5fc17e68b9eaf591a96b15df977c5de179e831177b5e360b6919579b else 0x9e007d51f6c7d8218485b216a63a98e085e9df885898da6359dea77998d06de1b986e11df87781dde5fe97f077b1dea7511dd65fa97e674d9d325f80691ab28981aa76b4226a6aadabc8965ad36ab9acb89963f56ac23ff6b0a25e6b362678fddad189ae3fb9346be8af8abd4ade6b57))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa282728a19e725a19a8b746dd1e146e11d2471670d9c3270fa27670ea12e70ba12a6ef454689aa2668853bb4f263bbcf033bda849a192841a100e77a17e63fa17a84ea11e606372684498168433210ba62d3c8df238490f23948ee2cd279f2cb67529d38b309dfe77b9d2a7499d2278f else 0xa2d2906601580460f984260ea7a961227af61068849ea27aca2067a69eae8809eba8839e9d846a45e7ada20a7aaa1fe900a4556e35c1d6e45ba56e65eae78e9e1d7b75eaa78c9e2674456b15d256c15b49d9676353f54fe53fd5565555554a33533f4da53404d6934f4d0a7279c9a729) else (if page < 11 then 0x6e05b7e6dfe64e993264b6f5e64aa651bd6992698fa5edb166c45b126d866126d81b679841b5f983db659839b649836977a019a1a68a5a216875add6b8a945650193d65fe7eb65f28c99fa68cb660291aa31d985a3327ea660691ba32291962b98ab63d27cda2cd8f6a2ca8b5a41e8b1 else 0x818606783520d99e5e99fa68aa139d19fcd7ec1fbd7ecdfb580760209dc5f587e22a08a816a02a805f337a6de9d7ad1eaa7a7df1d9cc299da659dae76c1dc276f5e449c5698478f69c3a60297f7439d0f75429be99f5c3170c9c3c70ddd0073fdcfa73e297a73f699573ee992a5da993)) else (if page < 14 then (if page < 13 then 0xa89a9e3873a7f7871e7f2a7a21ca9fd2a27a7921cca8f29e6a896a4585269d5861a9d8860a7d6a8669d4a8eaa1784920eb845a112846a7b884561209efa1199ede9b29eee1179ed69af84727baa8569ae845211f9ef61189eda9b1847a7bca88e9b09ee6a12a6b6a11a886089818206a else 0xa98e90b9142a1ea442a1daa2e4128f9e3e58f8a3618d723838e1e38ba346384a34e8cfa3568d6a7ba31d8c563478d2e8bba2f634aa2ea9dea2e62c58bba2f18bd688da6e288aa23e2efa22e8918a7280c88b623b88da23188c227389ea81ca07e9f2a936195872e7f587167f1a7961c9) else (if page < 15 then 0xaa12a85a50e552953654b952a548952694a95a2a48a53ea47a9faa9a941a50aa906509a902942a90a926933a4c392fe4c293064dc937e92f939a932a8d64e493a2a72937a4e5a8d24e991c247491e292091ca476a47aa2c91ce91fa8a647da496a2da8ae43390ba44ca436451a44aa1f else 0x8d923238b2e24fa932152a8ba092a8429df779e9bd71a9b86a5ce95fa5498b46032913a3fe8eb4df51f4a260f32a16e83e24727741baebfb96d65b396ca5b1a582961a5925c1a58a965971a967a962a87a58e966a5a2a59aa22a5aaa6259f965e5969652593964a5a6a5625ada94295d)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x47748c222fc91621e63a81984660567673b19a23a211c959c9bd8478896a15a8281cd06af5aba6ae1aac6a5da5c5e157615d3174759ad64658d15f14048b242c6cb172c54b0d2c14b012b8caab2a50a912a08a7f29eca6a2990a43287c99d20dc75096e25a1aa6ea99aa5ea9490da3f1 else 0xfa03cb0ee02200874127041c10403b4d1909801410292c6bb13250d91fe3998e5e394875203b7e55e6a7935d8100023eb6bfd9bd66d59b25aed70c5aa1587561558057613154c493104c192eb4b592c44b0519b4611162457915b3b20ebc3a68e8439fe4918eb0d1288f4d0ea0d1b06) else (if page < 19 then 0x45122ff39b62a839adbc78a922a136fa28c8a2a4238aba29474e5f7674b612f7d09c9777d1df27b658625348f923e4120c3d3d3883da91f63410d0132809342ef48021ffcb7184fd8722f34b84194d4ec32e14da329cc930f4054e14e85250ecc614147862b184455114d00f011ac461 else 0xa0b682ca05a7a19e827ca9e767e89e7a7f09e127839f9e7e59e067d29d667589f267569aea93d9fba7d89f426f49f1a7389cde65aa3868199a6e6949c667099cd272c9c926829c0e72b9c8a72098be7119c165f19bea68b9a2263b98e65ff972663e98125d27e0df829069d44750e303)) else (if page < 22 then (if page < 21 then 0x64467de8b5d6002b35b8aa3eaa0fa3f28fbaa32a8aa29e9cca72ea74a69a9a5a1da9a4a99aa64a62ea5ea09683da0f283ba9aa83aa98aa5ba71e9c9a82ea3ba722a39a7d69aca6ae9d2a7469a8a78a9e1a6a69cfa5b296ba4f293aa3de938a38287da2c28afa1ea8c6a3168aba0ca830 else 0x70408fe88d53684d991da3c968941af87fa7e9dfbc4a6a83504a988181b561b78a054b46d023d8dfd5c6246a7a2240e34576e26d0788c04146353334561489881636f4d924523bb1c62578933b458d1b90d520c39d509004ce908d3bad1e047891df0b9d7263c6e77548d961563156fc) else (if page < 23 then 0xf968380f7d6cb6cd55cc5be17029b296fa0ae620a811931a8e75e7387822c43bd46931b5973f31291e77ab01af7e81d91943958b641a50f99ae6bd88e4695945e3d399b59be4690e9f68714a931aac3e3bfe21423985e264a05c470f8efd20b48ff993e827244d6e56b3cecc232d6cf else 0x68c05f28ead0913ad94ba2450c776e7a4bb8cb58995fc9dc50b8644463ad7e237ac39d463c3027100afa92e66e01a10dd05f3158a5c6e32c5cd55a30c92165572da833fc1cdf31012ef8b6a1be5b1cfe38381bf36285701571536757395633c919e7009da1988f25b940bd7a60dd030f))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x1e202e65fa515a7b426a671843649b182d5649624b5c4e2180b52244291d7cb0cda65d978839f096c3031fdd85c3158697823dc17470220d0c5e4c997525dd523e67f52587e268051912340017101a3d28a6d3ba5894e818f097bd2e8a1fe9b6d92f6c5223a71041b231fa4cb0c41976 else 0x2181768fc22998a1ccf533d0cf32eb0b562d51af06bbdaee617585b84b612cb1a6c67b19ac65b18ec61b182c53b14ac51b12ac49b10ac3db0eec3ab0b2c1db066c1596dcc5b88d28000c6427813c52310da57062facbdb6454a160bc93579aa435b4595ddb777e7fc9b59f538b847cd) else (if page < 27 then 0x2fdc2ff473d7d2310a6df1a643870c603663c747e1944256c215e2f77116357338ccdf3348cd1109c00901640584300d3f158c5621590566125c1cd07281d2072c1d407181d507300ba02d80b302ec0b802d00bd02bc0bf02d5f257cd594460220f283c6362914e45e0a0c05f10f8648 else 0x57be1e53b41287006d65a2228aee28422af4d39ea37f1463b8b0e03f5f664814c65674285d67514e15ee2844b123da4fbb26415a2705222516b5a341b248cd08fc7e310e0a4d900663d4ba135350780a8029ca4f7eae64606c5fd07e85c351a6ccc8242e63370e65d728e8311589c388)) else (if page < 30 then (if page < 29 then 0x339c2c4998dc3a97852936831a0828192885a9184ca09a4cc988cb884f0c06287ada0e887d5f6980823b25a48db99a25d656ca1df4b1d5d57669fd19ada5df9804f167079d7b97542f497d1c068e78a404c0de27879044d4fb22499b3623f80c52ee22fa39f521a31c4cbdbb01740305 else 0x3e25d82850314536cd575c504443c2dbd0110e5751a1a5e002b07a006fc4400b781f0312422795c032795be5769634085669621302b64132e8e1f8670cf8d57f26548a15c3890f410809765567aa1db90d8e8239ba5e0577542cb881948c8b1a21ca0a23ed4ca26603148c502be4a52) else (if page < 31 then 0x3a41800423a1a79b965d1240431a58a011870263ee307479e0c787da027c39a6d01ea1684cbb90bb808b1bf282231306e22fd42be88dd1643f996eb737828f51ae1e387a66c1535e3c7234c68798f0442963c43f81c9a350b6265c31e15fe092651d20841ea19ec4510921fb46d781e9 else 0xb1b800137b8ded0a8db2583ecdec53400ca4d04c8104e54d115e5bca07a11ba57801440515318035639c2e24c1b711a56e20a88d56d8cef458a9fa50610fe5a0851a86534e8f)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa020c488f6125015b45ec4a9800031f857da1025381d780d02a74970321d048337c067162684502697de6b7219c55219e415d858a312542f22228010d00f867bdd28532950204f58b889c10120094255515e057e15dca7b5f25e9e047ddf463980a315fd5e62e655c657143fe06a95c4 else 0x26312ed7f354b6548e55b80bd9e33d9216db83a0105ea8c580d6df8c8f3d71378b238b162c57562bc12656d0aad0c556f25c550a573315cb5a3075f756e7150e65ac32274ef31c5650b0389fb20d9983f95a97cb0d9c153052413a31ec7b003c4d6538dded403557e102c40125f314bb) else (if page < 3 then 0x4b853598695bf71386fdab89faf2e08f3077d428280086fe3cd82811e95acd0f216814a055c7097428a8815faa8f78cb79d71dda49955ca09383db5a257e594917bf33525c05ca4e99411d5c157204a77bfc97bb83ae0e4e9d25416705eb678ae0e95452e55b40cdd55788932bb8808 else 0x94e607f078d0358f8a6193112e0e57954a92d8c12f62395241cbc3490489bef5b9c316083411415268e3a6a955098fd4049c7873534367fd639e2fe49b9eba57350522f100e161a9b5c16ce1e625281315f21c7503987fd9c40ced9a1c6569c143b703955b2413982b5791437b83859d)) else (if page < 6 then (if page < 5 then 0x6b3cfc60d82e0e49aee0eb83972c6c4ee0eb83ae0e554496d5480c6941285af8cd2e0e8f7ee0e33f2e0e7a2d7da7af1433b83a3d55f655914f3665c56a53cc5840c5d5749bc90359d1859f67f88372151095636b8d14210b8390b2a0185b1b83ae0e0ff03ca2a413f352827ea26c819d else 0xb83ae0e1d3023d04e6e0e23e0e3d4eed2eeb83970ab83ae0e9c20061b83ae0e25248510da9a09a22ae0e0cf6e0eb83ae0eb83ae0e567a454b83ae0e0d72e0e0ff6e0eb83a5435d86e0e3cae4edb83ae0e8cec5b049c64ab18583b53cb036457a2e0e8e4e39235dee0eb83ae0eb839b5a) else (if page < 7 then 0x42ae0eb838065875e3420561245984d593b83ae0e8d044eb0cf2e0e596ee0e287ae0e34827f18e19d277a6664256a97828dfd7f457a6e0eb83ae0e8d0c4587de55b733bee0e841291e74fee0eb83ae0eb839d82b8398ee49e8536b838ec103c2757840dede49d6e0e7b715a2b83ae0e else 0xb83ae0eb83ae0eb83ae0e0d8ee0eb83ae0eb83ae0eb83ae0e30dee0e8456e0e34e6e0e03b98dbb838f7eb83a83bb83ae0e756ae0e70d4cdab83a5e45f024e232e6e0e66fcc8eb83ae0eb839a2748a1eb73486e0eb83ae0eb83ae0e8d2ee0eb83ae0eb83ae0eb83ae0eb83ae0eb8380b3))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2d2e0eb83ae0eb839284b83ae0eb83ae0eb8398e1b83ae0eb83a8b5b83ae0e86b2e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb839d23b83ae0eb83ae0eb83ae0e090ae0eb83ae0eb83ae0e0852e0eb83ae0eb83ae0eb83ae0e1ff2e0eb83a93db838c33b83ae0eb83ae0eb83a448 else 0xb83ae0eb83ae0eb8387b1b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e0fd2e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83928b0a4ee0eb83ae0e0d06e0eb83ae0e4fe13d7b83ae0eb83ae0e9846e0eb83ae0eb838f9db83ae0eb83ae0e) else (if page < 11 then 0xb83ae0e9d82e0eb838f68b83ae0eb83ae0eb83ae0eb838249b83ae0eb83ae0e0f6ae0eb83ae0e0972e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83a3f3b83ae0e0861400b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e8feee0eb83ae0eb83ae0eb83ae0e else 0xb83ae0eb838d0ab83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb839ca6b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83a1c0b83ae0eb83ae0eb83ae0eb83ae0e9de6e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb839fab)) else (if page < 14 then (if page < 13 then 0xb83ae0e085ee0e9df6e0eb83ae0eb83ae0eb83834fb83ae0eb838bdcb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb838121044ee0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e35e2e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e3f3ee0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83a0e59e445e416eae0eb8380d7b83ae0eb83ae0eb838219) else (if page < 15 then 0xb83ae0e3e9ee0eb83ae0e3eb2e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb838304b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83a50c8866e0eb838109b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e7c4ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb8383d633a6e0eb83ae0e)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb838bdbb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e) else (if page < 19 then 0xb83ae0eb8383341946e0eb83ae0ea00ae0eb83ae0eb83ae0eb83ae0eb838cffb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e7ebae0eb83ae0eb83ae0e)) else (if page < 22 then (if page < 21 then 0xb83ae0eb83ae0eb839cb5b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e1786e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83a728b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e) else (if page < 23 then 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e8d200e8b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83a03db83ae0eb83ae0eb83ae0eb838d2ab83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb838cecb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83a423b83ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0ea112e0eb83ae0eb83ae0eb83ae0eb83ae0e) else (if page < 27 then 0xb83ae0eb83ae0eb83ae0eb838c31b83ae0eb83ae0eb83ae0eb83ae0eb83ae0e83dee0e83cae0eb83ae0eb83ae0eb83a354b83ae0e8d4ee0eb83ae0eb83ae0eb83ae0eb83ae0eb83a193b83ae0eb83882ab83a356b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e59fee0eb83ae0eb83ae0eb83ae0eb83a1ebb83ae0eb83ae0eb83ae0e20a6e0eb83ae0eb83ae0eb838f3eb83ae0eb83ae0eb83ae0eb83ae0eb83882bb83ae0eb83ae0e83e2e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e)) else (if page < 30 then (if page < 29 then 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb8392b4b83ae0eb83ae0eb83ae0eb83ae0e8796e0eb83ae0eb83ae0eb83ae0eb83ae0e else 0xb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e7f68129b83ae0eb83ae0eb83ae0eb83ae0eb83ae0e0382e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e) else (if page < 31 then 0xb83ae0eb83ae0e9f82e0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e else 0xf42e0e03480adb83ae0eb838118b83ae0eb83ae0eb83ae0eb83ae0e574ee0eb83ae0eb838d00b83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0eb83ae0e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1bc07e02f013ed01e80b401bb405a025006fa02d0128037d01680ac01bd80bc05a02b948467c81a40720299402a00d003801800a404c0249402a00d003801800a404c0089402a00d003801800a40480089384964e1179302980cc03601700a004e0229302980cc02e014009c044006ce037013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013c9014806401a00b005002501149014806401600a004a0220026501a80a404b680a404a005d405a029012c600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c008003201600446013005801c00800320140044c81640320159902c806402f640ae01900bc5812c05600f006002e0120034b815c06e0179701b805c00f5c06e017003cb80dc03e017ae03700f805f700f805c00f2e03700c805eb80dc0320179700c805c00f5c032017003ee01900b801eb807c032017dc03e01900bfc032017003cc8254032015b205500c8056540aa03500aca80d402a005aa03500a8016a80d403a015d403a015002ca81540320159501a806402b5406a01900aca806402a005aa01900a8017500c805400ba8074032015e806402a005,0xdf10dc30d950d670d3a0d0d0ce00cca0c9c0c380bd40b700b5a0b440ae00a7c0a4e0a2009f309c50998096b090708a308750848081b07b7075306ef068b062705f805c9059b0537050804d904ab047c044e042103f203c403950367033a030c02df02b302840256022701f801ca019c016f0140011100e300b400860059002c0000) else (0x30417a04101efd01e80d405b7a07d02080f7e810407a02dbd02080f406bf408203d01ac101e80d403b0407a035016c101e80ec06b7207901c8067c80e4052019b903c81040737204101c8067c8104072019f204101c80a7c80e406a019f203901a80a7c81040720358203901a8066080e406a029b903c80e406fe407203700cf20370148066e408203901bf902080e406f0407203700cc101c80dc053e407203701af203701a8067901b80d40530407203701acdc2333605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802ddc06e02700bf701f80dc02fdc07e037013db81dc06e033ee037019805fb80fc06e033fc06e03300bfe037019809fb80e406e0179a8467c81d40720359a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803c01c00d4048014ea0350128057a80f406a015ea03d01a8097a80d4066015ea0350198097a80f406a033f406a03300afa0350198096cc06e035019f603701a80ce5c0ae01f00c005e02a013003b780bc04e00f,0xd6e0d3f0d110ce20cb40c850c570c290bfb0bcd0b9e0b700b410b120ae40ab60a880a5a0a2c09fe09d009a109730946091708e908bb088d085f0832080507d707c1075d06f90695063105cd059f05710543051404e604b8048b045e0430041a03ec0388032402c0025c022e020001d201a401760148011b00ee00bf0092002e0000)) else (if page < 3 then (0x3240d2049022e48164092045c9034812408fa40b2049023e4812408e045d20490238116f815c09e047b2057024811f1c0ae047003e3813c08e007ae04f023801f3815c09e047c7024811c00f9c092047003e3815c092047ae049023801f1c09e049023cf024811c00f5c09e049023dd02a813408b640aa049022e2815408a005c5026811400b8a0550268116a813408a005ca055026811714092045002e5024811400b8a0550248116a812408a005c5026812408b34092045002e5026812408b5409a049022d0426f4109ad0425f41094d0423340040010407c03c01c00c004140060020008203e01e00e006140060020008203e01c00c004140060020008203c01c00c00418208102080c604082039018c0810407a0318102080fc0630407e03d018df81fc07e01ffe03f017807efc0fe03f01bff01f80dc03ff80dc05e01ffc076037017df81fc08203ffe04101f807efc08203f017ff02080fc05f0407e02f00fdf810407e037fe04101f80de080fc06e01f8203f01b80be080fc076037,0xbf60bc70b980b690b3b0b0c0ade0ab00a820a530a2409f609c80999096b093c090e08df08b108830855082707f807c9079a076c073e070f06e106b206840655062705f905cb05b5059f05890573055d04f90495043103cd039e036f0340031102e302b402860257022901fc01cf01a001720143011500e700b8008a005c002e0000) else (0x3081640aa049f205902b8067640b2057024d902b8124033e40b2057024e102c815c033e40c205902be102c815c093b205902b8156c815c0aa019f205902b8156c815c0aa049ab8526ae141ab8467c81dc0b2057ab01d80bc05802b814808c016ab03580ec05e02c015c0a4046ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016ee057029805ef815c0a6047aa8536aa149aa8506aa119f207502c8156a80d403a01700b00550290112a80d403a01600aa0520220052a80d403a01700b00550220053a815408a015ba0550228057a81740aa053d7069815c0a75206901c80b405402981080255206901c80b405602981080254f0a4d3c2834f08cd3819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e0460076f02f813c01fbc09e04b023df027812c08f4d0a4d342834c06601700a004d02501100194c06601b00b80500268110019b40ba04d022e6817409a04bba04d02581172c0d604f025e581ac09a04bd604f026812e92141a484de92135a48467c81a40b2049a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008,0xdd20da40d760d470d190ceb0cbd0c8f0c610c320c040bd60ba80b920b7c0b660b380ad40a700a0c09a8097a094c09360920090a08f408c6086207fe079a076c073e071006e1067d0619060305ed05d70573050f04ab047d044f0421040b03f50391032d02ff02d002a2027302440216020001ea01d401be0190012c00c800640000))) else (if page < 6 then (if page < 5 then (0x79034819c093610abd842ab610a7d8429b610a4d842836109bd8426b61097d842536108cd8010006102f01700b00500105801c006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500104081840be059e106f81840bfbe07f02f807f7c0fe05f027ff02f813c03fbe07f02f815ff817c0ae01fdf02f815c09f7c0ae04f00fff02f815c09fbe07f030817ff81840be01fdf030817c09f840be04f00fff030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04fc205f02d813f0817c0b6057fa05d0268077740fa05d02afd02e815409bba07d0308177e81840ba01dc205d0268077e81840ba04ddd03081740ab840ba05500efd03081740ab840ba055026e102e816c09bb207902c8067640b204900cec81e40b2049f20590248067640c205900cf90308164033840b204900cf90308164093b207902c8157c81640aa019b20550248067c81640aa049c205902a8067c81840b2055,0xb970b690b530b3d0b270b110afb0ae50acf0ab90aa30a8d0a770a1309af094b08e708830854082507f607c70799076a073c070d06df06b106820654062505f705c9059a056c053e051004e204b404860457042903fa03cc039e03700341031302e502b70289025a022b01fc01ce019f01710143011500e600b8008a005c002e0000) else (0x1fc0f207702bf903b81cc06ffc0f2077039dd42d375092fc83d40f2075ba03d00f807803a81c80c8054ba03d00f807503901900a8034f503e81d406bf40ea05501afd03a81940abea07903a80d7d40f207502af903a815406be40ea06501afa81f40f2075fa07903a80d7e81e40ea055fa07903a8197e81d40e6035f207503980d7c81d40e6055fa07903a81cee2161b88526e2141b884dee2135b884a6e2119b802000e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f104081c40d3de07f03780bfbc0fe06f027ff037813c05ffc0de067017f781bc0d604fef03f81bc0d7fc0de06b017ff03781ac09fc40de04f017f781fc0e206ffe07103780bff81c40de04fb603b00f806d035019009802ced03e81b409bda0710368137e81c40da02dfa0710368137e81b40d604db484ced21278103c81c40d36807401e00e006903301900516807401c00d20660320120051d20790348127c81a4092029e206902480a7c81c40d2029f206903280a7c81a40ca049,0xc6d0c3f0c110be30bcd0bb70b880b240ac00a910a630a350a0609d709a9097b094c091e08f008c2089408660838080a07f407de07c807b2079c07860770070c06a8064405e005b105820553052504f704c80499046b043d040f03e003b20384032002f102c20294026602380222020c01dd0179011500e600b8008a005c002e0000)) else (if page < 7 then (0x17f08cdf81fc08003f81e80ec05e01f5f81fc08003f81d80dc05e01f7f03b817c07ffe07f03b81bff81dc0de05ffe07b037817ff81ec0ee05fff04081fc0ef7d0bcdf42e37d0b0df42ab7d0a6df42937d0a0df42337c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa0740360170079fa07d03a80f7f40fa07502efd03a817407bf40ea06d01efd03a81b40bbfa08103e81d7f40fa07b01efe81f40f6075fa07b03a8176f6153bd03e80f807b03901a80b403afe07d03d81cef2171bc8586f2157bc8556f214fbc8536f2149bc8506f2137bc84d6f2119bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b00388103c81dc0d377093fc83dc0f2077bb03d80fc07703901980ac036f703b815c06ffc0ee05701bf7039815c06fee07903b80dfdc0f207702bf903b815c06fe40ee06701bf903b819c0afee07f03c81dff81e40ee037,0xc710c5b0bf70b930b650b360b080ada0aac0a7d0a670a510a3b0a250a0f09f909e309cd0969090508a108720843081507e707b9078a075b072c06fe06e8068406560640062a061405fe05e805d205bc05a60590057a05640500049c043803d40370030c02a802790263023401d001a101730145011600e700b9008b005d002e0000) else (0x3641ae09904bdb0278130097049021802dac0b604f026012e09200b6b02d813c097049021802dae0b704b805f5c12e08700bdb825c10e017d705b825c10fae09f04b821f5c13209700beb82dc1320979904b821c02fae09904b821edc132097043eb827c132097b704f826412f3e09904b821ed013809804a8248108014d405a027013009504900535016809c04a8248108014d505a825402baa0950428056d412a08500aea82d412a085d504e825410baa09904a8056d413209500aea82d41320959904a821402baa09904a8216d4132095042ea8274132095b504e826412b3a09904a82171814c096047022010e0068082040c20418082040e20618103881840830104081e40830104081e40c3020790308106040f2071020c081e40e20618082040fa0418103e81840830207d03c8106040fa079030c081f40f20718103f81840830104081fc0e30207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe179bf85c6fe161bf8506fe137,0xc5a0c2b0bd50b7f0b290afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c60870081a07c4079507660737070806d906aa067b064c061d05ee05bf05900561053204dc04ac047c044d041d03ed03be038f03600330030102d202a302740245021501e601b701880159012a00fb00cc009d006e00580042002c00160000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1de0bf05782aefc15e0ab047f782bc1560a7af055829c11f7e0af055829ff41da0bd056de02c015a0aa0520230059d80bc05802b41540a40167602c015a0aa0520230059d80bc05802b415408c0167602f01600ad0520230059da0ad0528236f415a0a5046f682b415608ded05e82b41577a0ad0558237b415a0ab052d682ac14a08dbd05682ac14bd40ba05702b01560a20455782b415602beb05782b4157760af05682afe41d20b9054dc02c01520a60520220051d00b805802a414c0a40147402c01520a60520220051d00b805802a414c0880147402e01600a90520220051d20b90548297a41720a9053f482a414e0a5b9054829c14b5e0a9053809f9c15e0a9053d782a414e087b705782a414f7a0b50568296e416a0a9052da82a414a085ad054829404bca0ad0548296b41520a5042da82b41520a5e0060028413c09c04c00837817c0a004f825811c01edc05e028013a0940460072e014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8250110018d905c8264033b20b90508266e413209500cec82e4132095b9050826412b7209904b80676417209904bdc8284132097d904c825c12b7209904b82568413209704afb835c16e097,0xea50e760e470e180de90dba0d8b0d350cdf0c890c330bdd0bae0b7f0b500b210af20ac30a940a650a0f09e009b10982095308fd08a7085107fb07a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e4048e043803e2038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6082f41760adc105e82ec16bf00c005c82d816809801c7c03001720b60540260071f20b904c80e7e41720a901cdc82a4132039f905c82a4133f20c105c80e7e41820b904ce082e4152039f906082e4153820b90548267e41720b504cfc82e416a0a9b905a82a4133820b905a8267041720b5054fc82e416e099f905c82dc153720b70548267041720b701cfc83041720b7c105c82dc133820b905b82a6e416e0b504cdc82dc16a0a9c105c82dc16b820bf05c82def81700b7059029812c036f605f02e016e0b205300dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036bf05b825c06fee0bf05b825efc16e0a704bfb82e416e037b905b825c06f7e0b905b825ee416e0b304bfa02f01700b50590290129780b805a82c814809401a7a02f01700b50590290069e80bc05a82c814809401a7a02f01700b50520250069ea0bd05a8256f41720b504af902d81680b30510248065e40ba05a02cc1440920197902e816c0b30510248065e60b705980ceec16e0b3019f982d4166033ff07782fc15f7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805dde0af053823efc15e0a7047f782bc15608f,0xef30ec40e950e3f0de90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b860b570b280af90aca0a9b0a6c0a3d0a0e09df09b00981095208fc08a6085007fa07a407750746071706e806b9068a065b060505af0559050304ad047e044f03f903a3034d031e02ef02c00291023b01e5018f013900e3008d005e002f0000)) else (if page < 11 then (0x3981ac0ce064031c184046e6067032018e0c2043011b981ac0c8063830810c046e706b831c10fae0cf063821f9c1920c7043eb832418e047d7064831c10fce0d7064831f3c1920c7023e7832418e087d7067832418fb20d50648317901a80cc0640314184044e4066032018a0c20420113901a80c80628308108044d5062821408bca0d506282173418a085022ea833418a045d5066831410b920c50428117941920c5042ea832418a045d5064831410b9a0c90628117341920c5042ea83341920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02c014004080030417c0b805802800810006082f01700b005001030417e0b1020e082fc17a04180830417e0bdfe06002fc1740b604f00fbf817e0ba05b02b813c03eff05f82bc07ffe0bf057827efc16e0af01fff82fc16e0afbf05b82bc13ffe0bf05d82befc1760b701fff82fc1760b7bf05d82dc15ffe0c105f80fffc1820bf057e082fc15e09fc105f82dc07ffe0c105f82df0417e0b7057e082fc1760b7fc06002f41740b404e00f3f017a0ba05a02b013803cfd05e82b407bfa0bd0568277f417a0b5056e082f416a03dc105e82d415bfa0bd05d82b7f417a0bb05ade82ec16a0ad,0xe0e0db80d620d0c0cdd0cae0c7f0c500c210bf20bc30b940b650b360ae00a8a0a340a0509d609a709780949091a08eb08bc088d085e082f080007a9075306fc06a5064e061f05f005c0056a051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401ce01780149011a00eb00bc008d005e002f0000) else (0x3d81b00d7069031812c056f606f03601ae0c604b015bdc1ae09702bfb835c18e057f706b834c12fbe0d7069831fdc1b20d7063f083741b20d5f406e03601aa0d20620253d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406e03541a40c404a0153d01b80d806a8310128054d506282540abba0d504a8157d41ba0d504af903681ac0d306102480a5b60d7069814fcc1b60d7069f9836c1aa0d3f306b83541a7b60d706a834fc01c00d10670330190050de068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013bbc19e0c7027f7833c18e08fef06f833c18fa20cf065831f701a00cd065031011804cec06803341940c40460133b01b80d0066832811804cec06e034019a0c40460133b41ba0cd026f6833418a08ded06e833418ba20cd0628137b41ba0cd065f683341960c5dd066832c18bd40da066032c18408a02575036819c0cb0610228095b60cf065812f6c19e0cd065f403601a00c90630310111b00d006483181880880247403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648127a41a20c9024f4832418a049d10648314093d20d10648317a41920c7024f483641920c7d1064831c093d20d1064831fa41920c7062ec835c1920c7,0xfb60f600f0a0edb0eac0e7d0e4e0e1f0df00d9a0d440cee0c980c420bec0bbd0b8e0b5f0b090ada0aab0a7c0a4d0a1e09c80972091c08c60870081a07eb07bc078d075e070806b2065c060605d705a80579054a051b04ec04bd0467041103e203b3035d030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x7f837c1b60d7df06d835c19ffe0e106f817ffc1c20df04ff0837c19e05fe106f833c13ffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833f841be0db02fff83841be0dbe106f836c19fc20df06d835e020fd0708377f01ba0da06a033013805cfd06e835419bfa0e106e8177f41c20dd066f083741aa05de106e835413bfa0e106e8357841ba0d5066fe83841ba0dbe106e836c1abf40de06e036c1a40ca02d7c03641ac0d406402600b1f20d904c81676419209902cfc8364192059f906c8324133c20d904c8167e41c20d902cfc83841b2099e106c83240b3c20d90648267e41c20d9064fc83641aa099d906a83240b3b20d50648267e41b20d5064f083641aa059e106c8354133f20e106c8357841b20d5064ec835c132059f906c835c0b3f20d906b8267641ae0c902cec835c192099f906c835c193c20d906b8167841b20d704cfc83841b20d7e106c835c193b20d706a8267e41b20d706aec835c1aa0c9e106c835c1abc20df06c835fd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056,0xcab0c7c0c4d0c1e0bef0bc00b910b620b330b040ad50aa60a770a480a1909ea09ba09640935090608d708a80879084a081b07ec07bd0767071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000) else (0xfd07c83d41cbea0f306a82d7f41ea0f303afe83d41e60d5f907a83cc16bf20f50798357f41f20f5079fd03d81e80f306902c80e50007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070fe07803bc1d40e606701bbf81de0ea073033815c06eef06782bc0dffe0ef05781bffc1de0cf037ff83bc19e0afef07382bc0dffe0ef07382bfbc1d60cf057ff83bc1d60afff07883bc15ffe0f1077833ff01e00ed075039019806cfc07683a81c80cc05601b3b419a0ad036fe83b415a06dfd076833415bfa0ed07282b7c41da0ad036f883b419a0adfd07883b419bda0eb06682b7e01e00e90730390190068e906482a40d3f20e905481a7e41d20c9034fc83a41920a9f907883a4193d20e506482a7e41d20e5054f4839c152069e90738324153f20e907382a7d81dc0e8073831814c0668003841bc0dc06c0340141c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20a1030c041c20d9030c041c20d9050c041c20df050f0837c1ba0d18083fc1c20dffe06f83681ac0ce04f017bfc1be0d702fff837c1ae09fdf06b833c0bfbe0d7067827ffc1be0d7067ef836c1ae05f,0xe640e350e060dd70da80d790d4a0d1b0cc50c6e0c170bc00b6a0b140ae50ab60a870a580a2909fa09cb099c096d093e08e8089208630834080507d607a707780749071a06c4069506660637060805d905aa057b054c051d04ee0498044103eb0394033d02e6028f025f022f01ff01cf01a00170011a00eb00bc008d005e002f0000)) else (if page < 15 then (0x4041fe0f7077c041fe0fb077c001fa0fa07a03b01b80bc8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e4041fa0dd05ec041fa0ed03ec041fa0ed06ec041fa0f505efe83ec1da0ddfd07d83d41db0107f83f41f7fe0fb06d81effc1f60f303dff83ec1e60dbfd07d83cc0f7fa0fb079836ffc1fa0fb05dff83f41f60db8003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a41720798083e41720798083e41b20b98083e41d20798083e41d20b98083e41d20d9f907a83a40f30107c83d40f30107c83d41d3f20f705c81e7e41ee0e903cfc83dc1d20d98083e41ee079f706b82dc0effe0f705b81dffc1ee0d703bff83dc1ae0b7f707982dc0efee0f306b81dfdc1e60d705bff83dc1e60d7f907b82dc0eff20f706b82dfe41ee0e706bff83e41ee077ff07c83dc16ffe0f907b835fe41ee0f306bfe03e01ea0f207203500e9f80f507903901a80b403a7e83d41aa075fd07a835416bfa0f907a81d7f41f20f505afe83e41ea0d5,0xe230df30dc30d6c0d150cbe0c670c100bba0b630b330b030ad30aa30a740a450a1509e609b709880959092a08fb08cc0875081e07c70771071a06c3069406640634060405d405a405750545051504e604b704880458042903fa03cb039c036d033e030f02e002b102820253022401f501c60197014100eb00bc008d005e002f0000) else (0x7bc0dded0367a40d1e103077c1bddd02e7641b1d702b7541a9cf067734099cb065724091c7023714189c10606fc17dbd01e6e4071b705b6d4169b30596bc05dad0166ac155a901469c14da50526640319704b6540290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea07383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290107f03f01f00f00600202020fe07e03c01c00c00404041fc0f807803801800808083f01f00f007003001010107883841830107c83841830107c83c41830107e83841030107e83841830107e83c41830107e83e41030107e83e41830107e83e41c30107e83e41e30107f83841830107f83c41830107f83e41830107f83e41c30107f83e41e30107f83f41c30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07e8083fc17e07f8083fc1be0bf8083fc1de07f8083fc1de0df8083fc1ee0bf,0xc270c110bfb0be50bcf0bb90ba30b8d0b770b610b4b0b350b1f0b090af30add0ac70ab10a9b0a850a6f0a590a430a2d0a170a0109eb09d509bf09a90993097d0785072e06d70680062905f905c9059905690539050904d904a904790449041903e903b903890359032902f902a2024b01f4019d014600f000c00090006000300000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0xac05180b3e013007800c7802600e0018c304c0062b813002e00c78024c0e1e0070009f001800276809301a51824e8c027e008b0387801c00176808b01a51822e8c017f20f107081e40e2061f907083740f206102ef083741ae06102e815fbc1c20c90378184093f20f106081e40e2041f507883040ea071020fc83bc1820790378107e41c20c103c8184083f20d706081e40ae041f906483040f2049020fc837416e07902e80dff41960b703e812c06ff20c105b81e4082037e906082dc0d204101bfc837c16a07902f80d7e41920b503c812406bf20c105a81e4082035f905b82d40f203701afc830415207902080a7fc1f209903f81e4033f20f104c81e40e2019f907782640f206f00cfc83b41320790368067e41c209903c8184033f20df04c81e40be019f906e82640f205d00cfc835413207902a8067e419209903c8124033f20c704c81e408e019e106382640c204700cfc83041320790208067c41820990388104033c20c104c8184082019f905f82640f203f00cfc82f413207901e8067e416e09903c80dc033f20b504c81e406a019f905482640f202900cfc830412e079020805fe418209503c810402b008203fe07efe83f3f60fafc83e3ee0f6fa81d3e2070,0xe2c0e0a0ddb0dac0d8a0d5b0d390d170cf50cd30cbe0ca90c870c650c430c2e0c190bd00b870b3e0af50aac0a630a1a09d10988093f08f608ad0864081b07d20789074006f706ae0665061c05d3058a054104f804af0466041d03d4038b034202f902b00267021e01d5018c014300fa00b1009a0084006e00580042002c00160000) else (0x11200992029004d2019004c700b801e700b801e2809400b1402a0059402a005a803400b4602387003c280178017811bbefd179ff81f807e03e7f03e00fc078fe07801f80e1f80f003e01c3e01e00780387803800e0060f006b01c00ade00d40380153c019c0700276b03380ac04ef006601c0099e00c80380123c0186070f0038010ff818007e0207c03000f0040f006001c0081e00b603800db0c16c036c005b010006df80b403e00d3e016807801a7802d00e0034c305a00d3f815c07e0177e02b80f802ef805701e005de00ae03800bb3815c04e0176002b808002eb605700d805d680ae01a00bbc01580700166702b009c02cb605600d8059680ac01a00b2b815802e0167f02a00fc028f005401c0051800a802000a2b815002e0145602a0058028f805181e3c0146070f0038008f80146060e0030008f0c14746043,0x9ed09d809b70997097609560935091408f408d508c008ab08960886086e0856082707f807c9079a076b073c070d06de06af068006510622060005de05af058005510522050004d104a204730444042203f303c4039503660337030802d902aa027b024c021d01ee01bf019001610132010300d400b20090006e004c002a00150000)) else (if page < 19 then (0x1b40d602bf606d035f7033809fb81bc0cfa40ce027d2067023f7034819f781a40cfd40ca025ea069032ed0348197cc0e7ce067e5032fb02d812fd816c0a76c0a604bbe05d02df1030814708144093c40a204dc2051026e1028813fd80f4077c4082031e2031014c101880a6080c405b880b40530406202fc405e029c405e02dcc0475808f0810404384042019be03f00fdf00f805ff00f805ee80f403bb605bbb01dcf807e7403b9804ec406342021a2031a2021c404388026880371006c200dd004e200ff006c7803e780bc01f1a00d9a02d006da00d002cb005d600b,0x6e506c406a3068206610640061f05fe05dd05bc059b057a05650550053b051a04f904d804b70496047504540433041203f103d003af038e036d034d032c030c02ec02d902c602a50284026302420222020101ec01d701c201ad019a01850170015c014801350122010e00fb00e800d700c400b3009e007d00680047002700130000) else (0x29c1474a0a3e1060828784142099c105082678414209da104e82678414209fa104f82677c17e09fdf04f825efc13e097df050827efc14209fa104f825f7417a09ddd04e8256f413a095dd05082768413a095da05d02781380920456d82eeec13fb609dbb04ece822e7c13b2e09395049e802c014008e046022344163a20a1d1044d882274411b4208dd1047d8823e8411f1e0898f046e782bc11f9e09f047d7827c11f5e08f043e682b411b5a09d046d6823410b9608bc904c8226a4132089c704b821e9c12e087c504a821708144092045021810946087a3042c38217d81cc0a7dc0e6053f6075039fb035812f781ac097ec0de06b,0x7aa07950780075e073c071a06f806d606b406920670064e062c060a05e805c605a405820560053e051c04d304be04a90494047f046a04550440042b03e203cd03b803a3038e03790364034f033a0325031002fb02d902b7029502730251022f020d01f801d601b401920170014e010500f000db00c600a500840063004200210000))) else (if page < 22 then (if page < 21 then (0x17e07f02000fe07903701840ae03ee106e83541740a304f50014607f03e81e40e2069bc03e010007d03c81a00b003801ad801c008003c81840bc05000cec035c1a00c90620220090047f306982cfec1e60d3f707982cfd41e60b3fb07a83cfdc1ea0f3ef07582afbc1d60cbed075832fbc1da0ebf7073831fbc1ce0c7e9073829fa41ce0c7f7074839fbc1d20e7e90728317d41d20e5f207503981c80c205179828fac147ce0a3f3073f2828fcc1cbce0e5db069832f7c1b60cbdf06d834fec1ba0dbdd06d832f7c1ba0dbf10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdcb061e3830fec17e0bbfb05e82eef41760b3bf05e82efc41820b1c105882a7c41620adc105882b6c415a0a9f105882bf041620afb105782b6cc147560a3,0x995092408db0884081307af074c072a070806e606c406a20680065e063c061a05f805d605b405920570054e052c050a04e8049f048a04750460044b04360421040c03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01ec01d701c201a0017e015c013a011800f600d400b20090006e004c002a00150000) else (0x1900860420123841920b804c8258110018ff07e83841bc0dc06802800c1fe0f1060828c05ddc0be058028c05d600a304e8254059e20c905180a3e817c0bc05d82c81553407882d01620a303a00e006a02900a51825c032017fd07a03601ae0d505d027813809404902280a9fa0f406d83601aa0d204a0152980d5064831414607d03080b7501980c5051ca015006801c00d4060029002df01f808003e81d00d806102680f3fc1ec0db06c035c1aa09602b58028c11807d01e80d7c414608f03e81b409b780b0051823009a00dbc058028c11802c9402a00d003801800bc052007f1077828c0fe06ff906a828c132034d806b82dc1520a004c8063e41e20b0054828c133b00d505a82a41400990440063c41da0a3036fe83b01aa0d0066831011804ce106f835c17409c049022ac014608c03881b409bc80d4066032010804401200500180097007e830414608003881a0059dc0a304680bbb819a0a303680b80597007802000fe071034013c0610007083701b00d004c8182a414607f03881bfb819e0b0057828c05d0107f03dc1ac0a303c81dba01700a304400a3e41d00d506803341920c60245e01f00a304001fc0fa06801c00dc06bdc0b0051823805dfa0a302080fc06e02cfd05802b41540a404600b2500f907883a407003001480980117c0b805181e40ee057d405a028c138095d805c028c1400960440062f81600a304700ba000f1076034016007903480a6e01600a304400a3f41e20c1058028c059fa0f105e02c015a0aa05200b2000c105f02f01700b005180b2300a304c01840920380100058011820b805181e4072037c105c028c132028d60518278130097f905c02d414604101e80b6c014606d02080f406b7a0b5051810407bf20d705c028c132036,0x142113f2139c133912fd12c112851256120d118f116010c9106610020fd30f6f0efe0e9b0e520e090dc00d840d200ce40ca80c520c090ba60b770b140abe0a7509f909950966091d08b90862082607dd0786074a06e70669062d05e4058e051d04d404980442040603a20366031d02ba025601e5019c0160012400ce008500490000)) else (if page < 23 then (0xf1060828c102009d6067031c147820b00518124013e20c1051820406d9a0c5051812408bfa0f905e02e0146034be05c028c13c09801b7f83e41820a301b6d030417e0b704e0248115ec0d605c028c130036b404c01d00b003c01c00d404802000c80500110006c034017a0ba051828013c060d604302100ad5c08604200bbc010c08403867021810804ee004302100c1f00f007483901900c70347883941700b00548290110028e006a02000fa06102c01540a004401a80800295406a01f40f206102c0154088014bc03e010007903401600ae04101bd801c008003f81840b80500278083f419a0bc05802b414802cff07703841a00cf063023809d9e0c905302581100870036a0218108054cc0430210099fa0f807a03c01c00dc06002b41560a504001f2d010c08401a5f81fc0ef04001fc0ec05e02780fbf41f00f407803b01c00dc06002f010007cd006682b41520a00470223fc1c20df05d02781380920457e83c41c20d806a82800c1c00d404001d00c205c02c01540a00440100052000fd07a03b01780ab04f027012408a03e7e83e41e20ec0680324160070cd06482c015a0a004702230010c08402056021810802ce806c03401920b805802a411008702400a3fc1820bc05c02c0140040bf83c010007103701a00a0030bc838010006102e01600a0020980499e506482b41520a604400a3f41c20d806a83401820a003070832413209604a02200316106701b80bc050027811801d7107f02000fe076037017807dfc0ce04001fc0ec06e02f014009e04601f003ba01b00d50668324110048b805a82b41520a604400a26412e08401b805fe41c20b804c8258110018ff07e83ec1cc0e4043ff83f41f60e60720308145f20e105b82a413209600c7f82e016e0b2053025806de00e004081e40835008604200a26010c08400c5b0218108036,0x151814dc14ad1471143513f913b01367132b12d5128c11f511841155112610f710c8109910430fe00f490ed80e670df60da00d3d0ce70cb80c890bf20bc30b520ac80a720a0f09b909220897083407de07af078006f606a0063c05d805c0056a050704b1044d03e9035202fc02a6026a021401cb0175011f00c9008d005e002f0000) else (0x3fc1700a302053819c06e02f015c0a004f024803a000ee07403401600a303874828c0d2029b8058028c0d2028b803c01820a303e81a00c2030f906482e01460a004b0062c00ff06f833c10006102c01400418e0a3024811e000ff07c83d01b00d705c01e30414607d03881b6f20fc04001f40e806c02e00f2f00ff07b835c1000790340160071fa0ec06d834019e0cd0460132f209802c00e004001900b0023e41ea0a303e81d70417a0a303e80f6920f804001e40e806802c00e25c0ff07883bc15c0a301f00c004d4806401a00c20550280134092008f0066030417a0b005182300d802ce004c02000c205802b813c0700370100064011f20e806a83341920880244001fe0f105c028c0c205900cc001fa0f907b03601aa0b803c7e83681820bd04f02481151803081600ae03701480640292805401a006e03501800b4052026bc03e010007903b01a00c204901c7e03e01e40e405e02e014608604200d2f00f804001e40d006102b80e006f600a303e81c40dbe20a302080fc06ffa0b805182500691806b82dc14609702c00e0040008fd06e81840bbe80bc05c028c06970078028c10006e03401400834003c818408203e01e00a6e01460790348126c00e004001f40c20580268082dc14807603701aa0b005181f80e206f03681a00cc05f02c014005d700a303c81c40d3c20df05181fc0bff00d605c028c12c07901b5001800a30400184078038014d801c008003081780b8058e8068028c13207f030817c0917c07883b417a0a304001f40e805c01e7f835c1820b805180dbd01aa0c10518264069e20cf058028c05dfa0f9060828c069fa0f106082e014604001a7c83c41820a30144001f20c105f02c0132040aa035010807402c015808802400a0030012000c105d82e01600a00207f83c41b00d70680304146060f106883041460818003fc1ae0b805182640d2049014eb02d814609e04c825c06f28054028c0f204901c00dc06002f0047002600c205e02c01540a004d01c00d4032008,0x16e216b3164215eb15bc1580151c14c61455142613c21386132212b1124e11ea11ae1172110e109d102c0fbc0f250ecf0e6b0e070db10d4d0cdc0c6b0bee0b7d0b410b050ac90a580a2909ed0989093208f6089207b9077d074106eb0687063005cd054f050604bd0481044503ef03b3035c02d2027b021801dc016b011500970000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x1c00d604001d80c205e02c015c0a0046010005a300e1050816007001900b0022f00f803e81e40ec06802c00e3b817c0bc05802bc15a0aa05200b8059dc0de067832818c04eda06b82e813809904b8248115d00d806483181880489402a00d003801b80bc052008da06082fc15e09c049022a3009804a80e006a02000c80580114107f02000fe076037017807d0007083781b80d803050018008003f810407803801bc001c20de06c0324140060b604c01d80b003e01c00dc04c02000c8058011e20e106f0360182060b604f026012e09204300dc0337807c02000fe079034015c092038c0054020008203c01c00dc06002f0148090011a00b0057828013e08c0446a833416a0ad054822010b4806401a00b005502681240114806401a00b0050027812400ff009804001e40d005802b80e006e02000c80225c10e01900be4a31082e80756007001fc0e206102c015c0a0020e006a01f40f206102c01540a00440100053d41e60de06c035c18c056e807083541a00c90440214091d80bb05802b414808c0164001fe0e106e034013e0608c02600c205701c00dc032008ff07e83e41d00d706a81e3541920a404a0230110085cd0648290128088042dc01e008003881ac0d00500186102a41440920450226e00f003f81c40d806802800c3e41ae0b8050026411001800bfe83e41820b805802b4140040fc07803901980bc05802b414808c03600b3601aa0b8050026411008500c5a02100e804401e00e00480140060027203501980c805a02100e804401e00e0048015e20ee07403841820b00387b03b81d00e706b82a410e066c005f82e816c0ae04f00dc05ff80e004001f40e806c03081700b005002080d7b41d00be05802bc15a0a9053021c05c028ff07e83c41dc0d005802b40e140060020008203e01e00e3fc1c20be050027c13208700f4001c20d506803341400990306d030417a0b504f02481157e07f03c41de0af04001fc0ec05e01f7203841a20c50610210089fe0f107083601ae0a00307403601ae0cf06482200918c0af054825811a0870035041c00a304001e40b80500107f83f41f20f607403601aa0788c02600c205501c00d4032008c105f828c0fe03f,0x18fd18661802179e172116d81675162c15c815721501149d145313ef1398130112b8125511e4114d10f710a1103d0fd90f420f130ee10e700de60d900d2d0cd70c800c1c0bc60b700b270ac30a7a0a1609b3095008c6086307e7075106fb06980635059e051404b1045a03f70393033d02bf0269021301bd0167010300a0003c0000) else (0x2b4022810800a0025680450218014006e860f003874238b83a81cc06a03371637683900c9798b7a0a20115d02d38288045738b4a0a20115bc2d3827803d6f8b2a09c00e5a62be82700399d8c9a0c202167432583080859c8c920c202164c31182e8075920c3e0ba01d6ee36283680b5bb0d860da02d6ee363ec634fec434eec234de9e33be9c33ae9a339e222fde202fce1e2fbdf82e8df62e7da42becbe24bc9822ec9622dc061eff14363d886779d0c4e7584001016007001fc0f206102b8140041fe0fd070836c1a00a00307f83c41820bc05c02bc1411804c01840ae04101b80640114102800c004000e0060022980f107682b40d805c028013408800cbe03f010007d03a018409a03c016ca015007503400f407003501800a4011ae0be05c02dc1640a601b50018008003f810407002f01050018008002080e006a02d0105f82000fe07083701a00a004001fc0f2076037015c07d7807c02000fa079034016006a019a403200ee06802c015c0a004900b8023fc1dc0b705802bc15208e0176d02e814209c04c82481152805401a007003501680a4011f80ec06002d01600ad052027011803c01676037018604cec06e03341940c40264001820be05e02e015a0a0ff07e83ec1c20df04e0248115b00c304c81c40a3f00d806181c40d35606b01d80c205802b813c092016,0xf660f270ee80ec30e770e450e130de10daf0d7d0d4b0d190ce70cb50c830c510c1f0bed0bbb0ba30b8b0b730b5b0b430b2b0b130afb0ae30acb0ab30a9b0a830a6b0a530a3b0a230a0c09f509de09b9095508ff08a9084507ee077006ff0681062b05c7056304b1044003c2035f030902a5021b01ec01a3014c00e900ad00710000)) else (if page < 27 then (0x140060020008203c01b80c00411804c01600aa04101a8080032008fd07602d41600ad05482300597804001e40e807303401600ae038b002000c205c02c015c0a004f0107e83841ba0ba04f0248115c00d404001d00c205802a814009a04901000529006802c015c0a004f02481100111804c01600ae04101b80640112805401a008203701780a4011820a304c80a25c10801800bfe021810807cfe04302100fd32097042005fc41d2069990448123f41da06dbb81c80d406603201080456903901a80cc064021008a4e07203501980c80420114940e406a0330190084022a9816807401e00e00480151c04e02100b804401e009003c0140060025bc084022009002800c004b6810804401200500180091907501e80dc06c03581280557907201d00d806803281100497104f017807c02000f805801d6104f017807c02000f805801d7904f017807c02000f805801d7f04f017807c02000f805801d7904e017007802000e805001949043011804c016007002000f35043011804c016007002000f61043011804c016007002000f37043011804c016007002000f79043011804c016007002000f19043011804c016007002000f7d043011804c016007002000f41043011804c016007002000f570420110048014006002000b490420110048014006002000b350420110048014006002000b610420110048014006002000b4f0420110048014006002000b370420110048014006002000b790420110048014006002000b190420110048014006002000b7f0420110048014006002000b410420110048014006002000b0c880e0d206801480a10c080e0d00287bc3b505f00fbb41c582e00711708660d802c45a21883600b130092e0ee0374bf08003e81ec08003d01da7513041ec076c4811c08c0440038018008b28092045021810801200500180095f012408a009002ac915a4124012,0x157d151914a8144513d41363130d1276120511a1113d110e10df10b0108110521030100e0fec0f950f3e0ee70e900e390daf0d580d010c9d0c390bd50b710b0d0aa90a4509e1097d091908b5085107ed0789072506c1065d05f90595053104cd0469040503a1033d02f102bf028e025d022b01f901c7016e013c00e4007100320000) else (0xbc03e010007f03e81e40d003701af083601ae0d506802e814009e04e0248114060b805802b41520a604402140517007802000fa071034014005bfc0fa07b021008803c01c009002800c004bc03e017208003c81d80d005501aeb832414c08e04380d80317807c02e410007f03c81a00ae019bc03e00f2076034015406a019f807803a41c80c906302bc12c08703474839c17c0b0057829811c02eee070835c1a00cf063023809de80e106c03541880b504e8152640b203900fc068033011004be01e00e9073032018a068fe07c03981bc0d806b831816c09603b015af00f804001e40e806802b80e3e018408604201e3681840c1058027012408e045021810802ebc03e017207f03e81e40ec06801ade01f80f806a02000f206802c00d40337807c02e410007d03c81d80d0035cc043021005a00dbc03e010007f03c81d00d003701ade01f008003c81a00aa03500cde01f008003c81d80e806800ccb815c06e02780f806e03001780a6f00f804001f40f207603400d40537807c02000fa0790340154052019f405c02d414609401a7283601a00c9054822010a048e106d83601ae0d506802800c12e05701fc0e203701780a401dfa0e106082dc1600ad0205501a807d03a01600aa04d0220053601700b5050026411008500c4a015006801c00dc060029003f0835c1920b804c8220030017fa07203501980c805a02100f406a02200f00480157807c02000fa0790340154070019fe07803bc1d40e606701fc0e3ae0c905782a4132087eb068033c18c0b0057829811c04e0177703ac1960b0057829811c02eb803c010007f03881a00a002fd5064831413008401c009004001900b0050018008002cc0210088038012008003201600a0030010005bc03e010007f03c81a00ae03800cee03601ae0d5063831012e09402a6b832416e0af054821f5c18c0a604f822010e006fd07a036c1b00d706a83100a9fa0f406c035418809d0428153601ae0cf06483101100489a02d007e03c01c00dc06a02701200532616f415e0ad0558288074022d806b830416e09904400632418c0af054825810fb00d5066832418c0880246a832416a0a4046022010b7807c02000fe079034016006e019f804c02000f206802c015408203500c8022f00f804001e40d005802a810406b4806401600ae0500278124088008,0x1a881a171980191d18b9183017bf176916f81694161715b4155114ee148a143413aa1346130a1280120f1191112010e41073100f0fab0f3a0ec90e580e0f0dac0d490ce50c8f0c1e0bbb0b570af40a5109e0097d093408b7085407f0073f06a8063705c7057e052804c50462040c038e032802d20289023301dd016c00e200710000))) else (if page < 30 then (if page < 29 then (0x377164c1840a2021008a3009802c815c07002000c80500119e0c905802bc14008c0447c835419a0c90630220091aa0c905a82b4148088042f083601a00c104302100e206d03000b7f41f20c105c02b414004080030416e0b505682800815406a01f40b805802a811006a019a603841ba0cc064831410c084038814005b0006f83681820be05c02dc16a0b2053028012408a02000db77188c18405a02100ebf41f20f507503981c80c20514001fa0f907983a01b00d703c6b832416e0af044021f7716941840a204e816808403a011007ba81740ae055828811403b017d68045002800c0048003841b00d706802f41740a004902280c10006082e016e0af0500102000e106c035c19e0a00305e010007903b01a00b005501c00d7f41b80b5050027410b4e06701b80bc050027809c00f2805401a006a02d01480676016e0a9050026410e018e106802c015a09d0470223541920a404c8230110085f405e02dc16a0a404a00d3f81f00f007083781b00d00600280100060fe077030016c0b0057829813c08e03f80dc05dfa0f405d82e016e0b505200d3b01b80d0066832410a04cf407983701b00d706a83100a9ae0d506982e813c09c049022b541920ad0548250110085dc05e02d414009d042eb83241840b805b82c015e0ad054828812408a01474034019e0c9062022010e048f007682b40e006d0266202b4152094046022010b1804c01600ae03800f8064011a00c905802b414008e042f803601a80d006603181840840380123c01a80b404e0254108070ab03c01920c704381fc0f207001b8067c01dc0be058029811c0700175e02c015a0a404601f40da04de106c03401820bd05c82b412408f0450183280e406a03301900b404e025810804400aa703380fe05e028013c08c02f8003f41c20db06c035c0c1c20df06782e81380920457e83841b00d006683040c1c20df03f817c0adfc0f0074833817c0b0057829811c07f02780bbc01b00b8050025811007000c7803901a80cc0628308108070b803c00fe07903881a009e030fc07803b41c80cc06581b3b81600af056829814a08e04680bbc01920c7038013c08f4e06701fc0a004f025011801df009804001e40d005701b8080032008,0x194618fa1889183317dd1787170a16b4165d15ec156114a2145613f3138f134612c6126312241199114210eb107a10310fcd0f760f200eca0e740e1e0d940cfd0c9a0c440be10b7e0b280adf0a3b09d8098f093908d5087f080207ac072e06cb066805de055404f00499044303ed03b1031a02b7025401f0019a012a00e1007d0000) else (0x5e41900b403a01a00b004901e00e006a03100a0017541880b505682a4118088042de01f007d03c81a00c205801a80663009803c81840aa03500c8022c00e003e81e40c2055018f402c015a0a90530220050025bc03e010007d03c81600ae05501c00deb405e419009804501a00b004901c00dc0620190055b82d415e0ad0548220051ae0b70578298110087023d680a4046019009804501a00b004901c00dc0620190054001fe0ee07503981c80de06102f814407ece03701840b005702781240700370188064029aa0c905682a4132088042da02100e804401e00e006a02400a00300100059b02d80fe07902080e006e02600b6402180d0050024811808802600b0038010007ad011804c02280b003801b80d406201900552413005801c008003201600446013005801c00dc040019004001ec00e004001fc0c2058028013c04161027812406e02900c801e000ff07c83b81ae0c105f02f415a09204501fb8019008003401840b0057028013c0920200044001fe0f9077035c17c0ba04e024811407e8003fc1f40f907703a81c80c205f02880fd0007f83e41dc0e106b82f80fd5a01cc0d806b03541a00ce064830811408802b813c09000a0024001c20d806803041700b005002481140600207f83841b00cf06082800c19008403401600a0049022009002800c0040017e81ec0f4079835c1aa0b20396f036817c0ba050027012c092047022803df20e106f03401820a004c8182000da06082e01600a004f025412408a0205c01e007f03c81c409e030014de01f008003c81cc0b005701c00d78419e0b004c8238118088fd07a03a01ca0c405682900c9f20f106c03241880880246a02d00fa07903ad2019006802c0140092015002d2019006802c015c0a0049003ff03f01f60df05d02ac0fe07dee06d834019e0c6047013bb01b60d0066831011804c9402a00d003701a80bc052008ff07b83a81c80c205b828bfc1fa0e106f83741740920457503681980cb06102280b604dfd07083341880ad0264601c20a104c015c07001900a0022000f907083701a00990305c01e008003f81c40d804f0187c03c01d60e906401a2000e106c035419a0a00307f83e41ee0ea07203081450007883b81d80e80387f83b81a20b7057821c05dc20cf058027c118088b0038010007d03c81840aa0500105801c008003e81840b00550280083a01a00c906202200c205900cd802a414c0a40440104072019,0x1ba71b021a9f1a2e19ca19731910189217eb1795173f168b160015691513147c140b137412e71283121211a1114a10b2101b0f900f050ea10dd30d3b0ce50c4e0beb0b610afe0a730a0f099e094808e5088f085307ef078b072806d2067c061805c2055f04fc04b3044203eb0387033e02e70291024701f101a8013700c600630000)) else (if page < 31 then (0x7c03a01800b605802a414c09804400e0051f00c005c82d81520a504c00e3f41e20ee06802c00f2069014f7034019e0c604701fc0c205fd706a832418e0c5061028812408ad7064831c1840a20490228109648afa0d805c028012c08800c46013007902b810406e01900456808c03c013007903801540820359a02d00f205501e00e006a024002f803a01b00d006301c0091c0c1e0070a003f01e00ec06203001680a4044021410007002080e006a0209b03e41ee0f006b82d80e004101c00dc04c016a403a4190079028012408c0190046b02d812e092047805bc015a0a905281c00094807c83a4152058028012408c008f9078036018c0a9038015409a045de06d833c19a0c6047013bf41f20c105c02d41600a00205581ac07602c015c09e04601b807f5819007603401840b0057027812402c008e005102100c00420110048009a80b405700b8032015f907b83bc1d40e406102dc1456007002000c205802b813c041ba0d405a025412408400a50018007f038810407003701800823005702a80e006e02000c8050011fe0fd070835c1aa0a00307e03b01800b405802b415209c04280f00597807c01fc0f20760388160070029ff077837c1700b7053025806d700b0054829011007903481268204f02480c005e0200060022800c003c818408203e01c00c2000ff07083601a00ba04f024811a08a0304001c20de06c03541a00ba04f0248114060ff07e83ec13c09c049022b300980318003c41d00d006782c015e070d706a8280132094044021c0311803c815c06e03100c8053a41b20c905c82bc14c099043d68070033813008a04001b80c205e02c013c07003501880640150007f83e81dc0e106d82f80fd5a02320c7045021809e037018809803200af607983781b60d806b82580ad0007e830417c0b805802b4081c009804001840b805802800e004001900b00238419e0b00578264118088b003801ba0d504001840b00500105e00fe07d03c81d80d005801c00d7e019008003f81e40d005802b8140092038003c001fe0fd07a03b01cc0e406102f014407ca0030010007702080f007003700bd241ae09904b821808c026007002000f3405a01d007e03c01c00dc06a01700a5680bc82bc1520a7045015c08c037018802be019008003c81a00b00570280124082037003f983701b00d506202500a9aa0ad0548264110085022e402180d005802b81400920370130038010007,0x1b8f1b051aa21a3f19dc196c190918a3183f17cc175b170516e01614157c150b14c2147914081398134212df126e11e41181113810d51071101b0faa0f390ee30e590de80d850d220cbe0c5a0bcf0b440aee0acc0a680a0509ae094b087d0819078c072906c5062e05d8056704f6045f03d4036302e5026701da014300ed00970000) else (0x3fc1e00ee068032011c070023801ffc1e00ee06802380e0049023801ec00ff07e83c01dc0ea07403981c00d8068030017408e04302000f205a02080dc062026b003f41e00e807303801b00d006383001740a104302000b405802080dc062026f004c02180e005802300e006e0260100038011e00e806c0340110085038012008be00a4046022010a07903801840b3fa0f0073034018e0c005d02e414208604001840be05d02d016009204402080dc0620268083f41e00e807003401800a602d010406319042011006a02400c8030010005ff05802bc1540a604700bac00ff07803bc1c00af04001c00c205802b8083c01d00d806802200e004d0228016c210107e83c01d00e006803000b4041018d8413c05e02b80f806e02000f803bc018e087038011ec20f007403401300860380184070037013008001c008003c041fa0b005682a814808c01650018008002080ec07003701ac602020f007003681800b905802b41520a104001c00b403a01c00d405c02000f002000d1808083c01c00da06002e41600ad054828413808003800e006a02e010002000d0107803801b40c005c82c015e0ad054829814209c04c824811c08a04000ba3009802c00e006a02000c802000bfa0f1074034019a0b004081c325169414409d01d008803d600a7038019c06102d816009e0460188083a01b00d706a83241840a205082481140488003fc1ec0ee05f02ac13c09c04902280fdc20c904c825011005701b805f841ae09904a022010e018e806c03401920c60440117a016e0b00548290110028bc03e01ea08003c81a00b004101ae6832418a08602a5c01e00c204301fc0f204f01800a4024006bc03e010007f03c819c0b0038014fe83d41d40e606102d4145d80bc05a82c015a0850167702c015e0a604701fc08203ff8074035c1920c005802bc152098044021c070028,0x153e14ce145e1344124411ad113d10cd0fb40f290eb80e620dca0d5a0ccf0c5e0c220b630aff0a9b09810881078e071d06ba066105d6054c04c1045e040803b2035c02eb02af022401b3015d010700a40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2024 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11374 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x8001400000010100000000000000400000010000000000800000000000000080
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11375 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11375 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11375 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11375 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11375 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11375 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11375 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11375 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11375 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11375 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11375 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11375 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11375 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11375 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11375 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11375 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11375 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11375 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11375 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11375 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11375 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11375 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11375 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11375 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11375 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11375 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11375 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11375 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11375 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11375 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11375 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 40, refAt (1984+i.val)<11375 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2024) : refAt i<11375 ∧ rawSeed i=rootMask (refAt i) := by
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
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11375, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2024) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11375, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2024
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa57052c8388c1f0605fd0258814da095f028b04a7821ec042a094904508252c112a0925048d81b1c14a60a5106bd822d41b0a0d9904694100611aa087b04648222c10ea06bd05278162c086605d9030181814080203fc8068c21ec10ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d061a8232c1b8606bb03558293c12d207570068810cc008a032b06c380c7c063a0da1045f80c0c0df608d502ec81bc4095e06008219c0094004e0029045f823540e3e0f1e8068c082403fa08d3046a8153c0df20d98801dc253c10ea087304648231c1112088b07b4823941cfe0d0104348252c112a0c3504a482284128a08ab043382494123a091b006881e9c0f3208d9046e800ec11d2042b07ea83974088e044b07c8827e40d2a00e9021e822fc10f60025008380c04016e00c107b88011411aa0209010a83f4a0077003b04a7803440f3208dd03d3823640f620661043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce0925048e8246c122e0993067f8269c087204490225803a40866042f045a81a5c10f600050412814ac0b820d1f07db823341d36014b02a68232a0b83087b046c8232410ea0869044582254186a0e99002182354042a0f810465414ae10ce0869043a821cc119208c704448222c1ed208e5073f8340419fe08950492830d411560993021c8112408960433045a821ec000a0f7d02178269c12420911048d8245c138a0b3f059681a8c08ba09a3079783ec40922048d07db8148c0a5605c106928275c11a2066904bbc0adc03590825843d8219c10d20875043982324118e0889044583da411ca0e7f0680833fc186a091d048d8245c0d2a021b059f8010c1e5e0d1f00a08053c1196069983128234a0d2f094f04a582254124a08c9043a821a411160c3504a2822ac1326043902248112c086608b504a482284085e08d900748269c10ce08730463822241ed208e5073f8340419fe08dd0490824441236091704fc8135c138a0b3f045f811741e5e01070180812340d2e025303148234c029e068d800a80b9407030d2101914094e129e094504558222c10d2087504648264c134e092504a582254087209490450830d4089609f904e281174091a0491046e8112409ae08bf008382cfc1e5e0433045a810bc11d6086704398231c11120f690472839fc1a020cff04908244412360917035183edc13da053704ea8103407760b1301f38235404a6068d037280dec07060381005e83472081b040d046e41a5e13f208dd031f81a8c07d2040d87d88170411a202b7012b82c6207d308eb07b580eec03ee021d81f3823520077094f006881e6411ba07a7046c81ec40cc20875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12420925048d8245c0d32069707ea8264c19fe09a7021c82714167e044902258119c08d2045d04d183cbc0866042f0248812341f6e08b507ee813cc09ae040d001d81d04041a0f6a801dc253c11ba08d9045f80c041fba01130433821a410ea087304648231c1112088b07b4823941cfe0d01067f8264c12960895061a8340c12420911048e800ec0022001706758107c1f2a0b1301ef823540a6e023b04968286c055e0267010e8089c1cd20771066680ba411c60323067a8350c19dd02af8139809c4017b0c190033c022c0175003b84a78237411b208bf018083f740226094b044a825141156088b0434821d411920993021c823ac10ce08730463822241ed208e5073f8340419fe091b048b834841a360d1d069180c8c063e0c19016f80b5c05c6008d0174802f40176077104bb80fa414360063029b8019c1aae092b001d80abc14fd040d826b822fc11160869043a82324132608eb0433821cc118e088907b4823941cfe0d01067f81034042200050604834ac1a5a0825071283f7e030e08ca87eec253c10ce0869043a821cc119208c704448222c1ed208e5073f8340419fe091d048d8245c10f60211007283f6e000a0fd9868f8010a1fab042b04d08112c1f5a047904e242cb611d609a7021c827140892044b07bf80eec08ba04b1024840346129e09490450825141156094b044a823241116087504348249411ae03b90068824bc165a087b07ea8083c04260fd783a083daa1fab094f043d8235c10ea087304648231c1112088b07b4823941cfe0d0104348252c112a0c3504a2822ac10ce0925048e8246c1f7e026907d7823ac08720e5d02248112c01ce0433002183f46000a08b487d7c253c10f60875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12220925048e8246c13260cfd02158111c08960f910073810f41f5e08be87dfc2484123a0fb5812f8257612ba02608596c30d4165a099302158268408960fad0229811e41eef09c50649c27cc19250b2d84d3810e40892044b027881eec1f76045d04e2827cc1f4907418464821d410d2088b044a830d40e82020d01078236410f604f10741811240872099283a0c232410ea0869044582254186a08cb03a0821ec0c8a0e8304c9815c4165a08d50278807cc11b10e838464821d410d2088b044a830d4085609a1022383f0c09e208d883a0c2324111608750434807d404060e83046a83ddc11a500d184a78235c077208c9043a821a41116094b044a830d4129208a104a2822ac12420925048e83ed41f7e043d021b810e4087608bf04c9810ac1342044707d6811ec08a6047904e28034409e2074103cb821ec11ba0fd107e4807d4041e0203046a83f4e11960f9b046943f4611ae0f6b01078098404820f79046840346129e08c9043a821a41116094b044a830d4124a094904508251411560fbf021c8264c1342042b07d6811e4138a04550229811ec086e08bf02238034410ce08730463822241ed208e5073f8340419fa043b021e83ed411ae03b9049082444123a091b03dd823641f86025f07e58105409f60fc7028582d441e5e021f0469836241f9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x437045f80094020e0301062f802dc01820d37063e83dc4042a08d506f0815cc119504b184a7821ec01ca08dd0433821a410ea087304648231c1112088b07b4823941cfe0d01047483974129208a104d08263412960895048e8246c01a202150145812c4004e0be306d0412c60516094b04a782254088608dd04a2822ac124a08d502578100414aa) (ReplayFast.packedGroup 1 0x4b182298219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba098d061a82444123609b304fc827c413ea0693043d8275c01ca04b10227810f414b6))))
def a0 : List (Nat × Nat) := [(29,0x8083f41e00e80680300082031), (51,0x26c0b603b00f807a03801b80d402c015), (94,0x14009b030016c08003b010407c03801b80d402c015), (104,0xfd07c03c01d40e906f036c1b00d005c82a413008504001fc0f207002400e0040008), (270,0x1e009904b821c0e0056), (297,0x7f03c01d00e106e03601a00c004c82101000760300104070031), (343,0xb0830016c08003b010407c03801b80d402c015), (448,0x1f008404001e40ec07402c011007002400a0030010005), (500,0xf007403601a00c6053026411c08804381e40e0059), (512,0xf807803a81d20e607203781b60d804f026010c0700340158092007), (518,0x7f03c01de0df063821c100076038014007c00e), (537,0xf307803781b60d8038006402e007), (599,0x3f41f00f007483941b60d806b826011808003c8124082031), (600,0x2020fe07e83e01e00ea07483841b00d006002c015e0ad05582a41480a104282000fe0790380104062028), (736,0x11807c03c01d00e106002c015e0a104c021c0e00380140080028008), (838,0x1f008404001e40ec05802a81100700350120030010005), (844,0x1e00e106c83240e0054), (928,0x3c01d00d006382c015e0ad03801840b2028), (1198,0x16007002000c205d02d81600a0020), (1211,0x14e07783380fe05e028013c08c00e), (1609,0x1b40ba050826412408a), (1857,0x1e00e805802b413208503801840b2028), (1979,0x1b40d005d02c01320920470230114088), (2007,0x16107803a01a00980430184082031), (2010,0xb0038010006102d81600a0020), (2015,0x5801c0080030816c0b0031), (2024,0x1e00b4038006402a005), (2027,0x7803a01b00d005802bc15a0700308164090028), (2028,0x4c02100b004401c009004001900a0030010005), (2029,0x4c02100b004401c00d404802000c8030010005), (2030,0x1e009804201e40c204402080d4062024), (2031,0x14807803200e00580280118088008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87a83bfc235c13420333019e8097c1772021f046681b241c7e05b704658132e0ab60180825ac03a4129e08c9043a821a41116094b044a830d4129208a104d0810ac11ae0fc30433821cc118e088907b4823941cfe0d0104748397412420925048e8246c10f60669045a8142c09960b51045f83cbc004a021f078d40b5e129e08c9043a821a41116094b044a830d4129208a104d0810ac01a208d707e1800ec0e7e03b303dd81004128a08ab049283eb408aa08730463822241ed208e5073f8340410ce0921048e8246c0f1202d703c181dfc0db606e3036f811ec09020c0904688113c138a087b007481ca4099608b5058c83c940d620c3b011c8293c13b208d502ea8109c06ef09e3030040b5e0076073f01d9803440f76076104a78232410ea086904458252c112a0c3504a4822841342042b046b83f0c0802092507d68219c10e608c7044483da411ca0e7f0680823a41cba0945045582484123a091b03c0826b408fa047904688113c01d203770692821ec0e5202d70012812d4008a078b013481e1a1a4b08d704d0810ac1192087504348222c186a0f0307248302411960a5700c081e2c04ea07878122809820f03078904a78232410ea086904458252c112a0c3504a4822841342042b00688235c1f86003b039f80ecc0f7604010433821cc118e088907b4823941cfe0d01047483974128a08ab049082444124a091d048d82714192a08bf00678296c089e0e23029881e1c0f020d250204827cc1c920fa5046583c1c1a5b0adf046a43496117e04010450826840856098d0464821d410d2088b061a821ec09f60c51062f835ec1b1208d5062e817f214b704010433821a410ea087304648231c1112088b07b4823941cfe0d01047483974131a0c35021e8296c1812087b062883f1c11aa0fcd0465829d60a9e0a748604c2684085603c507248378c1c5d078984a78232410ea086904458252c112a0c3504a4822841342042b00688235c1f86003b039f80ecc0f760401049283eb410ce08730463822241ed208e5073f8340411d20e5d04a2822ac12420911048e8246c0f12044f021e810dc08f60479045f8033c1812060f0317823541e0e08ca8604c219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba098d043d831441f8e08d5030583f3a0f13003b039f80ecc01a207bb03b08253c1192087504348222c12960895061a82524114209a102158235c1f860401049283eb410ce08730463822241ed208e5073f8340411d20e5d04a2822ac01d2044301bb81e24138a04150604823440dbe0e23064a81e1c09f605c906bd8362418bb06c705ae4302610f608d704d0810ac10ea087304648231c1112088b07b4823941cfe0d010434830d411560867049082494123a091b03948132c192a08b5036d81b8c163206df07928182c165b0239046a42c6610f608670434821d410e608c904638222411160f690472839fc1a0208e9072e82684186a08cb035e8314c14a6018b0717825e6001a00428394c21ec10ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d045f813ec004a0d890394801120f1308d7049082474123609ad023e8120411a207890307818bc11aa0ed1046541e2611a20921048e8246c10f602d706288009411aa0045030581ca603160c53046540b5e10f608d1046b821d410e608c904638222411160f690472839fc1a020869043382484123a08bf0265822d405ae033d07a58098411aa02450171c1c940f1502d7849082444123a091b018f80c740e5202d7017181e2c048a02610792809a404f2097900228009c11f20695818a806c40c57098306ad40dde11ae0875043982324118e0889044583da411ca0e7f0680822ac10d20867049082494123a078903c28388c135a08d1012080984067a031f018080ddc117e04cb026b822d41e4a087a8068c253c12960895001d810040e7e03b30492825241142042b04d083eb410ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d061a825141156092103cc8237401a2069504e2811e4089e00e9058c8234c0c12062b0312823541e2608ca858cc03a41296094f044a82484123a091b010582c64117e04cb026b822d41b0a087a858cc0c04063e032b0199812c40f630ed9043d412c60c2a0637046a812be1d5608ca8068c253c0f3208dd03308252c112a003b020081cfc07660945045582524114209250215826841f5a045502298219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba0cdb066c8334c19d20c35068182484123604b104e2826b41352047904688113c01d200d102708135c116a08bf008380c04095e0df5019883eac18320ce30287803cc199a08e3067a81ec419de0ceb0412c0ef4084507b1848882474005e0693812a8350a095f04010433821a410ea087304648231c1112088b07b4823941cfe0d010474839741342042b061a8234c0d260f03034b8232c13ae015d00c280ccc063e0c5d07e18370411a900d180748253c128a08ab0464821d410d2088b04a582254186a092504a482284134209c504d4823740802086704398231c11120f690472839fc1a0208e9072e824841236087b0257822d40cd208d303498232c0d2e021504eb83c4c01a1069784d0824a40a1a03cf021141a4e1192088b035881aac0bae0a4e8334c08241b0905d7843a821a411a6054f037c8365c0bda05d704eb412be129e087b04a2822ac1192087504348222c12960895061a82494129208a104d08271413520401048e8246c09960e53045f8275c1c0200d08200c0a2c0d7608ca8068c253c11aa087b007482514115608c9043a821a41116094b044a830d4124a0949045082684138a09ad0468826a411ba086704398231c11120f690472839fc1a0208e9072e826341242091d048d8198c01a20e45010680a2c095e0401052b829640d5605fd0295c314c00520eda8258c253c0f3208dd001d81cfc076609450455825241142092504a582254085609a107d6811540961) (ReplayFast.packedGroup 2 0x19100c041e0e1242091d048d8087c05af0bd900e1c09d404bd00d184a782524114209a104a5822540856003b0464821d410d2088b061a82514115609210492824741236091701d981cfc080200d1046b83f0c05ae08d303bf8360c116a050b06bd83bbc16a206cb045f83cbc019e021f018e8097c04d2027700cf8054403860e2f01e181e060086))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8690445830d4124a09490450810ac0076073d0227810dc117e0107035a8232c0f5606b904d082484123608cd036482d441af6076d0287822d40b6e00c302ad830640f13) (ReplayFast.packedGroup 0 0x3b6c232410ea))))
def a1 : List (Nat × Nat) := [(104,0x10107e83c01a00c004281e4082031), (225,0xa4838010006102e01600a0020), (363,0xe006402000d006102e01600aa0500268124040008), (369,0x7f83e81dc0de06b82f816e07e), (443,0x7b03781b00d7069028413e056), (512,0x1e00e905481e40e0069), (599,0x14807803200e006802c015c0a0007), (600,0x2900f0070836413207003401600a0007), (602,0xfd07c03c01c00b904c02141000790340154082031), (613,0x2900cd064031410a06802c0140092008), (661,0xc804c025c0d0058028013c0920380100064010007), (747,0x3f41e60f006e03601920ba04f02140e0054), (789,0xbb81c80de066032012c084022), (820,0x1f009804001e40d005502080d4032008), (841,0x17904f01fc09e03e010007c02c00e), (842,0x29c0f606701f80ee07203781980c805e02b014009e04602100d804400e), (843,0x3f41b80d5056828013a085), (916,0x3e01e00d506002e416c0a404c023011008503801a00b005002780e0040008), (950,0x8083f41f20f0068030015e0a904281fc0e00580260104062028), (959,0x5e41fa0f0070034015a08504001c00d005802a8140040008), (960,0x11807802600e005801c0080028008), (961,0x1c00c804001a00c205802a8134092031), (963,0x160070037c10006102c014009e020), (964,0xa083200d00580280124088008), (984,0x2300f004c01c00b003801b8080010007), (1042,0x6e02f014009d04c823010a01c), (1212,0x11804c02540b003801a8080032008), (1325,0x3fc1f00f007703a41b00d506802bc15a0a9053823810a08003c81c00b003801b808001c008), (1338,0xd806b83541a00c90440214090047), (1420,0x1f00f007483981900ad054826010a07003401600a004f01c00d4040008), (1430,0x1e00d603801840be04f), (1540,0x3e01e00e9073035415a0a904c822010a068), (1582,0xfd07c03c01da0e9064031c15a068), (1686,0xff07b03c01b60d806a82580e0056)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ab04d38367411aa02ff046e81e64192a0b1d87dc8235a158f094f046c80ecc1296089504a2822ac087209a704758232410ea08690445830d4129208a1049082444124a091d01dd82d341f62057104688235416aa08bf0777822d401ba031f017f823740f320c95046b81b8c14870239058e83d2a0edb021d03b5c21ec094f0c4f0022408761b5a076c8056c36b409ae073c8049c00b41296094f044a825141156088b0434821d4119200d104c9810e410ce08730463822241ed208e5073f8340419fe003b04a4822841242091b04658087411b2040100568126c0302037f02178024a0937014503b58234a0127094f04a5822541192087504348222c186a092504a2822ac01a20993021c8113c10ce08730463822241ed208e5073f8340419fe002d04a4822840076021d046c80ecc080200ad00748126c116a04a7026b822fc119609a7047582484123a091b00c88062c0666027507d580c7c063a0d8307c782d540602030d016f8234c11aa08dd03b580f9c0c1e079903b083eec06fe03bb056f8235c1f7e009305ae8097c183206c705dc804140ee20fa904b7c1184138904a784a78236411960949045082484123a091b043d8010c0cd2018b046981dac0301049b84658228412420925048e8246c0a1604e105a8821ec00860f2f00c580f5e028201808056c253c12960895046c81004076608cb04a2822ac087209a70464821d410d2088b061a8252411420921049283ab40666096f0227803a4063a00ad046980b94000e08b50270821ea015b094f046c80ecc1296089502008232c12420ead01998232410ea08690445830d4124a09450455810e4129208a104d3825bc089e00e9018e80c7c03160191047582474123607090563822d40a160eef027080f5c117e087b062880114094e0301046a80fd4015a08dd01dd83eec16ba045305218126a158f094f046c80ecc01d2031d018f823ac1192087504348222c12960895061a825241142094504928247412360005000b8025410f60c19026b822fc020e0b5501868237411aa079901f383cac0c1e0adf04f983e9a12df08d90200823ac1192087504348222c186a04290216822d416ba00dd000280eec063e087b01f381db607ca073d846a81cee061208be810ec232c10ce0869043a821cc119208c704448222c1ed208e5073f8340419fe0993044a830d412420925048e8246c0d72079703d581cf40f4e073b046e8113c162a08d70217822d405ee08d303b58060406fe027500028005c04c2087b020d808ec0439076b80a08052c119a070784d281db206ff0921048d8245c1d8502f784908246c122e0145000a83b0a005b094f0445821a410ea08c900688264c0076094504558252c112a002d002a8232c03fe0205046b81e9c11b10055835a82364041201eb043d836b411a9002d84a58253c112a094504558222c10d208750464803441326043904d3823ac10ce08730463822241ed208e5073f8340419fe003b061a82524124a091d048d8245c11a60ac7035881aec0d6a06ab03188236407660ae906e8821ec01ca021100fe8235c11aa066103cc8398c0ae20d9b046e822fc1bda059d07218041c0602002d02a880dfc137200550002801241a460133019580bc61832009301924015610f608d904698219c10d20875043982324118e0889044583da411ca0e7f0680833fc11420895045a810a41af6070703b582984149e096902ea817a40012004901958347c064a096f002a80bdc05e1037f846e8235411ae087b0445821a410ea08c904c98269c10ce08730463822241ed208e5073f8340419fe0c350450827141b8206a304d18275c1c26066b02298141411a202b701bd81ba406fe0a610024811c4000a0de38214822d21ba3094f04a2822ac0076088b0434821d4119200d104c982b1c12960895035881aec0d6a0ae9046c80ecc0c62043904d3830d4129208a1049082444124a0dad046a807cc03c201fd046b819840f3209f9035182374167e0acb072683cbc116a08bf00838054c0ad6040d04688384413da0e4280a9c253c117e010704a5822540d6a08d9006e8222c10d2087504648264c128a08ab06d6823540d7606b10433821cc118e088907b4823941cfe0d01067f830d41bda059d06b18054c1bea0d2306e883064012a008b06f14374602760331005d802441ba10df58083803741bea0c19009d80cc40176008f8047837421beb009300448378e1bbe0dc38197802ea1a470107006e8246c122e0d1b06908348c1b430c1906e883496011a00ba8574c23640b16021500fb837b4043a087a8563c252c129e089504a2822ac11160869043a8232401a20993021c8269c11d6003b061a825241142092104888249411960ac7046c80ecc041a021500fb8085c11ae087b046a819840f3209f901f381a8c11ba0e4d01dd819bc117e0e43008380c0408190ac784658222c10d2087504648264c11d6086704398231c11120f690472839fc1a020cff044a830d4124a06b9039e81e9c0e76044f046b810bc041e01f1043d8235407ce03bb07078106c1f6209b901e681cd40282014b046681db60d920ac6839ac24841236091706958061201a3003b04a78232410ea086904458252c112a0c3504a482284128a08ab0492810ac13420fad02298115401a208d9039e81ad40f4e0735035481abc0e76044f04658235c149e047904e281db4041e01ff00f8821ec11a608d501e2827cc13de05d505748275a0edb094f0464821d410d2088b04a582254186a092504a4822841342042b07d6825141156003b0068823640e7a044f023c8271408f60455035781aa4149e07a7046b81ad411960797046e81cec0e6a07ab035c8114c1242091d048d81db40f0608d30692809d404be026105dc808ec11aa0d9782ea8356e0bd20d5784ca817b21a4b08d3035a8232c0d7208670434821d410e608c904638222411160f690472839fc1a0208e9072e83d7403020c5300b38050c11a20ea706cb8172413ce09d683b6c253c01a208d903cb823741296089504a281db41155) (ReplayFast.packedGroup 3 0x54e167e010707978306401760153024d837d40117008b069043b7611ae07bb07a58098411a2023f076dc1b7c0b910ed9848e8246c1d870005002543a6610ea087304648231c1112088b07b4823941cfe0d0104348219c1dba087a81f9c0f9407e60e538022821ea01d3094f0464821d410d2088b04a582254186a09490450803a401ba0d23858a822d206ab0999046c822541156043904d38232410ea08690445830d41142031f018e81db4043a0269043d8348c117e0c51018080c3411aa08dd03cc83eec11ae0a77022a8097c0d160a4f05dc8384c06aa06fb05a38234c089e021f027d823341c4b050b05a84384e0c160dd182ea818121a47))
def a2 : List (Nat × Nat) := [(22,0x8083f41e00d00600164082031), (42,0xf0074832415e0a904381c00b2055), (69,0x2f208402200f406a0330120030010005), (71,0x2f00f804001fc0f206801b80d4066025), (73,0x8083f41e00d00640300082031), (86,0x1e00c905c82bc15209904381e40ee070), (104,0x8083f41e00d00600214082031), (116,0x1e00a603c8104072031), (169,0xbc850026c0fd07c03c01d20d8068032418c0c005b02b41520a004c823811008404001fc0f207603801a00ae04101c00dc06a03100b0030010005), (270,0x1e00c905782a413209704381e40ee070), (376,0x1780a003e018008003c81d80d004101f00e006a025), (379,0x19008403401600aa04901a80c4048005), (426,0x5e02020fd07c03c01cc0e4064830016009704382000e006802c014007002e01600a0040008), (447,0x19008403401600920440188090028005), (491,0x14806401a00b00500268124010005), (505,0x2300f005b825c10e07002c00e0040008), (589,0x7e83c01a00ad038012408a005), (595,0x11804c025c10e05801c0080032008), (899,0x3f41aa0d0066831015a04c), (922,0x190084034012408c0440188090028005), (925,0x1e00b603c81dc0e0057), (926,0x1e00d605b01e40ee070), (949,0x2300f004c025c10e07002c00e0040008), (950,0x2300f006482bc15209704381e40ee07002c00e0040008), (1207,0x6802f41600ad055828011c088), (1313,0x70033810006e03081600ae050027811804000e), (1379,0xbc04041fa0f8078032412c0870340160082031), (1396,0x3e01e00e9072032415e08703801a00b2049), (1422,0x5801fe0f0077838015e08003801600ae020), (1681,0xf005c02b41520a604401c0068028), (1682,0x26c0b603b01d407c03d01c00dc06a016), (1707,0x7a03701b00d5069025410a054), (1709,0x3d01b80d806a834810a054), (1739,0x7a03cc1b80d806b835410a054), (1744,0x1780a004d81f00c005b02000fe07903b01a008203e01c00dc06a016), (1761,0xbc82d80ec03e01c00dc064016), (1768,0x7b03cc1bc0d806b835418c056), (1777,0x1e00ad05482940e0034), (1786,0x1f00c005b02000fe07903b01a00ae04101b80d404a016), (1801,0x7b03cc1bc0d706a832418c056), (1810,0x3f419a0b505802b414802c), (1833,0x11807802600e005801c008002c008), (1868,0x11807802600e005801c00dc06a031), (1889,0x11802c00e006a02000c8058010005), (1900,0x8c0160070035018806402c005), (1901,0x7f83781a00cf06302bc11c04e), (1902,0xb004041f00f0070034018c0c0057823810007002c015c0a0020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b84d0821d410d20e49030d8234c06aa09f904e2826a41aea069b035280cec0bf3025b0133412c608a60505023940cee0cb6033a81aac235c04be0bb9019dc087c119a008d8364838fa007700cf019e80cac005a094f043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce092104928247400c2003b0468826b4011a0cff072e83d7c131a09a104e283ad413e609ef046b8034404c20cb100b7808fc11ba06df0798832540f2a08bf02fc8297c1e12057b02258113c0b0602ab8207838ba011b094f04a2822ac065600cf0030800ec11a209ad019e80ccc0712002d043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a1043382484124a091d048d8245c11ce08e9067e810e4011a08bf01848077c11960093024d8061c05160fb102248112c077600d1027081024085e03df00a6822d41a4208dd072180054020e06e504698194c193501df84a7822fc0612094b044a82514115608670434821d410e608c904638222411160f690472839fc1a020cfd021c82344135a032b006780184067a0389061a82484124a091d05a6815ac07be00d104fc818dc029a08dd07218041c0dca037b053f806f60cee069c80a6c26b40dbe0b4e8068c2344135a08d70130832c4047e0edb046e4023610ce0869043a821cc119208c704448222c1ed208e5073f8340411ce0cfd044a830d409ae03e5022482d34080200928030c253c10ea087304648231c1112088b07b4823941cfe0d0104348252c112a0c3504a482284128a08ab0433824741236087b0022835bc00860027045f80d541cb9003b84a78252c112a09450455803a4123a033d06288033c066608c9043a821a411160c3504a48228412420925048d827e4007608bf026b81124089e040107af810ac012608e704c9836b40d6a09a701f282714169a045d07dd8237405fe00d0801dc2474129e033d0628827e41296089504a2822ac01d200cf019980cac1192087504348222c186a0949045082484124a091b001d83bbc09ae08b502248113c08020f5f02158024c132606370726800ac1db1003b818482474129e033d0628827e41296089504a2822ac01d200cf019980e24005a0875043982324118e0889044583da411ca0e7f0680821a4186a094904508219c12420925048d8018411d609a7072e82714011a08dd01258041c06f602b702468388c1c86045d04f48112c089e040102788024c169a003a8046c232410ea0869044582254186a09f904558269c138a09a3059f8219c10e608c7044483da411ca0e7f0680823ac1cba098d018480cec06660fbb022a8117408ca046102258113c080204e100468024c0c6e0b23035582c3c149e014d00dd8389c1c520f9707d8836b403b101bb8329805ce0df2077a80a6c126c1ae1009384658126c0301008d84fc819ec04720173034e83c9c030608ca8030c0c24123a094f019e8314413f2094b044a82514115600e9019d80ccc005a0875043982324118e0889044583da411ca0e7f0680821a4186a094904508219c1242092504c9833f4085609a1022582714080209ad04d4812c400c2008d0049819ec01e70239034e402361242091d033681a940d3a085b06bb40186019e033104a78252c112a08c9043a821a411160c35049282514115600e904a4822841326042b022781384116a0fab0433821cc118e088907b4823941cfe0d01067e805ac12360911001a834d400c204f102258100413420309019d80cdc065e038904908247411ba024b00838380c1bea009300ef8350c1ca20c1901be802ec12c6098b00de80aac0a1e00f300468354c184e01bb05a8811ac12ca0f2f0365805341a9100e9843a821cc119208c704448222c1ed208e5073f8340410d20867021b810e4117e0cfd00b583c22019f094f04a2822ac129608950067803a406970437045f40346129e08dd0197821d410e608c904638222411160f690472839fc1a02094504558252c112a0869043380344087a0437021c822fc19fa010700a9c00d4016d00d184fc8253c11ba024b019d80e241192087504348222c12960895061a8252411420945045582494012609a704e2800ec0892044b026b81174117e048d008382d0a0077094f0464821d410d2088b04a582254186a0949045082c8c0c6e06ab001d4024e10ea087304648231c1112088b07b4823941cfe0d01043482254186a086704c9833f40856016b02278076409ae0035045f400ee13f2094f046e80cf40712033100168232410ea086904458252c112a0c3504a482284128a08ab049082494123a09c507088044c1832037d01bd8143c069602b702468115408ba046505278113c0eb204d703b9822fc1c86065b04f68099c1c89002d84a7821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867049082444124a091d048d800ec01a20993067f823ac134e043900168024c0d6206bb035a81aac11b203b300748054c07760b4d056383ec40ae208d1019880e2406560337019d80cf411aa076b0628819840f3209f9046e81eec138a02ff07088092c089e09a3008980df4035a01d9026b83064069602b7045f8143c091a0f97022a81194149e075902708389c0df207708628c3d2c11ad07bb8468822ac11ba07bb0125827e4035a09c5015b8381a0ed708d90464821d410d2088b044a830d410f60c510021822fc06ab00050777822d202a7094b04a782254128a08ab0445821a410ea08c900688264c0872003b004981ad411b200e901d981aac0d7606b10016830d4129208a1049082494123a091b01aa80cac02a608b5058a813840ed5015384a78246c123a088b0434821d4119200d104c9800b41296089504a2822ac0872003b004981ad411b200e9049282484129206b1035d81aac07660355019580fcc117e076d019e80cbc0662099904d38219c10e608c7044483da411ca0e7f0680833fc186a08a1048b83a641b5a0d63046a83b740f3209f9031b8054c11b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc35019d8232c0efe021f020083cec119a044b07c881b2416a2043d021d822fc08de05b902db8143408f2055b04eb827140d020a3f0204810541f8206028365c232410ea08690445830d4067a042b019d8232c1342033304fc81854138a09ad04d4823441aea015d034d81a94030e025b033183c0c04ce09d704698088c0cef03bd0330c14340845) (ReplayFast.packedGroup 1 0x156e119209930433821cc118e088907b4823941cfe0d01067e810ac134204b103658235c067a025f05dc809841f7e))))
def a3 : List (Nat × Nat) := [(22,0x4041fa0f00680300082031), (29,0x5e41fa0f0068030010007902c015c082031), (48,0x8c03c013005802b8104070031), (70,0x7e83701a00cd06482b410a04c), (73,0xa403f41e00d006402b40e006802c0140010005), (103,0xf003c8104072031), (104,0x2c00f0070034018c0af04001e40e005802b814009c020), (116,0x17907802bc1520a7038015c09e031), (121,0x10007083781b00d0050017c0ae04f), (166,0x3fc1c20d0067831815e04e), (169,0x13605b01d80ae03e01c00dc04c007), (185,0x8003f41f40f307603701aa0bc), (221,0x8003f41f40f307603841aa0bc), (222,0x8003841b00d006782800c005f), (239,0x5e42000f006803241800b604001e40b00570270104062006), (341,0xc405c82b41520a104c8230110085), (413,0xb004001fa0f006b83401920ba05802bc15a0a404c822010a08003801600a0020), (421,0x1e00af054829c0e0036), (426,0x2c00fd07803801a00c9056821410007002c01540a0020), (600,0x7e82ec1600af056829011802c), (685,0x2f210007e83c01ae0d006002c015e0ad054828813c099049022810c08003c81c00b005602a814008203101600a0040008), (764,0x160070837c10006102e01600a0020), (816,0x7e837015a0a004e825011801c), (827,0xfd06e02b414009d04c823010a01c), (869,0x17908003f41e00e106b83401740b005782b415209904282000e00580280080010007), (949,0x8c03e01e00af056826010007003401600ae0380140080010005), (1576,0x160078038010007002c015c09e020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e7067e8269c08720fbb022a8216c11960d2105918235400c200a3057881dec08960401035582c3c149e0e4b0232835d4188208b5028583e1c0ee9046584f8814c40cf209c503c88119408c20a6903bb4310611aa08670434821d410e608c904638222411160f690472839fc1a020cfd04d3821ec11ba0d7504eb8199c18d2062502c48234c07760def062780c2c07f60bfd829681e4215e308c9043a821a411160c350214810bc08ba045f022d822d4138a000504f8827d4013202e9059b4216e11d2094f0492821a410ea088b0464825141156094904508252c112a0c3503aa835dc10f6091d048d8245c0936085b0214810bc116a0a6f87de82d3210b7094b04a782254128a08ab0433821a410ea087304648231c1112088b07b4823941cfe0d010473833f4087209a704928252411420c3503aa835dc10f60921048e8246c0ef6044b02008216c138a09f104fa835d413ae06670634816540126018b00308010c11aa000703048234a10b709a704dc8268c195e09d70495831040a6206790329810940d3a03ef02ca819220eab0875043982324118e0889044583da411ca0e7f0680822841156086904338114c066e08e7067e814a6134e049f821c83eea066f0875043982324118e0889044583da411ca0e7f06808228410d20867067f83d7c037709a10258400ee005a094f0464821d410d2088b04a582254186a09490450825141156092104888249406560333019b800ec024e012300928216c11b20b0701d780e5c11ba01bb064d8232c1bea04d70270835dc117e08b50229814140eaa052905788021c093e0a6f03c881e4c0cda067b033981b8c11aa0bfd0468437d6129e0875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12420925048e8246c10f6006100218011411aa075904c9833f408560a5f0012810041b6b0f91045f435de13f20caf06a98268c134209d704c9824ac1ae30531060b4354e13f209c504d48269c1aea09d704c9819de12520676864dc253c129208a104a2822ac1296089504648222c10ea086904928326c1326042b04d0812c41a4208d50030827e40c6e0d49834e8350e1d3e069a8690c19b40c22069d0634827c41ae90c9b84a78232410ea086904458252c112a0c3504a482284128a08ab049082494123a091b04d3810e41f76045305a7821ec00c20043002281d6411a90b4f84fc818dc138a069d033c83cd2169b0fa3043d4170610ce0869043a821cc119208c704448222c1ed208e5073f8340411ce0cfd04d382254186a0429022281174116a09c504fc81704000a087a80ddc0ccc065a0875043982324118e0889044583da411ca0e7f0680821a4112a0c3504558219c12420925048d81b2c08020b4d04c9833fc134e043900498113c162a0fbb059181aac085e08b5022a8117c08b60b0f07b68293c037608d285a6c2254124a0869043a8222c119206cb020080ccc065e08730463822241ed208e5073f83404186a086704908246c11d2098d021583974089e043d021b822fc14be0ac7047c802dc0612030d046a819b40c220573034e817f413f209f101fe42b1e086e08bf021e821d410e608c904638222411160f690472839fc1a020869061a8219c1222091d048d83f1c1e120d3505638235216870437045f810f41192087504348222c186a0911048e8246c0b16098b00748057411aa0fc7069a82b1e004a0db4852fc232c03060c5300b38262e029a08d0842dc0ccc0656094f043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce092104928246c0f7606cb035c81ad40efe08cb00c1833fc1cba0f5f00c08314c1d56016704d081dcc11a208d50258822fc135a085b04e283c0c0c3e09f304f78234c13ae0f5b033e83d64119906cb861a81124088e043902158264a007703330195800b4129e0875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12420925048d800ec11b206cb0475810e41cba077f022481eee09b207bb045f41dfe0d7206b5004941b2e0666032b04a7821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867049082494123a091b04c9833f4085609a1025881dcc117e07bb022381ae40d6a08cb00c083aac11aa085b036583c0c0efe08d2842dc253c11960875043982324118e0889044583da411ca0e7f0680821a410ce087b01a583bc20f7704f10271813d41d3208b483bdc112c08a2044e83b9c10dc09b2044e81a5c253c1192087504348222c12960895061a8251411560925006680d2c1d0107718464821d410d2088b044a830d41eba044b022383e44087a04f5019dc3f1c117d003b819980cac129e0875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12420925048e8246c019e003b046a80cec10f60045002181d6413260cfd021582684004a08f9045f83bbc1f2208b507b78003411a60c3b07b18232a0eb30875043982324118e0889044583da411ca0e7f0680821a4186a086704758269c08720c4f072e80eec11e60fb102b883f7a0677094f001d8235406660875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c1242091b019d823ac134e043906d680f9c1cba08cb0372c0eec0936055b87d88061a0677094f0464821d410d2088b04a582254186a09490450825141156092504c982684067609ef062c40cee123a091b049282484129e094b044a82514115609490450800b4007608d50445821a410ea08c904c98219c10e608c7044483da411ca0e7f0680833f4085609a1025881b2c067a08d70130830d4067608cb01998156c11a60f03030780604030e0f3b00ae8059c11a209ad03438271413e6040904eb816e60ba6060282adc253c1236091d0492824841296089504a2822ac129208a10016800ec11aa088b0434821d40ab5) (ReplayFast.packedGroup 2 0x18b005b80c6c06120a5f06908235208c70c4107dd81dec089e044b022a829a40eea046303bc429a614a20f870527813ec14d20bfc8620c10ec0db6044b0578c295c0f29085b84a78249410d20875044582324128a08ab04a48228412960895061a82c1c075e0397046e81d541aee087b01d280494024e08730463822241ed208e5073f8340410ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e300ec81924061606ab058681e4a06370869043a8222c119208ab044a830d411ba0d77043d8392c138a09f106ba8275c1e6206670231810f4086e08bf0012831f40182) (ReplayFast.packedGroup 0 0x5ae08e608b50469823540d8e0479023e812041ede002700b581dec0896))))
def a4 : List (Nat × Nat) := [(29,0xbc83f41e00d00600160082031), (181,0x56808003fc1fa0f007683641ac0d406102f01680b005782b41520a4051026011e08c04401f80f207002f016009e04101600a0032007), (221,0x7e82ec1600af056829010a02c), (397,0x2000fd07803841a00c005d02c015a0a4047023010207e03e01e40e006002c014007c03801700a0010007), (411,0xfd07802ec1600af05481c0058004), (413,0x7802d8130086038016008c038013008001c008), (421,0x1e00a402080e4062019), (562,0x8003fc1fa0fa07983841a00b005782b415609f04702200fc07c), (591,0x7f82c015e0aa054823810e02e), (660,0x3fc1600af05502a410e02e), (685,0x5201e00c8063821c0e00580280124088008), (732,0x6f036c1b00d706a831812c056), (736,0x2300f807803841a00c005c82c015e0ad05582940e00380140080010005), (827,0x7e837015a0a004e8264118085), (869,0x3a01840b805802bc15a0a90510248114028), (882,0x2900fd07803401900ad053025811c08804381c00b0050024802000c005), (938,0xff07e83c01760b005481c005c02c), (940,0x148078035c15e0a904381c00b005000c805c02a008), (952,0x14807c83c01600af052026010c07002c0140092046014008001c008), (953,0x7c82dc1600af0548290110028), (957,0x3e41600a90530290110028), (959,0x14807e83e41e00e906802b415207002c0140010005), (989,0x8c03e41e00b905481c00b0031), (1069,0x5e02000fd078034010207902c0104062005), (1221,0x7f83c01c20d006302bc0e004e), (1335,0x1e009804201c00b004401c00d404802000c8030010005), (1379,0x5e41e00e106482e015e0a905382180e005802300e0062007), (1400,0x8003fc1f40ee074839c1bc07e), (1441,0x2f20ff07803a41c20d006482e015e0a905382180e005802480e0062007), (1446,0x2300f004c01c00b003801a8080010005), (1447,0x10007f83841a00c905d02c01320920470228110060), (1680,0x4001fe0fd070835c1a00c905d0248114060), (1697,0x8003fc1fa0e106f83601a00ba0500248114060), (1700,0x4001fe0fd07083601a00ba0500248114060), (1705,0x3f41c20da06803081740b005782b41440990490230114088), (1720,0x7f838415e0a004f826410e01e), (1723,0x3fc1fa0e106803081740b005782b41440990490228110060), (1754,0xf007402c01520a404401c006c028)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f907dd81244091a06a500eec04240819019384a7823441192087504348222c12960895061a8231c111208730433824841222091d000280044002e0b1f046b8314404720273013c809f403ba01b100d683eac1eaa095f00c9825c4184d057581348347c18a20005000b82c7a0acf0a6f043d413d6129e0625031783f7411ad034584a78222c10d2087504648264c11b200cf04a2822ac12960895048d8245c002a02e5068f80c8c015a006081a1c253c11160869043a82324129208a104a582254085609930214822d4085a0f5f049282514115606cb046c8033c186a091d024d80dcc068a059b02c082354068602690030802b40c5e032301a4c0b9411a5034584648159c0a9a0e0c81a1c126c06e6059b02b58234418a2062504698053c03730e9b04664055602d6002d04a78232410ea086904458252c112a0c3504a482284128a08ab0492824741236091700dc83d7c0852042b0216810bc116a099301a182354069208bf006180d140d6a06cb027881eec10f6026900028347c09360373031a818b418a208d30468805541c65037387db8165c0a9a08cc81a2c22ac069208bf044a82324111608750434824941236091704658126c068a08cb024d822ac11160869043a823241326043904d3830d412420925048e8246c0d72045103bf80bdc06fe018b013a8234c000a0017074c81c040c660419020d827e4133208d706288098411a200d1011d836ac0e9a0e8f046e40d2611160869043a8232413260895061a8249409b206cb035c81ad41196049b017b80dfc11a60005000b821ec07ca0633020d40d0e1296094f044a825141156088b0434821d411920993021c8269c186a0949045082494068600db0061813d410f60df3036580f9c0c3e08cb035c8106c0936001701bf40d0e11160869043a8232413260895061a824741236091701a1836b40d6a061902b8821ec169a0f9307de40d0e112a08c90445821d410d20925048d8245c1196049b01a180d160d9604f103dd83ef410f5034384658126c11160869043a8232413260c35049082474123606b9022881dfc05ee037f00c58234c000a001705a68183c062303e7020d406e6005a094f043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce091104928246c122e077b03b9810f40872043b045f8264c19fa08e904d080cdc0c0e0aa504e28341c08aa047b023b832d4196e0cb90188827e409e209f304f781b2c13ae06b9035a81abc125e08cb0527825a40de6075702a9823540c3e070f02ec80dbc019e0d1300dc83e6411b901b980678253c11ae002d00b5832cc007608c7043982484123a0107018080ca41a120d150592832ec197e0d1706888343c1a320cbd00dc833041a1a0345068580dcc13020349013080d0c04e60951060c4154e12420911048d83c0206df061f01a6c1c3c0e99031184a7825141156092504a5822541192087504348222c186a077b04a4822840872099304d082a9408ee047b022a8181c10ce08730463822241ed208e5073f8340419fa0773045f810ec087a016b0016824841222091d048d821ec0696002507e380114026600c1013480d34020e0c19005b8143c060203110235823540d8e0a4f01b78232c02ba01670468837a40b9206870282c098411ad036f835a818641cc9034d84648222c11ba0fcd046581ad40aa60b0d0766405ae005a094f043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce0921048882494123a091b048b8049c0246012500b582364069a08d701d380e7c11ba036f03bd81dcc087a0439021d822fc13260cfd04d08181c154a09c5023d811dc0a0a087b07e3800941f9a00450465803040d6a00b7038a81e4c161a055384b28154c0dfe0eb28282c115409e209f304f781b2c1f3206af074740dbe1192087504348222c112a0c35045583d7c0852042b0216810bc132609a7021c83eec08aa045d022f8116c1d1e09c501b7813c413e609ef036582cdc0d520e6681b7c222c10d2087504648264c087208b5043d82d34000a00a300c5802641a3e077f03828126c0eee08cb05878259c0db60575035340d36129e016b046c8049c005a0875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12420925048e8246c069a09f104d482714167e09a107978264c19fe08eb021c81dec0852045d045a83eec092208dd04f4827b4073e03bb034e83ec40c760627031a82d3411a608cb00c58053c030d034d84a7805ac11b2012500918049c005a08c9043a821a41116094b044a830d4129208a104a2822ac12420925048e8246c06de077b07af810a40856042f045a8264c134e034d07dd8124411ba039f01c8819240a0a0a1b033d83a5c09e2065303658234c0d7206b5017b8232a0cf708b50464821d410d2088b061a82484123a091b048b821ec169a000500518062c01320d1f03bf81c14093607750465819640c6a0fb7079741926112a08c90445821d410d20d75029b83a5c09b20b4d03658062c0efd034d845a821d410d20453022e8117c08b60d7504e2827e410f60b4d00028028c0132070501a681dba06df092504a582524129e0869043a8222c1192089504a2822ac1142046300918049c10e608c7044483da411ca0e7f0680830d410ce091b021e810dc087208bf04c9833f411d2042b04d080cdc13ae060704e2827e410f60025063e80304016e0aa5023d811dc06de08dd01cf80c4411aa0613070c40dbe06de0f3107914181e09060485023c831e408eb047502374118e186a050d04d18392c134e0993021581dec063704790239405ae02460127001d800b4129e0875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12420925048d82c1c075e039701d2823740eaa0d77043d8216c19fe0e5d07af82684063609b304d6826a4195e08d106ba8275c0d36069f0286838dc0d2e0607033d805ac08d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x109042c8096c06f5019380aa8253c11b2016b0067800ec1296089504a2822ac124a0869043a8222c11920949045081b2c08560993048b8246c123a0f5f0217810a4116a034302b3802b40646031f04b68135c117e09a7021f800b4186a0921048883adc068a08d3027a82c5c1ed60f2f04cc83ec40ad605710468815d403260d270628817040ca6) (ReplayFast.packedGroup 1 0x19384c9802b4064602e50469818bc1b5a08d500c98135c117e09a7021f800b40b82065304fc83eec0922048d03528094c11ba))))
def a5 : List (Nat × Nat) := [(170,0x7e83e41e00d00600160082031), (181,0x7e83c01a00c00408160082031), (201,0xbf05e02300fd07c03c01d00e106803241840c005c82c015e0ad0548294144099049022810808003c81c00b004101c00d406202e0140080010005), (220,0x3f41e00e106202b40e004c), (238,0x1fc0f0077837c18e0bf04382000ec070028010406e00e), (392,0x6c035c17009904a022010e018), (397,0xbc05802bc15a0a7052023c11802c), (417,0x17807e83e01e00e8068032414a08002c0114082031), (420,0x1e00d403c81d40e0035), (422,0x8003e41e80f306c035c170078), (439,0x8003e41e80f306b82e0132078), (441,0x1e00e806c0340192088038012008a005), (561,0x3f41f20e106803081600af05682a414409d0490228058028), (570,0x7e82f41600ad055029011802c), (642,0x160078038010007002f01600a0020), (681,0x19008603401600ae04901b80c404c007), (691,0xf004c02100e005802200e006a0240100030010005), (771,0x1fa0b005782b414e0a4047823005c02c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x895061a82524114208d50232810ac124a017b04658033c0076016b048e82484005a0945045582684154a030b023d811dc086e08bf024980c7c1e7604010303827140876043d047480cdc131a0409020a827e41bc20fc907df8235a0617092504a48253c1142094b044a81194085609a1055282514115608e9019b805ec02aa08d90067805ac0076002d0464821d410d2088b061a82484123a044b020080c74063e030b04d6811f4090208d10213822fc0927030101868237406ae078c8213c219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba0895046c8249408560c35022581004124208cb06298062c089e091d048d83bbc0e5604d7045a821ec16320e99002180114148e0091001480d0e093a04bc8185c253c02aa08d90067800ec02d6094b044a82494129208a10232810ac1192087504348222c186a044b020080c7c063a044f04a2822ac11d203370433821cc118e088907b4823941cfe0d01072e8268402f608cb001682484123a091b04e280c2c1dde04d7045a821ec1b0a0f8f04698003403060c5300c0823e402ce08d102af801141c5e013301e780d0c14aa06df035e823740d8e046b02878306406f2042704f881412084f09d70213818241b31034384688388c1bd203428006c253c123608d904a5822541192087504348222c186a092504a4822840856044f026b821ec0896040104a2822ac1dde08b506c28234c134200cf048e80644031600430006802541c5e0c1902ae814bc1bd606bc8185c271411420aa5046582364115608750434822fc0602030d046e80d5c032607530185811ac0d8e06bd036d8388c1f9a053100c183cc4031609f303d841196129e017b04658055411b200cf00b5800ec005a0875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12420925048e8246c122e0993067f823ac134e0439024d8124c080206cb0225810a4085e08b502b380f9c09ae03bb045f811941f62032300c380ba405be019106958096c09eb0095060c4124e112a08ab0445821a410ea08c904c9810e4134e08eb0433821cc118e088907b4823941cfe0d01067f82364186a08a1004980c7c0316029501dd811941dde08b505a68135c0d96044f023fc10b416b90465844a822ac087208c9043a821a411160c3504758269c07760579046c82284117e03010186823740eaa0fbb01ab8064c0ea60b0f0363810b4089e030b0235826e4134609d70230c24ac081b0531021240c2e08c2050d02858271413ae09ef027d40a5607ce03f50729405ee129e0155046c8033c02d6003b00168232410ea086904458252c112a0c3504a2822ac1242091d048d805ec080206b1035580c7c052a099304758269c0872030b046a8398c0ae208bf01dd80c04061a076d046e809a4161e019301abc19b40d1605048185c252c129e089504a2822ac087209a7046c8033c063e031d0464821d410d2088b061a825241142092104928247416aa030b017f822fc11ba0eef03aa83eec161e08b5022a8064c05be0a4f01ab809a404a60e4b023282cf206af094504a58253c112a08ab04d382494117e0c95021c824741236006101f980d1609ae0f3c814ac253c02aa08d90067800ec02d6094b044a805ec0802031f018e81aac0d6208c9043a821a411160c3504a482284128a08ab049082494123a091b0474810ac13420337055281154149e06fb014a810dc1dde07230227822d409ae0d83043d8234c1876054f01e780f540086026901ab8235c04be034505dc8120408fe0e2b02138278c081a05ed03058162411aa00d1862880342081b08d902ea829cc11aa0b55025e40d5e11a6062503298175c06ab09f1062c40d1611a608ab046b8097c1772034504d6826a411a205d706288182c11a9034587158388c068709e5021340a5602aa016b04a782364019e003b04a58225402f60401018e81ac4111608c903558251411560949045082494085609a1055281154149e06fb047480cdc063e002d043a821a41242091d045f82d540602030d046a82374161a0193033681a240cfe068b046b8275c04c2050d013980a540f26047d0299838ac183209db016ac0d5c0ee9029584a7821a4124a094904a582254128a08ab047480cdc10ea0155046c8033c0076016b00bd81004063e08bf01808237416aa08d5001680c34111608c9035581ac4161a01930344819fc13ae066d0450810ac13420aa5061a811ec0902044f0715809f413e604b504694064e0f2a049303c8405ee129e0155046c8033c02d6003b0016821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867048882494123a091b03658064c1f22044b045f810f40872043b04c9833f41342060705528271408aa047b023b809f411a60343018f80c8c12da02d50172822d40a160f85027081b1c10f60fc705278009412ea017b002280a3401820295005c802dc092a0de481a1c253c11160869043a8232413260949045082484123a0301018680c2411ba078d046a81e4c0cda09e7046b80d541e6209f307d7409f61b120e49027d4064e124a094b04a7821a410ea088b046482254128a08ab04a4822840d960155046c8033c02d6003b0016830d41242091d048d8245c1ebe04290215810bc116a099301a18159c09ae00ad045f80c8c05d202df06d6823540326001700488025404b60c19009d809cc01760f9701294096e129e094504558222c10d208750464825241142094b044a810ac132609a7049281b2c087e042d00848041c09220489060e8237408b606db07884064e129e088b0434821d41192094904508252c112a042b04c98251411560917048d8247402aa08d9006783d7c085e0429045a800ec02d6034302b3836b411aa092106938064c04a70c510468815ac01a1019384a7825241142094b044a810ac122e091b0217800ec02d6015501a183d7c1a3a0d1f048e82364019e0429045a8159c128a08ab0492821a410ea088b04648064c0d95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49d845f821ec084f0025063141026129e094b044a82514115608d50185810dc117e092504a48228408ca042b04d082a9408f60607021e8219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba098d00bd8232c02aa08d9006782444123a091b020483f1c02ba016702e4823420813094f00aa823641192087504348222c1296) (ReplayFast.packedGroup 1 0x102611ca0e7f068083974019e091b046e8041c081209e7024e827cc13f209d7046b81a0404c1))))
def a6 : List (Nat × Nat) := [(6,0x2920f807803201800b7053023810a08003a8160082031), (104,0x16007803801a00c605782000f207002c015c0a0020), (189,0x7e83c01a00c90600160082031), (201,0x4001fe0fa07b037815e07e), (297,0x2c00f007003401920af04382000f207002c015c0a0020), (301,0x4001fa0f407803a014a07c02080fc06e031), (318,0x3e01aa0c906002e416c0a4046022010a038), (330,0x2300f006b825c10e07002c00e0040008), (362,0x8003f41f40f406e02f00ea03d), (389,0x2c00fd078035c1a00c00530160082031), (417,0x7b03c817c0ba05b82d014c0a204b024806c032), (418,0xff077837c16e0a9053026412c036), (426,0x3841a00b0057827c118088), (427,0x2c00ff078037c1ae08003801600a0020), (516,0x38105801fc0fd078035c1a00c206002e816c0a2050824811408003c81d80e005802b014008404101b80c404c0220100048014004), (518,0x7f837815e0a004f825811c01e), (531,0x5b02600ec05801f00e006e0260100064010007), (560,0x3fc1bc0af050027c12c08e), (562,0x2c00fd078035c1a00c00420160082031), (575,0xf807803a41900c705682a414a068), (585,0x2c010007803b81ae0be04001e40ee07002c014006e020), (634,0x14006002000ea04101f00e006a015)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9930473821ec03f20207024d8235411a60d1f03808194c009205e90204c31a4189e05f501dd4096e11b208c9043a821a411160895061a82284115609250323813c40d9606b5035c8232c04b60f5f0214810ac085e0441024d822d4132609a702048235c1d2e09f902318194c11a60e270103810620813088b0434821d41192099304738232c041e01f1046a80f9c0776041b07d88005c0e69025b844a8236410d20875044582324115608a1027881b2c0d6a08cb035781aa4186a077b021c8264c13420aa5030381154138a0a4f04fc81bcc11ae036f00b5c07c411a9015584a78232410ea086904458252c112a0c3504a482284128a08ab0492824741236091700678096c0812087b00b580554119609930322823a413420fc3019b8235c13f20d53032781a6a081308a1043a821a40412021b0108807f411a608d7046a8194c1c32069b04dc827c413ea030b82588275a04b708c9043a821a411160c3507af810a40856042f0473822d4132609a7021c8055410f6021501048086c03fa000504658234c11aa057101dd8167402f703f506d24055602d608cb06d68191411aa01f300f58055202d7021701028083402ab08d3046b8194c156d003b80168253c10ea087304648231c1112088b07b4823941cfe0d0104348252c112a0c3504a482284128a08ab043382484124a091d048d8245c0076016b00aa82364019e017b04658102406160cfd072e82634134e0439024d811a4117e0b550184810040646044b07bf810a4085e08b5017480b7c04b6049302328119a092708bf0433821a410ea087304648231c1112088b07b4823941cfe0d01067e826341cba08cb0138809d4030e0fb1069380eec01220b13005d411a6119608670434821d410e608c904638222411160f690472839fc1a020e5d024d8225419fa0439046c830d408d2044b02278100409ae009300c581daa08d308c9043a821a411160895061a83bbc116a086704398231c11120f690472839fc1a020cfd021c8269c131a0e5d046c810b4085e0567026b80f940d9603bb020082d7208cf094f04a48228402f608cb0433821a410ea087304648231c1112088b07b4823941cfe0d010185839740936094b044a8251411560cfd021c8269c131a040900aa82364019e016b001d800b4186a09210492824741236091705aa80c240802032303658112c0852042f045a8159c05ca02e9016f8135c11a6025b0249815ec0ca609f904e2811a408ce076e82bdc232411ae00d1065883ec414ba057502bf4124e1156043904d38232410ea08690445830d4093a048d02298117408be045b04e281ddc13ca09f30798814da0617040904a7805ec11960155046c8033c02d60875043982324118e0889044583da411ca0e7f0680825241142094504558252c112a086904338248412220925048e8246c11ce08eb00b0833fc1ebe09a1055281414087a0437045f800d408f60d3901858124a0a0b094f04a48228412960895047383d7c119608d900678232410ea08690445830d41242092502258113c08020f070755822fc031604d700304124e114208670434821d410e608c904638222411160f690472839fc1a0208e7067f826841ebe08cb00b0823ac186a08ab021e810dc08760607045f815ec138a0fc704fc803420617092504a48253c1142094b044a8239c1ebe08670434821d410e608c904638222411160f690472839fc1a020cff04d082a940812017b04658058411d60155046c8033c02d6003b00168251411560921048882474123605050185810f4086e0477045f8124c1f8d050584508225411ce0f5f0433821a410ea087304648231c1112088b07b4823941cfe0d01067f82684154a08cb046c830d411560269013a83aac0a0a0401023b8112a0813094f00bd8232c02aa08d90067805ac0076002d043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce0921049282474123608d50204809a404ea06490473833fc1ebe033704d082a940d4e0505023e811dc138a044b04f28100403060c53047c8059c11a20ea704eb827cc1ca505058455822541142064903538239c1ebe08cb046c8232410ea08690445830d40a0a08bf021b83e440912040104d681b9618a608d08353c2284112a08e707af8219c10d20875043982324118e0889044583da411ca0e7f0680833fc13420aa5046582364186a05d7023d822fc0896044f026b8100410f6068180c1819ee11f200448324c232c10ea087304648231c1112088b07b4823941cfe0d010434830d410ce0cfd072e8269c0872029503724175e119608d9043a821cc119208c704448222c1ed208e5073f8340410d20895061a8228410ce08e7067f83d7c13420aa5023d8112c0802031f062980c040b0308d102bac1b7c11b90505843a821cc119208c704448222c1ed208e5073f83404112a086904338127413260cfd04748124c0f61049d84558269c08720e228249c236410ea087304648231c1112088b07b4823941cfe0d010450822ac112a08690433833fc1ebe033704d08124c0602030d046e81e4c0f1a075303448275c1252050d04f980ef408d6076502114124e114208670434821d410e608c904638222411160f690472839fc1a020cff04d0822541156033707af82364186a031f0191810041e76044b02708181c116a09c5017280ba413e609ef020a8103c15d608d28204c253c11aa017b04658055411b200cf00b5800ec005a0875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c1242091104928247412360465047482634085609a1072e80cdc154a04550185810f4086e043b0303811ec08ee08bf04e28124c063e0401079d810241f9a0fc7020a827e411ae0fbf07e541026123a092104a7800b402d60155046c82354128a08ab0492825241142094b044a81194085609a1055280c2c08f60477021b822fc092608c9043a821a411160c35030382714087a08e9019b8219c10e608c7044483da40811) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d3035a83e6a0883087b0450822541ebe04290215810bc116a000502208235c0426020f023241106112a088b0434821d4119208a102158264c087209a7043d83d7c085208b50002810bc186a063d023180f7408ca020f02204119611160869043a823241326087b061a8232c0d6a0f6b01b9815c41a3e0e7d046a411060c7a088b0434821d41192) (ReplayFast.packedGroup 1 0x46983328235411a201f900f68232c1d9208d28233c23241116087504348084c041e01f501018232c11aa))))
def a7 : List (Nat × Nat) := [(29,0x3f41e00d00600160082031), (170,0x8003f41e00d003c8164082031), (181,0x1e00d603801840b2049), (189,0x6b83541920c504c025c10e08401c009004001900a0030010005), (301,0x8003f41e00d004c81e00e005901880b8058028), (389,0x7e83681600af056829013c09c049023011402c), (516,0x2000e106e03601ae0d30530238110087030006402e006), (544,0x10007e83e41e00d005802bc14a098038016407002c0140080018008), (562,0xf907803601a00a904c02100e005902400e004802000a0030010005), (563,0x7c83c01520a103801840b2019), (564,0x56807803981c20df06d83601ac0d0061022811007002c8064014004), (590,0x7803b817c0b0054821c0e002e), (642,0x1f00f0064029810005802b8104062007), (698,0x1e00ef06782bc0fc070), (704,0x1e00ef05781f80e004e), (747,0x2f014807e83e01e00ef06402c015e08003801600a003801b80b0050007), (829,0x11804c016008e0380100064010007), (832,0x14808c032013006802c01400920380100064010007), (882,0x2900f006703200e006802c0140092007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c9074d823441af608d700ad822d40472057f01dd8358c07ca08bf02318236409e2077b0365810bc0d7202f707a983b4411a6031303d58124e0c660bce8231c253c11ae08d5049082474160e04178184831fa079b094b04a782254128a08ab0445821a410ea08c904c9810e411d6086704398231c11120f690472839fc1a020cff001d800b4136e09c1061a825241142092104928246c07ce03bb07d8815e408c608d9023381384116a041301e68061c0306014100a580514080208cd04698112c0d92065d02168322c0082041681e6c253c10ce0869043a821cc119208c704448222c1ed208e5073f8340419fe094b044a82494128a08ab04a48228413260439061a823ac005a09b701f380eec1382003b02318236408ce04e1045a80f341f620413020f8005c09ae08bf0067815dc11a2057904dd80644066602750323812c40896028b05ae81b1c14a60a510235814340a1e0e270324828ac1e5e049307a1819b4075e0d83060c8366402120105075f41926129e08d90067800ec005a09b704e0821d410d20921048e8235c160e0d830130830641b3202450121804241d7d0647813a8252c129e089504a2822ac11160869043a82324132604390433821cc118e088907b4823941cfe0d01067f8252411420921049282474123609170216810bc1a56014100a580514119a08d3074d8197411ae0b0701308090411ba0fbb022a8105e149e06f9071e4104e129e08d904a582254128a08ab0445821a410ea08c904c9810e410ce08730463822241ed208e5073f8340419fe0c3504a48228412420925048d8245c0c1e0615046982c1c002a014500c380ccc1a560d83021781004089503cd84a78252c112a09250434821d4111608c904a2822ac129208a104c9810e4186a08eb0016826dc07ce03bb04e0800ec08c608d9023381384116a04d7045f8104c082e094f0433821a410ea087304648231c1112088b07b4823941cfe0d01067f8001411b200cf04c98252c112a09450455810e4186a08eb0016826dc0776057907d8800ec137609c104a48228412420925048d8245c079a04b1022580a2c1ec60b5d00c88062c066606c7076c811ac0042050d02878126c07660b0701d780e5c1c3208dd04eb819b40819049b878780c7a079b08ab0445821a410ea08c904c9810e410ce08730463822241ed208e5073f8340419fe042d021780f3408ff0d2b00c340f36115608c90445805040296014504668234c0d92065d064583c1407990467861a81b2c089e028b023f4118e11160869043a82324132608950455810e4186a08eb01f380eec0af2086704398231c11120f690472839fc1a020cff06818249409e2061f03bd81b2c162a0f730216810bc0d7208b5000280bdc06fe08d300a08052c0e0208cd036481974191605ed02ea80f36149e00418532836a20077002d04db82704129e0875043982324118e0889044583da411ca0e7f0680821a412960895061a8219c1a06094904508251411560925001d8119c0c8e04f1036581ad40d5206af035c8232c0c0e08d70515828941e5e08d102318264c19fe08eb021c805040ef6042f01e68235407ce0f7301dd80104093503cd8433821a410ea087304648231c1112088b07b4823941cfe0d01067f8232c03f201e900ad8106411a603cd039a4118e1192087504348222c186a09c10323813c40c0e08d703d3826ec1142042b055281154149e06f3023180dbc11aa01f900f48192208c709c10231808140c930c2b04694181e1192088b043a821a4041e01f100ff810641c1e08d5046980f140af703e704c94119e005a003b04dd8253c1192087504348222c12960895061a825241142094504558236408ce08d70106807cc119608d506d68264c08560fc28233c253c005a08d90231800ec136e09c1043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce0a2b0512828bc0c7e0f2f04688232c031202050106807dc11a608d507a18119c09260f5f0215810bc11ce014104c983cac07ce03cd01dd8126e1f6207348249c253c10ce0869043a8222c1192094b044a82514115609490450821cc118e088907b4823941cfe0d0100168270411a208cb023382b3c117e08dd008382364072e00cf04dd826dc186a092104928246c0962044b0708814dc13d2041f01e28264c19fe08eb00a08366c1f620b5d00c281b1c0322046b0234c143c18310467861a824841222091b021e810e413260cfd01e283c0c02ba041f0786806120077094f043d800ec11b20463810a80844088308cb012dc28bc11ad003b84a7821ec1192087504348222c12960895061a82524114209450455824940076077303bd80d2c117e043d021c8102411ae0a2f012d8085411950409843d8219c10d20875043982324118e0889044583da411ca0e7f0680833f4004a0993061a824741236021301078080c119608d3051181ad41c72054f046880f5418e60f2100244096e129e08bf0433821a410ea087304648231c1112088b07b4823941cfe0d01067e800941296089504888246c144a0a2f03d3818f411a208cb00ae807e4040e0d37046a8234c1eca01f58380805ee0e9a045103a7400ee129e087b04db8232410ea086904458252c112a0c3504a482284128a08ab048e8246c122e0f5f0214810ac085a042f045a8264c000a00db021c8055411ae07a7001d4055611160869043a82324132608e7043d830d40426020f00fa8080c119608d5046981ad40ae203bb00bd831ca0077088b0434821d4119209930473821ec136e091d048d8245c14560a2f031e83cbc1196020f00fc8081c028208d504698347c181e0701032980124081205ec8016c253c129208a104a2822ac12960895049282474123609170016800ec02aa08d9012d821ec08c6042902208036c11690463843a821cc119208c704448222c1ed208e5073f8340410d20895061a822841156086703bd810e408760993047482684066e060704e28119c11ae063d0231827c41aea09d706348386408d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f103bd81b2c162a042f035c822d405ee0d2b046981926000a0647800b809960c66041880cdc2884145608d1046b8056c0472018700db809d40362019b013240c4e129e08d504a582254128a08ab0445821a410ea08c904c9810e411d6086704398231c11120f690472839fc1a020cff04dd826dc186a0949045082484124a091d048d823341442) (ReplayFast.packedGroup 1 0x64f8445821a410ea08c904c9810e410ce08730463822241ed208e5073f8340419fe0c3504928246c122e))))
def a8 : List (Nat × Nat) := [(22,0x1fa0f00680300082031), (29,0x1fa0f00600164082031), (32,0x3ac1960b0057829811c02e), (170,0xf907802a414c09804702100e006102c80e004802000a0030010005), (189,0x4001f20f607a0360152078), (205,0x1e00d106683200e005802b814009a049022008001c008), (250,0x8003f41f20f606c0354152078), (301,0xf006883240e0060), (306,0x7c83541700a004c8250110018), (393,0x1fa0f007303581a20c806202641080580260124082031), (486,0x1fa0f006b83201800990420124082031), (516,0x1f20f006882b415209804301c00c205901c00dc062026), (521,0xf807803641ae0c804c82100b0049023010406a031), (523,0xe006b02000f206102f01600ae05002300dc040016), (544,0xf006881c00c0048), (561,0x3c01c00d603c81780b004602080dc062016), (563,0xf8078032018e0c205c02c015e0ad054829814409204501e4092028), (564,0x14007e830017a0ad040010407c038), (575,0x6402100b0050024811808802400a0030010005), (585,0x8003f41f20f606a82e0132078), (589,0x1780a003e018008003c81a00b004101e00e006e017), (701,0x6b830814409904b8248114084), (771,0x1e00d805c028013208803801840b2049), (803,0x1f20d505c028013208801a806002a005), (804,0xf906a82e014009904400d402a005), (807,0xa483e41e00c805782b41520a004c82100e00580248110062028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41102be82c1c0a1e01e7019180cc4065a0d3507858306203cf08d5043a821a40602030d046e817f40bfe0689051d8275a00d3094f0433821a410ea087304648231c1112088b07b4823941cfe0d01047483974129208a104a58225408560c3504a2822ac12420925048d8058400d2018300c3815d41e0608d904698033c05160f3b009e8051c08960f91027082334117e08b5074d80c241e1202e5058380c8a00d3094f0433821a410ea087304648231c1112088b07b4823941cfe0d0104748397402c2094904508252c112a042b04c6830d4128a08ab048882494123601e7003481dec0d72030583b9810f40aa608be8034c246c124a091104a58253c128a08ab04c6825241142089502158219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba016100f38063c0666018b04db82704186a08d9006780a2c00d206bd021d829540a0a048902278388c02460b0701d780e5c116a04d7046e822fc0a620309001a80c84017602e500488234c1e5203c5031483d0c07f2041e8034c253c11b2091b04928244412960945045582634129208a1044a810ac10ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d00b08079c051600cf0199826ec186a0a410363830241af6046b0469822d40a1e0d83003482c1c145608cc80f3c232410ea0869044582254186a044b07c8810f4117e01d7801a834f200d308b505208259411b2018d01998074410ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d00b082284112a042b04c6830d41156028b0529830241c5e08d301e380b94027a01c701908026403ae030901828014c1a7a0069021e801920337003b0016826ec1382094f043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce092104928246c13260cff021c80f3411aa0489045a8066c0d8e042d03bd8113c0896046b046c813cc09ae028b052881434117e0313018480ccc16aa0321063d82c1c075e039701d980b9411ba08d303148194c0d420c8703bc4066e129e03cd046a8219c10d20875043982324118e0889044583da411ca0e7f0680833fc0076002d04e0825241142094504558252c1242091d048d8066c02960c0f02b18288411a2015b00c3809d40c9e0c510583823620337094f04a582254129208a10464821d410d2088b061a8251411560993021c81224116a03cd046a823ac10ce08730463822241ed208e5073f8340419fe003b0016826dc12420925048d8066c03ce06cb022781aa40d5a0a55052c82364091a03bb00678114c08be045b01ef80f94117e0309018980ccc16aa0321063d82c1c076602e906ba81dba0627018300c08056c0282024f84688092e144208cc80f3c253c1296089504a4822841192087504348222c186a094504558264c08720489045a80f3411aa086704398231c11120f690472839fc1a020cff001d800b4136e0921048882494123a091b0278813cc09ae08d9045f80c2403ce014100a28233411a60a21074d8197411a208d705838056c04720c51076880cf404f206ad0191806b4089602e9016f81b74168e048c80f3c253c12960895026b822fc079a08d5027882364061204f304a4822841192087504348222c186a094504558264c08720489045a823ac0076002d04dd826dc12420925048d8079c0962044b035682964030203bb019980f7c080a040b05aa80c84160e02e50174835d40bca08d280f3c253c12960895026b822fc079a08d5027882364061204f304a4822841192087504348222c186a094504558264c08720489045a8219c10e608c7044483da411ca0e7f0680833fc0076002d04e082484123a091b048b810bc03aa018700c880ccc04ea01e7069580014002a001704698092c11a20313058380ebc07660629032981a84083e024f02eec358c03b1031384698236418a2032303148194c055f02e902f24092e129e08d904a582254129208a10464821d410d2088b061a81224116a003b0016826ec136e0925075a808fc160e0c19004ac0254064501d584a78252c112a04d7045f8235409e208d90184813cc129208a10464821d410d2088b061a8251411560993021c81224116a08eb0433821cc118e088907b4823941cfe0d01067f800ec005a09bb04db82484124a091d07d88056c077608d106b18101408160eb50510808fc160e0f2f0157807520337094f04a582254129208a10464821d410d2088b061a8251411560993021c81224116a03cd046a823ac10ce08730463822241ed208e5073f8340419fe003b0016826ec136e09210492824741236031300a08092c1f62015b01dd823441ac603e5075a822fc03360181011f8030c0aea08d9058380c24080202af03658112c080a040b00ea415d609e206b903654122609c20b148157c09c401760273060c8246c122e02af00448349a047f094f04a2822ac124a01090083815d4091101d5846c8235c11a208d504558232410ea0cb105d78098404be08dd011f807541772021f07dd81b7c168e08d302f58171c0df20a3f02ee4066e005a09bb0492826dc129e08c9043a821a41116094b044a830d4079a08d501258056c11a20eb5048d8247412220921001d8219c10e608c7044483da411ca0e7f0680833fc0282019b04c982704129208a104a2822ac066602750327819920497091b048e824441242094f0016800ec079a08d50433821a410ea087304648231c1112088b07b4823941cfe0d01067f805040336094b044a8251411560993021c823ac136e09c1061a825241142092500c380ccc04ea01e70327823640cca0a250468815fc07760d6301ef80f94117e0309064080764049e024b046e81e640eaa0d7506348102c0d96028b035e41996129e08d900678252c112a09450455810e40076002d04db8232410ea08690445830d4129208a1049082494123a08d702e882c1c19620baf012f823741772021f07dd81b7c1d1608d3022a822fc149e0bc3037c81004168e044a8327c193c1129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa4f062380f7e0baa05e881e6c253c129608950492821a410ea088b04648251411560949045081b2c09c208b5061a8066c08560f91045f8112c0876043d046c8033c005a003b0034823a4066e086704398231c11120f690472839fc1a020e5d04c6826ec12420911048d8061c1e0608d3009e8051c05ca08cd0717828841d360b5101e380ef4080a) (ReplayFast.packedGroup 0 0x102e0aba))))
def a9 : List (Nat × Nat) := [(52,0x3f41e00d1064026410a05802b8124082031), (74,0x2f00f804001e40ec05801e80e006a015), (205,0xfd07803201800990420124082031), (234,0x1fa0f006b03101800b905282641080490238110082031), (235,0x149043015c08c0370130038010007), (243,0x3c01b00c605d027012c07903b81c00ac037), (287,0x78033c14c08e02080fc06e031), (293,0xf0068833c0e004c), (295,0xf006881c009c04c), (343,0xdc06c035418809403c81d40a8035), (386,0x1f20f006402c015e0a9053829011008603801a00b005702480c4050007), (393,0xa403c01a20c803801a00b00570280124010005), (486,0xa403f41f00f007403201800990248118082031), (495,0x7a03cc1b80d806b8354128054), (517,0x3a81cc0de06e03601ae0d506303141840a204a02140ac054), (580,0x2d415a0a90530264110028), (698,0x7c83081600af05682a414409904902280d2028), (750,0x2ac0d604c825c10807602f01600ae046), (807,0x5241f20f006402bc15a0a004c82100e00580248110062028)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd010474839741242094504db826ec089e04b504698088c117e000d07b1823e4008a032b018f8235c04d20261045583bbc116a0aa5022b8115414420f2f01248237406f200ee8006c253c12960895046c82494129208a102158232410ea08690445830d408960401001d800b4136e0333000680c7201df094f04a58225411b2040105838235c118e088904398219c1242091d048d804cc031602690195830641ec6018101308097c1f7e031f0498803bc02ca013f00cc80674048e037101ba80bec1a960c268124c1b7c19290223846c8219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba087b044a830d4114208ab049082494123a091b001283bc4008a0d8700c582374030205d7064a8157c1dfa04fa80c7c253c032a08d905838235c128a08ab04a482284124a09bb04a58225408560aa5022a821ec069608670434821d410e608c904638222411160f690472839fc1a0208e9072e8263412420911048e8246c087a0437021d811ec08ee08bf07e38009402ba004504688030404d2032b051083b8404c2025f0797823740d0e021f04698071c061a071d05f380c8c149e028b014081c24031d01c783c581d840f19019584a78235c128a08ab04a482284124a09bb04a58225408560aa5022a821ec069608670434821d410e608c904638222411160f690472839fc1a0208e9072e82634186a09210488824741236077b03b9810f40876047b023b822fc1f8e002500ae8058402ce004504688235401820269051083d941e5e019501cf80ee411ba019b834181e32032b08d5046b810ac1192088b01308097c0d0e021f0469818340e02060502ea8293c12ca06af00c7c15741d650069801d800b4137609c104a78232410ea086904458252c112a0c3504a482284128a08ab049082494123a019b0474810ac066e0aa5022a801a411aa0195013a8063c11b204f103bd81b2c0876047703578293c0de6036f03cb81eac0f4e08dd046b83efc04c2025f012080924177208d1033b8288408220f2f04eb8102c0bb2075702df8192a031f0195013a80644129e002d001d8066c00d208d504a2822ac129208a10492826ec12960895021582a9408aa08e9019b8219c10d20875043982324118e0889044583da411ca0e7f068083974131a0cdb066c8334c19d20c35049082444123a091b00678063c0d96044b07c881384087a043b023d811dc117e08b500e38235c160e0261012f83eac19c60ccd0471833d404460d3d00ae8059c11a2040b01254088e114209c104dd8235c177206770433821a410ea087304648231c1112088b07b4823941cfe0d010474839741a060921049280fb4005e02230510810441e5e0cef0114833aa044708a104e0826ec11ae0bb9033b826dc10d2087504398219c1a0608d102e88091404820b5102128237413ae0cef0798833ac0f1e022303b38234c078a060f02ab807460ba605ee80e3c074411aa08670434821d410e608c904638222411160f690472839fc1a0208e9072e82634136e09c104888246c14560a25030a8171c1e5e08d100ae834f40afa03ed0012800bc0c06041f021280f14078e03bd04eb8234c0bb602e5009e8071a031f027500c780ccc03a2094f00348235410ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d04a48228412960895021582634137609c1061a825141156091104928246c076604f103bd81dcc0e7e0731021e822fc0ac60a250468805740b470d3d02b2c00941861056384a7824941296089504a2822ac1192087504348222c186a09490450810ac0ee608bf055281dec08ee047b021e813c4019e08e9019b8219c10e608c7044483da411ca0e7f0680839741242091d046b82c1c04c2025f05dc819dc0ac60c31077083b3c11b90563845f80094105e0ee103c6823720767094f04a582254080209bb0464821d410d2088b061a825241142092502b180ecc119a06c90515835ec160e08b506c18234c078a0557071740ece129e094b044a81004137608c9043a821a411160c3504a48228407660a2b02d78235c160e0e2f03c180f1411a503b384a78252c112a0401003482354124a094904a2822ac11d2033704dd827041192087504348222c186a08a10490817440c2a05a30469804f40b8e0565071780f1c078608b506c180b94075e03b300e28196c18d105658529815920b8f09bb04e081a440cc6066f02d3c19dc13ad05a3830a8194c18120697052b82964158a045b82fe8116c0c09056384a78252c112a04010067801a411aa092504a482514115608e9019b826ec136e09c10464821d410d2088b061a822841242091d075a8288411ae0b07079781e0c063a0261012f8234c0e12068705dc80f141812060f02f481a5c14ae0a5902fe8116e0ba60c7480cac066c0076002d04a7825241142094504558252c112a08c90445821d410d2092501e6815d411b2028b00ca40f3610ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d061a8248412360181062983c0c11a208d30510831541e5d019584a782364019e002d001d8066c00d208d504a2822ac129208a10492826ec12960895021582a9408aa08e9019b8219c10d20875043982324118e0889044583da411ca0e7f068083974136e0d030661833c4198a0cc9061a82484123a091b048b81b2c08960f910270810f40876047b023b822fc116a03cd047c8057402ce08d1075a8288411ae0b0707978102c04e6033d013b809c41f560ce106728333c19aa041107708059411ba068300ca8060417b201a187818234a032b08d90140805d411a208d9046a8228419f608c9043a821a40b8e0195051f8168c146e045b00d080ffc080a021f03028234c061a05e90174c0ba40645019584eb83a740b4e050d066e8065408d60531867c8143e0d8e0cf6822dc2354147e05a30301806840c1e021f046941046136e09c1049581a1407c703e302124102e11ae08d50464821d410d2088b061a8098404be068705dc8087c11a603c503078102c1c5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x895021580d2c10ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d04dd826dc186a0945049082494089e044b0200812d411a60223045f8003418a608d104a7801a410f6094904508252c112a042b01a5800b400760195046c82c1c124a08c9043a821a411160c35022581004123a091b0433821cc118e088907b4823941cfe) (ReplayFast.packedGroup 0 0x9fc05841f8d00ef84a7800b40076006900ca82364160e087b04a4822841296))))
def a10 : List (Nat × Nat) := [(6,0x14907e83e01e00c806002dc14c0850400104070031), (52,0x7e83c01900c004c8124082031), (119,0x1fa0f007003201800a60428124082031), (159,0x1e009804301c00b005702480e006e0260100038010007), (199,0x7e83c01c00d7068829c13008502c0124082031), (205,0x8003fc1ec0ee06b833c17c07e), (208,0xf005682a413208804281c00a8045), (227,0x3fc1fa0f6077037817c07e), (232,0x7a03701b60d806b8354188094), (292,0x7f833c16e0b005782a411c02e), (372,0x17807c03d410007903b0160070035), (486,0x14807803441900ad054826410a0700340160092031), (497,0x6f035c17c0a004f826411c01e), (520,0x1ae0d106782f813e099), (557,0x7b03781b00d706a831817409c04c8248114056), (647,0xe2c6ed07e83b415a064), (664,0xe846ed07e83b41d40e605681a80cc064), (690,0xf906b82e014009904400dc02e007), (721,0x2920f906b82e0140099044021808c0370130038010007), (723,0x7e83701b40ba056828013c0990490230114085)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94904508251411560925048e8018c0d9606b5035d81aac0b1a0585046c82c1c017209930604838bc11a603c300b4822d2017306b5046c81ac40d760dad06f682354043a01a88031c00b4129e000d0465828a41e5e0a2f046b8288c11a2003b04dd827041192087504348222c12960895061a8251411560949049082494123a04f1027082364116a0b07005c8018c0d76044500b48234c1c92099306d6802b411aa01a9818f80666067a0c5080b4c2484123a0149810f82c9c1b0500b98270822d409ae08bf02788236411ae08c9043a821a411160c350450810e4087e0993025882a9404fa047b023b8234c05ca021f012f80cf406460309018080c3411aa08dd00e3819fc0d1209d7049481434077a0423023581d940ed207928031c253c12960895027882364160e04e1045a8235c11a208cb0464821d410d2088b061a825241142094504558231c11120921048882494123a091b048b8112c1ebe042b02178264c1b5a00ad046a831440472033d013c80c7c06460eb704b680b9411a6062f00318349c0aa20c7307d8806b40362097104c1802461ab2028c8031c253c1196094b044a813c411b204e1045a82c1c128a08ab0445821a410ea08c904a482284124a0c350225810ac132600ad048e836b411aa0c51019e80c8c05ca08d3031780c7c12da0271046b808e41ebe08e7026b822fc11120005000b80244083e0d630231802e402d20063014980a32001b003b0016826ec136e094f0464821d410d2088b04a582254186a094904508251411560921048882494123a091b048b800340b0e0a2302c78164c145e0a29046881b2c11ae0f2f00348052409e208d905838066408960f5f02158239c0282099301dd836b4015a0d63046a80754033b0239063f4066609c208b502788236409ae08d70464821d410d2088b061a810e4087e0993013e838bc11a603c700bac0b941ae50165810f82ce202930875043982324118e0889044583da411ca0e7f0680821a4112a0c3504338039c08960439009f8049602ba0cfc8073c3d7c0852042b0217805040ace08b48034c039c09e6087a8006c253c1192087504348222c12960895061a82524114209450455801a410f6000d04c9810e4024a00db00738348a024b094b04a782254128a08ab0445821a410ea08c900068264c087208eb0433821cc118e088907b4823941cfe0d01067f801a410f6003b0016826ec136e0c3504a48228412420925048e8246c122e014900c5805940ef604290216810bc116a056700a08052c028a0125046683a6c11a60fb100ba828840d92065d046b81c040776031304688322c11aa00410306836640bda05a502ea817dc034e01a9052783c940d520b0701dc81d3a02cb091b048e824941296094904a7800b4136e09bb001d801a411160869043a82324001a09930433821cc118e088907b4823941cfe0d01067f82254128a08ab021c805240656018b00b2822fc10f60c3504508248411b20f7f0200806040282014b00a2823341d3608d3036481974160e0d7b018e8361c116a04fb038480b7c11ba044f00cbc2d1c1f7501498475821ec1192087504348222c112a0c35045082d34008a08b50627810a41af603bb03bd8112c01de0c5c8092c253c02ca08bf04a582254128a08ab0445821a410ea08c900068264c0872086704398231c11120f690472839fc1a020cff0034821ec0076002d04dd826dc129208a1049082444124a091d048d823cc11ea014100a58051402920043046683a6c11a600a300c5806cc03c60a2103648197411ae01830468835ec191600ef045a80104085a018f07ae81c04032e08d505ea800ac1dce0125058380e9c19020971004c80a3c061e02f901794065e11a208d304648222c0c1a05ed02ea8293c12ce0717061181b6c0dba08dd00cac09040359018f843d8232410ea0869044582254186a08d907b183dfa02cb094b04a782254128a08ab0445821a410ea08c900068264c087208eb0433821cc118e088907b4823941cfe0d01067f801a410f6003b0016826dc186a0949045082484124a091d048d8245c1dde08b505a6800140146018b00f18063c0306018700b2803bc11ea014100a580514085a08cd074d8234c144206c9032e823441916004100ca80fc4077605790527817540df205ed02f38183407ba08d904e881434160e05a5042482d02032b094f046b8252c128a08ab0464821d410d2088b044a830d4129208a10777822d410f6091d048d8235417aa002b009283204015f00af004f4063e10ce0869043a821cc119208c704448222c1ed208e5073f8340419fe0895061a83bbc116a0b4d00c58264c08720eed046a80c4c02ea00ef02178159a02cb091b048e8253c007608670434821d410e608c904638222411160f690472839fc1a02000d067f801a412960945045582254186a0949045083bbc116a0b4d0134806cc031600a3043d800141326002d04908249403060187047a805040296014500a4823341d3608d3051081b240cba0c8b00b2813641eba06ca80b2c252c129e089504a482284124a09450455810e401de042d0016826dc0082091d0468800ec11ae0f9d0464821d410d2088b061a83bbc116a08c70444821cc10ce0921048882364160e027f01308314404820243046a8237407e20fbb0745814b41d4206e3036d812f4035e0a4f024c829b4032e0969004f836cc168d00ef8464821d410d2088b044a830d40ef6044b020082362001b094f0034821ec0076002d04db821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867049082444124a091d048d823a4131a042b072e80d2c01de0a25046880574027e077b02258236408020f6300c580114004a08bf077780034116a0397058c8237414aa0c94809fc10f4086e033a8077c253c00d2087b04a48228412960895021580d2c10ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d04c6800ec005a0945045582444123a091b0077810f4086e018f045f804fc11a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x889044583da411ca0e7f0680821a412960895061a825241142094504558219c12420911049282474123608e904c6810ac1cba0aa50227811ec08ee043d021b804fc117e08f900228030404d2032b077080984063e08dd012280c34038d006380168253c001a08cb051483cbc145e08d7051182344007609bb0464821d410d2088b04a582254186a) (ReplayFast.packedGroup 0 0x2e611ae0875043982324118e))))
def a11 : List (Nat × Nat) := [(6,0x1fa0f00600124082031), (49,0x3f41e00c004c8104070031), (52,0x1e00b905481c0082039), (72,0x3a00e407003501a40cc0640240108050022), (87,0x2680b705a01dc07803801b80d4048014), (92,0x1fa0f80780380170098046021410007903801a00b004f02080e0062019), (115,0xf005682a414a098038016009a04901c0080018008), (119,0x3c01600a605201c00d2028), (146,0x15a0114086027812408e00a), (159,0xf005782a414e09804301c00b004601c008001c008), (164,0xf807002000f206803081600aa050026810406a020), (178,0x70035010007403081600aa0500268110040014), (180,0x7c038010007903401840b0055026810406a031), (186,0xe006a02000f206102c01540a004d02480d4040014), (199,0xa403e01e00c806002d81600a604c01c00a004902300e0050008), (202,0x14e06701fc0dc061028013c08c00e), (203,0xff07e83e01e80f007003701800b005782b414c0a504702000f802e), (204,0x179078038010007002c015c09e020), (206,0x70035810007603081600ae0500278118040016)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b072e8113c086e08bf03d88253c1296089504a2822ac1192087504348222c186a092504a4822840856044f021b822fc087a086704398231c11120f690472839fc1a0208e9072e82684005a05910717826340d6a000d046d82364074a06bb00678018c0076031d019680cc40b2606ab049082444123a091b060480f0c078e08d3045a803d41832009b0083802a411ba0d3505a1805dc189208d6801dc00b4129e094b044a81ad411b206ab035d8232410ea08690445830d4129208a1010280854007608d30604821ea005b094f04a5822540d6a08d900068236c1192087504348222c186a09490450800b40076042b04d080874116a00f500d7408761f8608d7031c8362411a60209043d827e41b7101af84a78252c112a094504558232410ea08690445830d4124a09490450800b40076042b0227810dc117e09a1035a823641f8608d7031c828bc087a086704398231c11120f690472839fc1a0208e9072e82634001a08db003180e94019e06ab035d82444123601af0604827e411a60e7b01048234415fa0419001b826540032059d0702834d41a760d2f019280f0c03c7009b005583062035f094f0464821d410d2088b04a582254186a094904508268411b2042b07e18235c0c720a2f0433821cc118e088907b4823941cfe0d01047483974131a00cf0488824741236087b0334807f4004a08d3046a8153c1c7203d506ca81674009208d10702834ca0077094b04a7825141156094904508003411b60895035a8236400c603a5006781aec10ea087304648231c1112088b07b4823941cfe0d010434830d410ce0925048e8246c13260cff021c80154089e0b150469810bc116a0631007a800ec01320139005180cb418320ddf0192823541c6a0dad045f821ec01660048801dc232410ea08690445830d4000a0017043d810641b5a09f9046a807cc11ad002d84a58253c128a08ab04a482284001a08db044a81ad411b2006301d28033c0d760875043982324118e0889044583da411ca0e7f0680821a4186a08670492824741236031d019580cb4067a002d001d806bc13260cff021c8113c162a042f045a82d3401ea09f9031b8026403bf000500eac005c083101af85178252c129e0895035a8236c11b203a5035d8033c128a08ab04a48228400c6031d019e80cd4065e036d035581ac410ea087304648231c1112088b07b4823941cfe0d010434830d410ce0921049282474122e08e904c6810ac13420e5d022782b1c087a04370074823e402da08bf046a83b840c2208dd02ce80d5c0a9e055502a58234c1e5e022f00cf80a7c1c42046f007d8115408f6047701ad8293c032f075d005cc1c740f1500638464821d410d2088b044a830d405be02dd045a8234c08520b15021c839dc1325003b84a782344145e000d046d82364074a00cf04a482284128a08ab04a5822541192088b043a821a4123a091b0195800ec131607bf00318264c11d60d8d01f980a5403be08d48031c0cac135a0875043982324118e0889044583da411ca0e7f0680821a4112a0c35043382494123a091b047482634085609a1072e8113c1d6a0ac7033d821ea00770875043982324118e0889044583da411ca0e7f0680821a4112a0c350433824940ada056b04c9833f408560ac70227400b6129e000d046d8252c112a06b5046c80e94019e06ab03588232410ea08690445830d4129208a104a28248412220925048e8246c11ae07b901308097c175e0e8701168233411a60a2904d2815240b7a05b705318293c005a08d1001d82374047608d5030583652007708ab0468826b4112a06b5046c8232410ea08690445830d417e20249036f822fc0b92056b02c48264c14b60dfa8016c253c11a6091d046b8248404c2094504558314403c60245046a823740c1605d5038e817b414d601928006c253c129208a104a2822ac1296089504648222c10ea08690492800341196002d0067801a411b206b50365400b6005a094f00068232c14520f2f05178235c144608d1001d826dc1192087504348222c12960895061a8252411420945045582484124a091d048d8018c10f600b900cb806bc018201cd01348075411b204d90271822fc116a01e3046e8087411aa0bd5011c800ac02460b810469818b4180a0715005b810f416460fbb022a83a3a043b08d9046e81e5c10f608d704648222c0c320c3d03888234c0e9e0b81010f8002c0dfe070501228071403260f5b02b782c3203c70921048e80e7c1dad01d580d7809a40266002d001d8253c001a08cb0031802e4032e0a290797828bc11ae0a230468826ec10d2087504398219c1a060cc307b482394129208a104a2822ac1296089504648222c118e0889049082494123a0b0701308097c1f7e0c510120809140486021f01148235411ba08d303aa806c409b204e303a181ccc117e08b500c983eac0ea60cdf066b8334419ce01b387cf8313419d60ccb0663833ca03630c3507c08264c08560f91013e406be005a003b04a78003411960063005c8065c10f60875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c124a091d048d80184008a07bb046a83e0413260cfd0215800941b69019784a7821ec14520f2f051182344145e09bb0464821d410d2088b04a582254186a094904508251411560921049282474123606b5035d81ac40d56058d02228161411b20aa5058381154149e019700308010c008a08d500d7809d40eb209930717812d407aa08d280d7c235411ae0261012f80904048a021f046e8234c0353071d07094065e11b208d7013480cac04c2025f062880c7c048a021f046a81c841c2608d2805cc253c00c6087b00168003411960a290797828bc11ae0a230468800ec137609b70464821d410d2088b04a582254186a094904508251411560921049282474123606cb035a81aec0d620585046c82c1c01720993021c837b4089e0b150627822d4008a026901958098404be0baf07c78090417720197046e402e6129e08d90583802e410f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59302ca800ec063a032b019680cf4035e0993067f810e41b1a044f058a80fcc052a042f045a822fc11aa00f5074c8094c0072009904fc83b6403a901af84a58253c112a06b500068236c11b203a5035d8033c128a08ab04a48228400c6003b018e80cac10ea087304648231c1112088b07b4823941cfe0d010434830d410ce0925048e8246c11d2) (ReplayFast.packedGroup 0 0x16c00b40b16))))
def a12 : List (Nat × Nat) := [(6,0xfd0780300082031), (22,0xad00f807803a41920c206002e01600af05682a4144092045022010007d03c81d00e006802801040700310140080014008), (49,0x1e00c905c02bc15a07d03c81d40e0028), (92,0x7f83e81e60ee06f035c17c07e), (203,0x7f83cc1dc0de06b82f80fc07b), (212,0x7f83cc1bc0d706a832418c056), (216,0x3e01d00d706a83241840c005c82c015e0ad05482881300920460228070028), (217,0x64a2d295f41740a201d008803c01c), (234,0xd805c028013208801a806002a005), (239,0x6c02e014009904400d402a005), (241,0x14009a030016808003b81d008203c01c00dc06a014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75b05388275c0c0a03bd02c1838ba0053094f04a5825241142000d046d822540d6a06bb046c8033c074a002d0221800e400020339046a811140d5606b1043a821cc119208c704448222c1ed208e5073f8340410d20c3504a2822ac10ce09110492824741236063100148235c145e033504c9833f413420c0902a7838e407aa027d06c4821ec079e08b5010a803d41baa059d0395815cc06f20453022a8293c12d205d501cb838ac13e209d70331810cc1e660601002481efc09660d33064a81e1412f60065018c80c52072f09b304d4837f206f30c8f02398144c14320a17050a81244091e09b305308293c12d205d503788177c06eb069b019dc1a8c0d1e07be819cc23641192087504348222c112a0c3500fe8377c10f602df0244822d2066b092504a782524114208c9043a821a41116094b044a830d4128a08ab001c800a411ae0a2f04d38392c0d6a08d900168082c0d6206bb05748015411d6063102228110c019e06ab00068236c1b5a057106cd813ec1b160f2f019a826e41b8209d70229814040671033587978253c001a08db04a482284128a08ab04648222c10ea0869049280cec066a04a101b8c38841859033b84a7822fc129208a104a2822ac124a0fbb023981244142a01af8084814da005306b5046c81aac0d7608c9043a821a411160c350014400060072094f04a5822540d6a08d9035581aec1192087504348222c186a0949045082514115601af0469800040053021100f9821ec11aa0c0906d68264a0003094f00d78234c129608950016811141192087504348222c186a09490450800a41cee094f04a582254005a00290270821ec0656091b035a82364128a08ab0464821d410d2088b061a8252411420eef045f83dc411aa0039010a8235c145e01af0469818c40662044502218003411b603a5006781aac0d6208730463822241ed208e5073f8340410ce0d0304928247413260cff04758269c0ae20d9b0725836341b1603f507978012400120001067580bec183200fb019a80ce6091a0471053080cde053e06d0819ac114c08aa09d7052780cbe0bb2064d0187c1bf40bd102fb84a78231c11920f6904728336c19b20cd30674825241142094504558222c1112092500828040402120cef06c8812420053094f046b828bc007201af0469818c40662094b044a800b40886000d046d81ad411b203a500678232410ea08690445830d4129208a104a2822ac124a08b5007a830640052099304d38392c041608bf027d80414020e010904fc8237409220c1702298275c051f06670146c19340d45020b86ce8135c11aa01fd043d400a60662094f00068236c12960895035a82364074a00cf045a803d4183202df00d78234c065a032b001c800b4088a0443035581ac40d760875043982324118e0889044583da411ca0e7f0680821a4186a094904508251411560867049282474123608e904d0830240a9e0e3901ea8397404fa087b07b380f3c0092009b0297807f4004a0029046a8082c0a260473022a8293c0e3e0237824c812f204170453024b8123c097a0a61038f8293a035f033d01b680cc40072094b04a782254005a044502218003411b606b5046c80e94019e08c9043a821a411160c3504a482284128a08ab04928247400aa0201010580824039601eb01198264c10f608d50517827e4091204d7045a822fc01ea0c190083823740cda06a3011880d64035e08cd02a581b341ecd01af84d080a320073094b04a782254005a044502218003411b606b5046c80e94019e06ab035d821d410e608c904638222411160f690472839fc1a020869061a8219c1a06094904508251411560925001c823a413420e5d00d783024091204d7046983abc116a08bf06c1803d40662032b019680cf41f560c1900828041c11ba02230119828bc13f2063704e2839ec135208d1011b80a3c05f30037005480bce083e029381e38026a051f063705178219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba08b5045f80cac0446033d019680db4131a0c3504888246c051e099501e38026c014e0d3500ae805b40b39028f84fc8232410ea08690445830d4124a08a104d0828bc138a0637046d82484123a0c39058f83cbc1ec2022f01ab80d640d46028d814f8388413c20f40811bc0cf419860921048e8088404ce023707348333411c60cf5067780a3400260e61067540a360672091d048b808a4077a0d3f0675408ce1dee08d68114c26841c5e0c3902aa836ec1e5d0223848e8246c0016021d80128012a035f094f0433821a410ea087304648231c1112088b07b4823941cfe0d01047483974129208a104d08252c112a06b5046c80e94019e06bb061a825141156091d048d821ec035e08b5077783624117e08d3001282f8c1b6101af84a7821ec12960895035a82364074a00cf035d8232410ea08690445830d4129208a1048e8246c1b0a0c99046980cac1c72003b81ea8010a0073094b04a782254005a044300068236c0d6a08d901d28033c0d5606b1035d821d410e608c904638222411160f690472839fc1a020869061a825241142094504558219c12420925048e8246c13260cff001c821ec007608bf0777822d4169a00638195832620077087b04558269c11b208c904458380411aa057106c680a5404d2032b063d8361c1b62030d046e8234c1f760357022a8384c149d003984a7825141156088b0434821d41192099304d38219c10e608c7044483da411ca0e7f0680833fc1296089500168110c001a08db035a82364074a00cf035d8336c19b20cd30674830d41a060949045082494123a091706d6802b4091204d7046a80c7c116a08bf019880cf401ea0fab060c80414020e0109011f82374092208d102298314419c60a2f04fc8392c199a0b3f060b8238c1e5e0cf50677833ac00220233069f400b6129e000d046d8252c112a06b5046c80e94019e06bb043a821cc119208c704448222c1ed208e5073f8340410d20c3504a482284128a08ab043382484124a091d048d8018c0059) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b503ec822fc1cf609c5007a837fc061a07ed03ee8203411ba0805033681fdc0d46023103fa801940f9e04730237827840a2609d5050a82864142e065f03ef8123c101207d502a5830e40d9a05b502d681b8c0fc6059d020280f1c0ffa07eb03f481ffc0ae607c503e181f940f81006584d4826840d5606b1061a8114c08aa0481023e8293c0f16) (ReplayFast.packedGroup 1 0x2ac1fbc11a607f3002a808140402020900e58264c0fce07f9046b81f1c10f60803019282684145e0489026b827e40fae))))
def a13 : List (Nat × Nat) := [(0,0x5e41e00e90648300082031), (20,0x3c01d20d50648300082031), (22,0x3c01d20c906002e0082031), (28,0x3c01d20c90600160082031), (29,0x2300d504c025410a05801c0080032008), (42,0x8003f81f80f807a03ac1c00dc06b83581a80d306902f00fc07c03c01d20d806b83501920c206002e41600af05682a414c0a4051024811408804001f40f207003401640ac04101c00b8058028), (49,0x11907c02000fa079034016006a019), (215,0x7f030017e0ba05b0278082037), (261,0x1e00c905c82dc15e0a904381e40e0059), (270,0x11802c00e006e02000c8050010007), (273,0x11802c015407003701a80c4032007), (276,0x5501a80c905682a414809404402140fa07402c0154062014), (281,0xb003c01c007d03c81c00aa031), (283,0x7b03cc17c0b7053025806c033), (326,0x7083781b60d806a8340140060), (327,0x7f83841b60d806a8340140060), (329,0x2680b404c825410a07401e00e006a032), (377,0x2680d805a028013209604402140e803c01c00d4064018), (380,0x9a03601680a004c822010a07401f80f007003701a806002e007), (381,0x5a7078029813c08e02080fc06e031), (391,0x7983701b00d506902d4128054), (407,0xf3070836c1b00d706a82d4128054), (411,0x7e03c01da0ea07203300fa04d), (412,0x17807c03c015a0a604001f40e006802c815c070028), (413,0x8083f01f00f007083701b00d00600280100060), (440,0x7e03c01c80cc05e02c015a0a404601f409a02c), (442,0x3f01f00f007083701b00d00600280100060), (459,0x7083601ae0d506802e815e09c049023c114060)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db0469805b4116a00f504a582254124a0869043a8222c11920945045582524114200010365805fc02a200650014801a4186a08c70444821cc10ce0921048e8246c122e08d901d280aac1f2201c1045f828bc145208d7011983cbc04420b59013980da404f6033d00b480d640392001307d58306406b6032304b580a5c1312010504b080ce612e60c268155c22d41ebe042b0217808be002a0d2907b640706124a06cb061a8112c1f220439027d8264c13420e2b04f98103c191e03350717405b60052094f04a582254124a0869043a8222c11920945045582524114200010365801a4001a08db04398231c11120f690472839fc1a020c35043382444123a091b021483bbc09c204e30225822fc10f608d907c0810f419fa013f0012815cc008a00c1013483b84046608dd0517805b41315017f816e80bb411b201598271822d202a3091b048e824941222094b04a7825141156094904508003411b60001044a821a410ea088b046481b2c00d2002900328056411a608730463822241ed208e5073f83404186a086700bf8070413760a29079780a7c029e0151067f83d7c1c5e0e2106218277401f604a102894070600ca002904a78252c112a09250434821d4111608c904a2822ac129208a1000081b2c00d2000d046d830d41222091d048d808bc116a00f500e0836b4132609a1071581554055501c1845a8234c10ea087304648231c1112088b07b4823941cfe0d010434830d410ce0925048e8246c10f6000b002182dac039a08f50217833fc1c56022904ec80f6a02b308d30464821d410d2088b044a830d402b2022100e08233411ae0a2904d282ccc0a9a06110725808bc13f20f9301ed815c41c5e099280bfc00a4129e094b044a8249410d20875044582324128a08ab04a482284000206cb00348003411b608730463822241ed208e5073f83404186a08670490824741236017f04dd828bc145208d7079780e9c04be014f00a88307c04d20cff0717822d407a604e103c0405fe0052094f04a582254124a0869043a8222c11920945045582524114200010365801a4001a08db061a82444123a091b0117822d401ea017f046c813c40f760619043d8028c1f26057302b8804fc00160ef5004c405fe129e094b044a8249410d20875044582324128a08ab04a4822840d960069046d80e9402fe03588117c21a410ea088b0464822540d960c3502148138409c6044b07c08264c027e055502b9805de02ee059a80bfc21d410e608c904638222411160f690472839fc1a020869061a8219c06be036901b681eec0466031d0308805fc06e60fc5067f401960052094f04a582254124a0869043a8222c11920945045582524114200010365801a4001a08db061a82444123a091b04d9826dc135e09ad04d3823441326042b022583e4409060485023c822fc18f2046f007d8019411a6016d0270813c40c3608b5046c80bb4074a0339019a838bc003203790117805fc027a0d83046680db4076706cd01ac408be045e06cd00e240de611b6023101108235c06cf06a3034d819b40f7d01c580e280d9c06b1022f84908245c1e5e022f014f80d96038a01d380e98067a066b0921048b8155406690339846d82484122e059707e280cd60a960f2f011780c66053e017d80cf80d9406b1016d8433821a410ea087304648231c1112088b07b4823941cfe0d01067e82444123a091b043d804fc004a015d00b6801141ed60269030c81844046608d88032c219c10d20875043982324118e0889044583da411ca0e7f0680833f413260c3503058153c1c92059700ae804fa0053094f04a582254124a0869043a8222c11920945045582524114200010365801a4186a002904d38019413260479001cc10ac089500298464821d410d2088b044a830d4007208d30014801561b5a0ee504c9400a600aa0039046981874124a0869043a8222c119208950365821cc118e088907b4823941cfe0d01061a8219c123a091b048b821ec063208d7019a805f4042a08d90271822d40052059f02a78264c19fe043906c680014089603f502178368a005309250434821d4111608c9044a81b2c09c608b5026c80154007208d3030e830d40ae2056904c982344085609a1071c8112c087a0028819ac2324111608750434831141eea0f6a818cc1d04041e0f6a802ac00e411a609250434821d4111608c9044a81b2c186a091d048d8245c13760a2f046b80154036204d9045f8072c131a042b020480c56087a044a80e5c21a410ea088b0464822540d9604e3045a821ec10e608c7044483da411ca0e7f0680830d410ce0993067f810e4000a044b02178055200ab089504648222c10ea086906d683a0c132500398492821a410ea088b0464822540d96003905178235c04020203046c813c410f50039830e822541192088b043a821a40072099306d6815c410f6020707b5400e6124a061d002a8235c10d20875044582324112a06cb04398231c11120f690472839fc1a020c35043382474123608e904c6810ac13420e2b072e8112c1f22003904fc810f4117e08b5043d8081c00160025060583dac00920f210468401960c3a094f04a582254124a0869043a8222c11920945045582524114200010365801a4001a08db061a82484122e09b704d7826b4134e08d104c9810ac08960f910239811bc087a04830242803ec007208b50014838bc18760c3902aa8234c1e5e02ed014f80154045e019f046b80d9406b203a501c880ea411b20ecb046e4015603fe0fd6801cc232410ea08690445830d409c204e306c4821ec005b08d901048234a005308bf0433821a410ea087304648231c1112088b07b4823941cfe0d01067e8264c186a091d048d826540b2e059f0014813c410f60f210012831b2005308d9013e8081411a5000184a78003411b6080b0464821d410d2088b04a582254186a09490450825141156080103e881f4c0f9a092503f081ad40d760807046c81fec019e03a503ed8203c005a0443022281f2c0f920039000080ce40fe208d500148187400a9) (ReplayFast.packedGroup 2 0xc7305148039c1e5d0065802a81b2c186a01b107c08268413250055861a801520027006500148253c129608950492821a410ea088b046482514115609490450800040d96006900068236c186a08d300bf8054402da08b5007a8004c09e207bb043d8028c039a000b004c839bc085e022102258235c08720a2f07258264c07b602288009c253c001a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15d04684054610d20875044582324112a00550305821cc118e088907b4823941cfe0d01061a8219c124a091d048d8245c13260cff021c815c40896042f02b3815441f26) (ReplayFast.packedGroup 0 0x16d84c6810ac0a9e0e5d0225804fc0ae6059f06398288c02d3))))
def a14 : List (Nat × Nat) := [(0,0x1e00e90648300082031), (9,0x3c01ae0d40648300082031), (20,0x3c01ae0c90600164082031), (22,0x1f00f006a01c00b2019), (28,0x7402c015a0a9053022010a028), (42,0x35c1aa0c906102bc15a0a9051026412408a), (50,0x7c03a01ae0d506483081800b005782b41520a20490228070028), (168,0x1e00e806b83541920af05682100e005801c00d4062028), (172,0x1f20f005c82a40e0034), (180,0x1e00ce038012408e007), (182,0x2b403c01d00d806b83541920b005782b4152098045022010a07002c00e00500200070028010004), (187,0x7403401920c6062022008e045), (190,0x7e033010007d03a01b00b8050026811007800c), (191,0x3c01720a903e81d40e0055), (226,0x7e035010007d03a01b00b805802a8110078014), (229,0xf907803a01600af056826011c08403801840b20380140080018008), (233,0xaa83300d805c028013408800c), (279,0x5a02100f205502200f00700350120030010005), (394,0x7402c015e0a90520220050027), (396,0x7e03b419808003e81d00b8050026811007800c), (410,0x3f01da0c9062821410007d03a0154078031), (412,0x7703901a80d206402d010807402200f007002400a), (434,0x6a03300e806c02e01600aa050026811002800c), (435,0x7e03e01e00e106e03601ae0d00600280100060), (444,0x7e03e01e00d806b83401800a004001c00ba055), (473,0x2f80fc076833415a08003e81d00b803c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88907b4823941cfe0d01067f80004000e08d30465824841222019100c5806dc04ea0c190030808fc020e010903198234411ba049d00ad800a40dc601ad03ce827e404720e910327805041e5d01cb84a58253c112a0451035482524114209250464821d410d2088b061a8251411560993021c81dec085a09a700068236c000200070469822fc039603a501d380e44075208d7046e8189c0e260c95036b81d340dea0a4e80e5c253c117e094b044a811440d5200010445821a410ea08c904c9805fc001a08db04a482284124a0c3504a2822ac0872077b0214822d401ea042f02168269c10ce08730463822241ed208e5073f8340419fe08cb049082474123601cb01f9804cc0146018b060c83ab40a5e009f024e8124408aa0a4f07a681264098501cb84a7822fc1296089502288003411b609490450824941192087504348222c186a09450455810e40ef60429045a803d4085a09a704758000411960921048d80eec02c60f5d00c8830640a5e049d0248812fc08aa0f4c80bfc253c129208a104a582254124a08c9043a821a411160c3504a2822ac0872077b0214822d4134e08eb046582484123a091b0093801a4018600db0365822fc10f603e501dd82c4402c608d7076883d7411a20275012480984029f023b046e4001e129e08cb043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce092500f48001c019e0069046c81b2c0d72014f04c9833fc0872044f058a810bc05ee08b480a7c253c000e00cf046c8252c112a09250434821d4111608c904a2822ac129208a1003481b2c0d7208cb00f4821cc118e088907b4823941cfe0d01061a8219c11d2098d0215803a4060a0e5c8003c253c119601e9043a821cc119208c704448222c1ed208e5073f83404129208a104a2822ac1296089504348219c12220925048e8246c000e08e904c68397402c200e9021e810dc027e08bf02a983c240aea08d901d283bca01d3094f0433821a410ea087304648231c1112088b07b4823941cfe0d01047483974129208a104a58225408560c35049281dec11b203a502824001e129e08cb00f4821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867048d8245c13260cff021c80514000e0489045a803d4002a02ed001e80196085e0ee2801ec253c116a00f504658232410ea086904458252c112a0c350492803bc0ef60eff046c8004e074a0dde8003c253c119608670434821d410e608c904638222411160f690472839fc1a020cff00a28252c112a094504558264c087201e904a48228412420925048d8245c10f6006100038062c1a3e01810217803ba0003094f00068236c10ea087304648231c1112088b07b4823941cfe0d0104348252c112a0c3504a482284128a08ab04338249412360917000081b2c00d20013046a800f411a6017f00328264c19fe09a7021c8112c0852042f045a803d4002a00990051834a4029e01450466828a41666037300f78105400c1006584a78252c112a09250434821d4111608c904a2822ac129208a103658234c02fe0069061a810ac1342044b07c8822fc00ca08d901d2807ac06120323019580cf401d2006100b7c08cc02db0f19046840196129e08670434821d410e608c904638222411160f690472839fc1a0208e9072e8252c124a0895061a825241142042b07c8822fc006a094504558112c087a098d03658234c02fe0069048882474123604f10271821ec116a000b07a2807b4039a02690699801940452016f00b0826540b35003d84a78004c11aa094b044a8249410d20875044582324128a08ab04a482284000206cb0034821cc118e088907b4823941cfe0d01061a8219c1222091d048d800f411d2098d0215826840a9e0e3901ea8397408960f910724809f4087a08bf043d818b4006a004906998054602de01610639400f6129e0013046a8252c112a09250434821d4111608c904a2822ac129208a1000081b2c00d2000d046d821cc118e088907b4823941cfe0d01061a8219c123a091b048b8264c19fe09a7021c8112c085208b5007a805440c62003d0099805b411b203a50105807cc183208bf027d8235c02120a2f04fc80726092201c1822e8271202db08950464821d410d2088b061a8264c0872044b0214822d4085e09a70433821cc118e088907b4823941cfe0d01067f81b2c09e2087b00e58001403f208d7051781192007b094f04a482284129608950492800041192087504348222c186a09450455810e408960429045a8004c11aa06cb0034824741236016d0278821ec007a01b180028012202db094f04a482284129608950492800041192087504348222c186a09450455810e40896042904d38004c11aa06cb00348003411b60921048882474123608d901d28082c03e601e1045f813ec11ae0a2f02e0827e407d20fbb02488123403ba0e4480a8c253c001a08db04a482284129608950492800041192087504348222c186a094504558264c0872044b0214822d401ea042f04d38219c10e608c7044483da411ca0e7f0680833fc002608d50365801a41242091d048d8054411b203a5016f805b4169a04d70056822fc06460331019e8306400ca010902488170404a5016d846c822d40146032b004c80c8c000a00ad043d40546129e094904508252c112a09250464821d410d2088b061a8251411560993021c8112c085208b5007a810bc134e086704398231c11120f690472839fc1a020cff0365801a4123a091b048b813c40f76062d043d8159c01460269000281544013202ed0177801941f260fb702b58233411a2002907258194407ba05e48014c253c123a00288032c253c123a0a23051782344005308d701d3831420027094f04a582254124a0869043a8222c11920945045582524114200010365801a41222091d048d800a40026006500b68138c02a208b480b6c21a410ea088b04648225400aa060b04398231c11120f690472839fc1a020c350433823a402d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x88907b4823941cfe0d01067f8001c11a608cb049082474123601b700c08060c0626014b00a083ec402b608cd01dd82344134a0b3f011f836ac18320a4f0099809cc00c20633075a8100c1e0a0f17046b406de129e000d046d825241142094b044a824941192087504348222c186a094504558264c0872077b0214822d401ea09a70433821cc118e) (ReplayFast.packedGroup 0 0x6de118e))))
def a15 : List (Nat × Nat) := [(0,0xf00648300082031), (3,0x3c019007d02b8154082031), (9,0x17807c01f40f2074034015c082038), (20,0x16007803800fa05802b813c082031), (30,0x1e00c805a029814807d03a01600ae04101c00c4028005), (50,0x1680ad054829410807402200f007003500a0030010005), (116,0xf0064029810a07d02c015c082031), (167,0x1fc0f003801840be057), (168,0x3a01b00c9062015c08e007), (182,0xf007082c015e09904602200e004e), (183,0x16007802c015e09904602200fa079038015409c031), (191,0x1f20f0064021c0d005802b8104072031), (216,0x11804c00e006a02000c8058010005), (219,0x1f20f007303901900c206002c015e0ad0548298144092047022811008704202000fa07003401600ae04101e00e006e0310170048014006), (224,0x6802c015a0ab052828011c088), (228,0x34017c0b005782b414c0a5050023811002e), (229,0x3e41e00e906002100d005802b810406c031)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94b044a82444087a013f0770807de02ce015d00b0405c601d208d080b7c253c10ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d04a4822841296089502158263411b203a500678251411560911049282474123602dd001a80cac063a03230077810dc027e08bf00b3805740602016184688053611ba00e9851280532006b094f043d8232410ea086904458252c112a0c3504a482284128a08ab048e8246c1afa0045045a800941dde08be8014c253c10ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d04a4822841342094b044a810ac131a000d046d82364074a00cf000382354000208cb061a825141156091104928246c005208d3016e800d401de0f3b021e810dc09c208bf045a803d402c2019101b180ccc04ea0c190191808cc016609f9030a834f401d2015d075a8234202c3094f00068236c12960895046c8232410ea08690445830d4000208cb0492825241142042b04a2822ac019e03a504d08219c10e608c7044483da411ca0e7f0680823a41cba00290469800d41e7604e1045a803d401de0437045f80a0404fe02dd0003823541242016f019180bf402c208d701198088404e6036901378307c06b60c1904be802ac00a70d5500298027202c3094f046c8033c001a08db01d2800a411a602dd04a482514115608c9043a821a41116094b044a830d400020007046a82284085609a10433821cc118e088907b4823941cfe0d01047483974124a003500778232c1e7604e1045a803d402de0323021b822fc087a098d04888246c13f2061500b0826b401d208d101b080574183200b306984058613f208cb0490824941236016080b7c2364119608db0490824941236036d019e808cc13f206150074805861d6a09c50468828ac02ba0f2f009ec04f4030d00e9846d8236405ba08a104db811e406f2046f01ac80a7c1c610035846c80b7411960921049280c740666033d0629805ba0053094f04a4822841296089502158003411b608d901d28033c000208cb0464821d410d2088b061a82484124a091b0781800a401de048900c0822d406660a788014c252c129e089504a482284134208c9043a821a411160c3501e2838bc0aae0f2f02ae8001c11aa060f07818219c10e608c7044483da411ca0e7f0680823a41cba042b00068236c11b203a50067800041196094504558248412220925048e8246c122e043d021b810ec117e0029047c8057411a209ad075a8235c0f72022705d7809dc04e2019f077080a7c11ba046f034181b7c08aa04770774400a610ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d04c68232c030e0275069e80094006e041f04fc82ebc11ad000784a7800041196000d046d821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867049082444124a091d048d8001c11a600290474826341cba016100b882364019e01f70074810f4086e013f045f83c0c006a01fb869e8061a02e308cb0433821a410ea087304648231c1112088b07b4823941cfe0d0104748397402c20895021582634186a077b03b9810f4117e0035069e805c40ee20f0300c3405c61192087504348222c186a01f900f8807ec10f608d701e2813c400c309f9020c400a6129e00010465821d410e608c904638222411160f690472839fc1a02086904a582254186a09490450825141156086704928264c19fe09a7021c800a403f2017100fb807c403f6087b046c8235c09120575027881dec13f208b5021781064002e073500a082334007b0a2b059f400a61296094f044a825141156088b0434821d411920993021c8269c10ce08730463822241ed208e5073f8340419fe000104658003411b60c3504a48228412420925048d800a411b200cf01d280184091208b5007a80b7c007a042f010580a2c0d9604d7045f80c2406460331019680ccc18320099011f823cc1b0208d08105c24841bbe0333075683bfa007b094f046c8252c112a094904508232410ea08690445830d4128a08ab04c9810e400c20489045a80b7c074a00cf0433821cc118e088907b4823941cfe0d01067f8232c124209250077800f41bbe00d1819983ab200c3094f046c80e94019e094b044a825141156088b0434821d411920993021c8219c10e608c7044483da411ca0e7f0680833fc11960c3504a48228412420925048e8246c10f6006100518062c04d2032b00f78113c089600ef06f883d8c062608dd07d88056c131600d080f7c10a4085e08b5007a807a605be017f8002802620053094b04a782254128a08ab0445821a410ea08c904c9810e4134e086704398231c11120f690472839fc1a020cff00068236c0002000704698232c186a0949045082494123a091b048b81dec0852042d0217822d401ea017f02ba81ae410f606cb006d800140f7604d900738159c16d601330134822fc029602ef016f807841832023f00838042411a208dd024e800a40dae062703ce83a3c0e9d01e184a782524114208cd04d28252c112a09450455810e4134e092501d380e4411ae08dd0328828ac1f7601b7822f816da02ff094f00068236c129208a104a582254124a08c9043a821a411160c3504a2822ac1326043903bd810a4116a00f502178269c11d6086704398231c11120f690472839fc1a020cff00008001c11a608cb0490824741236091700bf806dc0d9604f103dd8136410f600e700998028c031608bf0002800ac119a009900c180c4c167e02ef016f83ec402b603bb04688278c047e03fb060c817ec0c1a01dd81d481d3a036f094b04a782254129208a104928232410ea08690445830d4128a08ab04c9810e40ef6042d04d38003411b6000100038234c0d52045100db80e94074e039101d48235c11ba062707dd81154149e0e8f00e5c1bd40e9901b780e58252c129e089503548000411160869043a823241326017f00068236c129208a10492830d4128a08ab021c81dec085208b5007a810b4134e08eb0433821cc036d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x889044583da411ca0e7f0680823a41cba0025002280cac0316000d046d800041196016f046982524114209a104a582254085603a5061a825141156092104928082c089e00ef00c781ca41b0e016700b04082e019e094f043d82474123608670434821d410e608c904638222411160f690472839fc1a0208e9072e80094008a00c104c6825141156) (ReplayFast.packedGroup 0 0x58610f6091d048d8219c10d20875043982324118e))))
def a16 : List (Nat × Nat) := [(3,0xf0060015c082031), (20,0x7c03c01800990428160082031), (26,0x11807802600b005502080e0062007), (30,0x38419a0ad054828011c088), (41,0x13405a02900e807203501980c804201e00e006a03201600a0044004), (48,0x3841b00b804c8250110018), (104,0xbc83200d0058028012402a005), (116,0x1fe0e1067831815e04e), (158,0x14806401600aa050026812408c008), (166,0x78038419e0c605781f80e004e), (176,0x1f00f0070830016c09804281e40e005802080e006e031), (184,0x3fc1e00e106302bc0e004e), (191,0x13405a01d007803801a8090032005), (219,0xdc06803341880ad055829411804c), (229,0x8003e41ec0f306c0354170078), (238,0xf907b03d01d00d804081f40f0041), (240,0x1e00d5062029410e08103e8130082031), (244,0x2680b403e81e407803801a8090032005), (247,0x9a03c015a0a905281f40f207002080e0032005), (251,0x78038415e07e038012408e007), (253,0x6402180b0050024811808802600b0038010007)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb507428235a028b061f04a58253c112a04f10492821a410ea088b046482514115609490450815d4186a042b03b9822fc0ef6043d0433821cc118e088907b4823941cfe0d01047483974131a08cb04888246c074e039101d48235c11ba09f9033681a7402c205a301e6404fe129e092504a582254128a08ab0464821d410d2088b061a80024129208a1021581dcc117e077b0433821cc118e088907b4823941cfe0d01047483974131a0007046a800041196000d046d82444123a091b043d804fc004a00450099809a400520c1901d380e4403ee08d68014c253c128a08ab00ae82344135a016704908247402460107046e80d5c02c206df046b81724175e024a8008c253c11aa08cb04a2822ac1242091d00838042411ba001101ab81a0c04ea06e48008c237411aa08cb04648222c0f1a0193036f81b5c11a20a4f00ae829c40afa06048004c253c000e08d500008232c001a08db043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d410ce0d0304a482284128a08ab049082494123a091b046c8033c074a002904c9833fc11d609a7021c80024031200ef0145810a4085e06cb045a803d405be010101f38135c077608bf07d88069c028a0015000b823cc002208d307958061c13e609ef00c8833ac05f60c1880a2c253c000e08d50445821a410ea08c900148264c1296089504a2822ac08720c3504758269c1236091d046c8033c10ce08730463822241ed208e5073f8340419fe00010465800240312094904508249401de042902178003411b608b5007a80b7c020203e701dd815dc11a20fb10209815e4051606cb026b822fc085a03a504908245c01320139005180cb404de0d29060c80c8c028a0271008380424061a08d3046b8098411ba049d0122808ae0dae060100f7c1754149d01a784a78252c112a09250434821d4111608c904a2822ac129208a100008232c11b20009014581b2c1236091d00678219c10e608c7044483da411ca0e7f0680800a419fe018904c9810e401de042902178003411b608b5007a80b7c020204d7045f80e9403de0005009c8028c065a004b060c802ce016603228080c22d410f600ab800282daa0013094b04a782254128a08ab0445821a410ea08c900148264c087209a70433821cc118e088907b4823941cfe0d01067f8003411b608d901d28033c000e08d500008232c186a0949045082484123a091b00048235c041a00ab043d80694063a0efb045a83bbc117e010100c88062c04ea0045012f80d4c0935010184a78252411420945045582494129608950445821a410ea08c900148264c087209a7048d82484001a08db00008001c11aa08d9006780e9411960009046b808340156087b0433821cc118e088907b4823941cfe0d01067f80694186a0efb045a83bbc117e0d87046e83eec08ae0c7b0183810a408960e93018e80b4c05b6091d00c183bac02660269013083efc04be022b01a980d1c069e0c190082804040212023f06138127411a202b100d38352a034b0921048e8246c033f032b01998063e1d5a00428055c23ac11b208cb0464821d410d2088b044a830d407ce048901dd822d41f6202df05ee8060a0013094b04a782254128a08ab0445821a410ea08c900148264c087209a704758219c10e608c7044483da411ca0e7f0680833fc001a08db046c80e94019e0007046a8000411960c3504a48228412420925048d8063c04720191019980634001203e7024480eec116a0467007a80b7c1baa04d7060c822fc013b00ab004e8026e11e2009a8004c246c123a092504a782524114208c9043a821a41116094b044a830d4000208cb046c8033c10ce08730463822241ed208e5073f8340400520cff04a2822ac132609a704908003411b6000701d2810e4031e023900c5809c4031a01a501998064411d608d5048b821ec042a0db1064c807bc052a0045018e8010c11a608b5022580eec05c20009030483bbc16ba08bf05298126c0bca035301a881944033e0f2e8138c23cc028208cd04d2828ac138a09f9043d808540085023984658060c030a021500a0821ec119a022984fc8085e134a0205851582712031f08ab04d3823ac11b208d50465821d410e608c904638222411160f690472839fc1a020869043382484124a091d048d83ec41dda03bb06cd822fc07ce087b010a80a541de2018b06d880c7419320c7b06c38060411a602e1045a80c3411ba014b03048379c0cda0fbb03028114c1c75002984a78003411b608d901d28033c000e08d500008232c10ea087304648231c1112088b07b4823941cfe0d0104348252c112a0c3504a482284128a08ab043382484123608e9072e800a4042e0205010680854031208d3046b821ec1e0609f9056782b2c117e08b5007a8063c06620333060c80614020e01f680c7c253c11b2000d046d8000411960029010a821ec129608950464821d410d2088b061a8085c040a08d301068235c13f20acb045a80b7c01ea0007046a82b3c117e03c5020f80fb4129208a107818062410ce08730463822241ed208e5073f8340411d20e5d04c680e94019e09450455824841222091b0192837fc11ba016100c2806441a7a00b180588306202c3016700ae805c20053094f0433821a410ea087304648231c1112088b07b4823941cfe0d01047483974129208a104a5822540856000d046d82364074a00cf00008232c186a0945045582484124a091d048d800a410f6018f045f8009402c20045046b809a40656023305d78234c119a0c57045a813ec04170f3b064c4063e10f608670434821d410e608c904638222411160f690472839fc1a0208e9072e82254085608d90465830d4086e0eef07c8803bc116a0c99019580ccc008a08f907b140586129e0029043d8219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba094904508252c112a042b00068236c11b203a50067830d4128a08ab04928247412360025002280cac02c204370777803bc02df0c99045a40586129e08d90067800a402c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d700c4809d40052025f069e80884004a003704698069e078a041a80c4c219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba08cb04908246c1eba0c5301e682344135a06df07e64061e10ce0869043a821cc119208c704448222c1ed208e5073f8340411d20e5d04d08232c186a019101398314c030208d10781826b411a6) (ReplayFast.packedGroup 0 0x8c3064020e08dd0388800440f3a))))
def a17 : List (Nat × Nat) := [(4,0xf80780300082031), (8,0xa003e41e00e907303901b00d706403001700af05682a4132088043021410007d03801a00b0056028012408203c01c00dc0620260100038010007), (77,0x13405a01d007803801a80c804a005), (78,0x2680b403b81d007e03c01c00dc06a005), (85,0x5a02600e805801e00e006a0240100064010005), (88,0x14006002000ee04101e00e006e027), (89,0x2f00f804001e40e805801f80e006e017), (128,0x7802d013007403801600780380120080010005), (159,0xf0060026010a05802080f0070031), (162,0x3e41e00d7064026410a08103e8160082031), (176,0x7f83c01c20af038012408e007), (183,0x5e01f00f005a02000fa07903801a00b0019), (195,0x14107803201600af05682a413208504001f40e006802c0140040008), (199,0x14808c032013006802c01400920380100064010005), (207,0xbc832013006802c01400920380100064010005), (210,0x2f20c804c01a00b004901c00c4032005), (211,0x6c035417009904b022010a018), (247,0x7503981c80d706a834c1840a2), (258,0x38419a0b00500238118088), (261,0x2f00f805c02c01520a404402000fa07902c012406a019), (267,0x38419a0b0056828011c088), (276,0x38419a0b0056826411c088), (277,0x1fe0f607783981c80de06c035c1aa0c2057828812c056)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8730463822241ed208e5073f8340411d20e5d04d08263411aa06210465800dc013e0575027881b2c0d5e010904698055c03fe00a7046b8057402d90109821e8219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba08a104d0810ac131a08cb061a82494078a0f0307178155c1e5e00a700b38057411a209ad04688236c11420875043483ad411ae060704e0802a408de0c43023d803ee1d4e0c928054c0a7c0da20e09036c81732014f092104888246c1dbd009f84a7824941296089504a2822ac1192087504348222c186a09490450810ac0ee608bf0433821cc118e088907b4823941cfe0d01047483974006e077b021d810f41342098d046a8188411960911048e8246c10f603fd01078081c135209eb04f48235c11a60e890468805741a660d3702be801241eca060501ea817541c5e055d052781154091600358530811ba002b000904a78001c11aa00110310800041196000d046d821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867049082494123a091b048b8264c19fe09a7021c81dec0852042f045a803d4002a08d3001a8005c013e014b00a082334134a00a701f880f9c117e015500848235c092206510515806da014f094f04a482284119a09a504a58225411aa06210445821a410ea08c904c98219c10e608c7044483da411ca0e7f0680833fc124a0c3504a2822ac0872077b0214822d4002e08d30217810b4134e08eb048e8246c122e03bb02bc8029c02aa08d70328828ac0b7a0e4b002080f741e0a0a4e8053c253c11aa06210464821d410d2088b04a582254186a0949045082514115609250278803ec020e0109046e812440e220adf02298324c167e060705158235a002f08c9043a821a411160c3500028005c10f604f101884027e112a08c9043a821a411160c3504c9810e40ef60429045a810bc134e08eb0433821cc118e088907b4823941cfe0d01067f8232c1a560d1f06948029c013e03bb07d8806140aea06b9043d801240d9600a9026c822fa002b091b048b8055c002a0087817683b8a006b094f00068236c129208a104a582254124a08c9043a821a411160c3500048251411560993021c81dec085208b5007a810b4134e08eb0433821cc118e088907b4823941cfe0d01067f8001c11aa00110310800041196092104888247412360917001a83064026601b5005380eec010e057907d8815dc0e22070f00908234411ba0a4f00a58050408aa0041046681234134a06bf02dd80adc145601ad01208235a014f03e701fa806c410f500878139806d403220139044a8232410ea08690445830d411560993021c81dec085a09a704758219c10e608c7044483da411ca0e7f0680833fc11aa062104658236c0776057907d8815dc11a20087046e8029c0c0205d5052781154091a0a61015b806b4048208d700908052c028208cd04d28194402470a2b02db40486032208950464821d410d2088b061a8264c0872077b0214822d4085e086704398231c11120f690472839fc1a020cff04658346c030a000502ba821ea014f08dd02bb823441f620579044a8232410ea08690445830d41156043903bd810a4116a042f02168269c119608db012b817d4035a02b7024e8123413da0453022a83aa40a6e0a4f026c825a40dea06cb037881ae409320185004cc23cc013d0087846a81884115608c90445821d410d20fbb056f8114c08aa0a4f02ea81bd40c02066d034581a2411ae026304eb807fc041e022d043d80f040bd1003584a58253c112a09450455810e4134e09490450821d410d2092501d380e44075208d7046e819b418d2071107dd8064c1472065502298275c125609f101f7810320023000904a78001c11aa000104658003411b608c9043a821a41116094b044a830d4129208a104a2822ac12420925048d800d40022009904c9823ac134e043903bd810a4116a02df017680bbc11a6060d0043815d409e203e701dd83ec403060191013a8029c1832039101d482fb411b900a784a58253c112a09250434821d4111608c904a2822ac129208a1036581aa4087208d50053803ee117e07190073c14bc097d00a780918253c11aa060d04a582254129208a104928232410ea08690445830d4128a08ab021c81dec085a0921048e8041c021208dd024e81c4406ae022a8043c0024129e0007046a8003411b60035004c825241142094b044a824941192087504348222c186a09450455800441326043903bd810a4116a02ed04698183405de02d9016f810bc085a086704398231c11120f690472839fc1a020cff00008232c123a091b048b821ec01ce056705a6800140296013300518030403160269004f80784183200fb036581364117e0087008380424015200a7046e812741eca06db036b81d3c149e077d0760403ee129e08d503068252c112a09490450824941192087504348222c186a09450455810e40ef6042d04d3823ac1242091d048d81aa41eba0fb1077680eec117e03f5008380424014e0f65046e8127406ae06d700f781812006b094f043a821cc119208c704448222c1ed208e5073f8340410d2094b044a830d4129208a104a2822ac10ce09250090803d401f608b5021483bbc09c6077b045f81b2c087a0439021d81abc13260cfd04d0811cc08aa0a4f037b81294095203d101e18125411a6087b001a804fe004a01018060802fa0133000904a78001c11aa00010465821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867049082494123a091b00088264c19fe08eb04d3810e40ef604290217822d402020575027880f9c0c3e03bb07d88060c031a00990014c0014002e041a8008c0024129e0007046a800041196000d046d821d410e608c904638222411160f690472839fc1a02086904a582254186a094904508251411560867049082444124a091d048d823a4131a042b072e81dec0ee6043d021d822fc027e057502788187c0d9606af00a28061c0021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d104d6819ac144a05c900548055e08f6046e80aac2254119601450469824941192087504348222c186a08a1021581dec0aea04f101e281b2c083606af001f80422028b08c9043a821a411160c350103807fc10f608d70090c13c41621009f84a7824941296089504a2822ac1192087504348222c186a09490450810ac0ee608bf03bd810f410ce) (ReplayFast.packedGroup 0 0x29e0abe0f2f00538059c02ba))))
def a18 : List (Nat × Nat) := [(8,0x1e00c002c0104070031), (10,0x1e00c00420104070031), (11,0x1f20f006c035c15208703800d402a005), (20,0x6c02e013209604400d402a005), (26,0x7783ac1600ad055029011802c), (67,0xb404201f40aa04401e00e006a02400a0030010005), (76,0x13405a011407803801a80c8048005), (79,0x3f01f20f0064025c10a05902b0104070031), (83,0x1f80f007203841ae0d5066032018a0b005782b414e0a4046021810a07d03801a0092031016009802c007), (115,0x7b02e016e0af053025807e036), (125,0x3b81a00cf06302e8142099049023811404e), (128,0x8c82d807c03801b80c804c016), (132,0x1f80f007203601aa0c805c02bc1520a704c82140e006802c80c4058016), (144,0x3e41c20a904c8258110018), (145,0x3b01c20dc066831011804c), (159,0x11905b00f80700370190098032007), (162,0x7c83c015209603801640aa049), (170,0x1f80f907803601900af04c825810a07002c80c4058028), (171,0xef07602c015e0ad053829011802c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa35039c81cc410da08630501827fc13fa0b01026080f8407120b6904eb80f4e13be04ac81c4c2a0416ce07310501827fc160204c3039f8190416be09f9051781a74079e0739035982d8c0d6e09fd0291814940a4e0a1505b283594176e04ad015280ef41752084101e480dec1696038900f58099a079f0b5f05178267409ee03cf007180f46160a06b5055740f3e09ee00dd05a282d7c13f2086d04318280c13fe0b31075e835ac0f6a0a8d007583a5c16020419051a839ac079b03bf05b74037601ba00df054582cc204cf026705af828bc13f2086d043182674077a0329016e80b941ace0b45056882dd40f4e0503074b82da40d3a0e5b032c819d4078f0b7d057281672037f099d019880b3404e60395018e808ec037e092304fc80982063b0a0304ff80c7c063a02ff018180c0405ca0b67058082d1407d604cd0260406fe072a099d019880b34047601bf0133c136c09ca0b0105a28076e06020e5480dfc0e5410da086304ce80cc404e601e501de80ca405ba02e506b382d14172e0bbd05ba82cc4077e0503049d8099c04c2085d00df81e9c10620a2f035282c4413d60d6304eb8198c03b60b66811dc0e540476024105b382d840ad20a23060581ad40d660745058282d8c129a02bf018280a9c136a0f7881e2c256c12b20b63057f81acc174103c3847f8267403020d5e81e0c2554043e0c0681dec0bfc060203bb854082d9a05830c8306ee82eac1325012f86b282d8c0772039b01bd80e0c129e012f048f8255c12b60c8505a482d7c1bba00dd0098804b401ea0e1506b3404be1aca0b6301dc80e6c06f6038701c18253c058202bf064183774132600dd0142835ac025d02c1807882cbc14160b6306b280b04077302a301dc82d8205830b6306b280dec070e02c1015f82a141906099281dcc0a94054e0ab505b28264c135a0a1d050f81732076f0b3104a7819ac0cda0b6106b280ec61e8e0107018080ea605460c6a80a3c2d2c15fe014702b040e9e165e046f0236810d401ee0b44814ec0a74074b06cd05a440e8e0ce60bf105af40de61202093d04bf82e3a06db06e1036980afa059f02c5016780d8e192e004481afc12941c8e04f881adc18940c6a0b4b06ee80a141b8d0353832c82bea06a30347063940aa60dc20aa90131c0aa40b9102038343819ac16be095b01308098c04060227811380d3e1f1a0b4881a5c2d8c1d2a05c902e780a9c133e02c104c98255c12b60b49044380d1e0b5206a28199c254c16a5022d85a5808b4044e0b490556815241b3d032d8320818641511032b858080c440c820b850190c26741815031185808317c1605030d8510826bc060f09ab05f282f3205fb02bf06d380bf2060b0bab070580afc1b4e0b61017ec0a9c15660b648161c2eac058602a5015180bbe17320b608176c37740f52074b06b380bbc01fb00fd065240066168a0019017d8271c05d902fb84e3817841e91022585a280064138e0225010f80bb6191a0b4904c98267c139a0c8b02f180f62022b0115003ac01d40105011b84528229c139e09cb04ee8151416560535008d822c205c30927049f82b0205b70421020c82724096e09e904cb835a405b303ff01fc40b4e14ce0458815bc2d141df20b028107c13a4041d02b1851383cb205570447014b82264085208a2814bc1124088e0439014b80a7e08520431059740a5e11660865043781b2c1135028b84818261412c60e1c8140c1ea41e3900c7843c8031c1179022380638088a04ff08c101d58230a025301290003409f6085a0b5a8138c230c0e4a0727045d80326019203208137c229c184208ba812bc237c048b03a30470408fe115a023981d1822ba045708b701d1822e2041f04eb026e8139c116e0c03043e4081e125a0e5e80ffc1b4c144e0c1a80fbc0edc076208d880f7c06d411220941044740786018e0c0280dbc22a41282089e80dac251c1286089880c6c2274128208a48006c00341126018b84a682302030f0179044982314128606d50453405e61296094500b6c225c02c706d504484057e1e9e087680aac2484122e06c506534052e11c203a704624050603fe07828093c156402860f2e806dc15fc0187016300af8233a00d306c30012c28b40dd500118438822141ea1000784a782524128a094b04928219c10e608890463821a410ea088b04648225411560f690450830d411ca0e7f068080034000208cb0003823540012001100938033c00d206cb035c8009413260cff021c81dec162a042f045a8030c01b608bf043d83bb407ca071905858187c1c1e041b025f8005c137209c104f9814b40a460735071381ef41926014b00a081d340ba608cd02ef81804006f0a3d02de400961296094f044a8249410d20875044582324128a08ab04a48228400d206cb035781ae4024e08cb046d821cc118e088907b4823941cfe0d01061a8219c1242091d048d823a4085609a1072e81dec0ee6034b045f821ec0186061f045a80f0c1c5e041b020c800dc13f208d700128030411a60f03062b806041e5e0109813a82eba01830921048e8246c028e00a781108027e038601808012c232c0212001580ff8234a0023000904a78001c11aa000104658003411b60875043982324118e0889044583da411ca0e7f0680821a412960895061a825241142094504558219c12220925048e8246c00220621000a823a4131a042b04d0839740ef60773021e810ec117e009f00a28234c02aa087b01078009411ae00c1002480f541c5e055d02ab8029c1e5e06b900bc81b2c1a5e0d37027183d94116a00f500b68061c0afa05fd0336823740313039106334061e135a0e890335828940bfa06010725817140ba60c8f04eb80a7c08a60c2d00c2c28540915016d846a822841192088b0468826b40cd60a2503008392c0baa0c8f052781b6402cf0a6302e540306129e08bf046a82444123600c1069983d9402ce015d02fe802a60cd608d08053c219c10d20875043982324118e0889044583da411ca0e7f0680823a41cba08a104d082634119608db04928155c014d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8150035801b412b601cd041b82d141062093901008220410d60861047683a1c04c20d6705cb82dd4177a0b31040d8142c0796012b043f8012c059a004f049a823dc057a02bf003d832a4121a008100d583542039b0831049c803ac0266026907438359c01470b9705ba8206c17490073849c8267407a208fb0415820a4041200eb03208205c0016004b00398028c039a026901628097c0756021e812fc0b9416c60a31057783ac415ca054d05ab8359c0d820b34810fc20c4127208fb040a8082401d6088104358218411da0bab04a6820dc12b60ae30035832441d0e025f015e830dc057e005106b38087c1aba02a1041a82d241a9a0ad5055d408c60e7e0b5f05178190413f2069b039c8280c13fa099d013382d2c046209e101e94099e07920ad1040b810620463099d035b81acc16c6073905af81904079e073f0517827e40d36069d051a80eb4071203d901e88253410da086301188275c1c2e066f033c827ac16c20b6706b282c4403d60eb9041480cfc04cd023185b180eb416be09f904a68274c04620bb704218205c16220b85072b819b416c20d65015180ef4020e0b1b075c408c616c603ad027e82a0c0a06050106b3821fc046202dd014d80d6406c2036b06bf80f6e123e0df881ecc0eb410da086304fe820f41032084b056883714176e0b1105a580efc150603eb01f0812ec13ae0b670550839040a0201eb06b3821fc05ba029b01eac2fa406510389839f8190416be09f9051781a740d36) (ReplayFast.packedGroup 1 0xff0bf506fc80a641662012d05a4801fc1575007b80758028a009f0bab047d8253401d6))))
def a19 : List (Nat × Nat) := [(3,0x780300082031), (6,0xfd0780300150031), (8,0x1c00a20420180084004), (10,0x1e00d403801840b2049), (12,0x7602d014409504302100aa04c), (18,0x4001e20ec0740334160070), (27,0x6f83701b60d0066831011804c), (39,0xb004a01f20b8051826410c08404001e40e206102a80d0052019), (52,0x4001e20e806682c015a070), (57,0xf906482e014609904302100f206102a80d4032016), (58,0x12e05700f807603001780b404c00e), (61,0xa003f41f20b8051826410007903080d0052019), (63,0x5c02800f0077028c10c08404001f40e206f03681a00c205001c00c004e020), (79,0x70032010006803081700b00500248110040008), (83,0xe006402000fa06803081600aa0500248110040008), (84,0x1e00e106f835c0e004e), (96,0x3801900c504001f40d006102c0154092031), (97,0xd6067031c092047), (99,0xc305b0260072035), (100,0x17807c01e40ec074034016006e035), (109,0x3981ac0ce064031c184049), (110,0x5c028c13208604201e4072035), (126,0x17c07e02000fa074030813406a02d), (132,0xa4838010007d030816009a020), (138,0x12e05700ec06e03001780b404c00e), (141,0xb805b02c015c0a004e825408002e), (147,0xd5062812408a031), (148,0x780204082031), (151,0x7f03e01e00d806802a4132092045021810807602f010407c035), (160,0xe006402000d006102a8134092031), (163,0x3901a80c8062830810c084), (165,0x1fc0fc06002040fc061), (170,0xa603c41da0ad02e0134088031), (175,0x1a80b4057026005c015), (177,0x1fe0f107782a005c028), (179,0x7703b41d60de068033c11c04e), (182,0x1e20ef05401f805c028), (188,0x1e20ef05401f8082031), (194,0x7702f41760b005782a811c02e), (195,0x1e20ef06002a00fc031), (196,0xa003000fe07d02080f0070037), (197,0xf00600100062029), (198,0xb605702b006c031), (218,0x5702b0062029), (219,0xce05702b009c031), (223,0xa083601920a304c821810807f03c81a00c205802a8140090038), (237,0x2f008003f81e40d005802a80e006e035), (240,0x8c02600c205501b80d4032008), (247,0x5702b0150031), (251,0x10107c03c0102061), (255,0x3fc1fa0f106782c015a070), (257,0x16006f835c19e0c9062821810808003e81c4040019), (259,0x3a815c0ab051022807602f), (263,0x8c03041720a903c01840aa008), (271,0x1700b004a01f20b8051826410c08404001e40e206102a80d4052019), (273,0x8c01600aa03701a80c4032007), (274,0xec05a028812a08604201840ba055), (275,0x64831410c08403e81840ba054), (277,0x1f80f805a02040c2034), (278,0x3e41d00d806b834019209704a021810807d03081740a8048), (280,0x7c83a41920b805a828c13208604201e40c0041), (284,0x1f80ae04081e40c202e), (285,0x5c01f20d8064828c11008604201fc0f2068030817c0a0048), (287,0x1f80f805702040c202e), (290,0x1fc0fc04081f80f2061), (299,0x1fc0fc07c02040fc061), (303,0x15409a03e41b00d406482d014608804302100f207003081600aa04801c00d4052014), (305,0xee06f034019e0c604701c40de02f), (311,0x30017e0ba05b02b813c040), (312,0x5e01fe0f807b835c1800740340160080035), (318,0x7883941700b005682a4110028), (319,0x1f00f006002040c2040), (320,0x7e83e41820be05c02c015a040), (325,0xca03d81c80cc064027012c084022), (331,0x1d00b805802bc1520a204400d0058028), (334,0x1da0ad04302100e206d), (335,0xb5054829410c02c), (340,0x1fe0de068033c18c0b005182380e206f), (341,0x1d00b805802a414408801a00b8058028), (344,0x4001e20e806782c015e070), (347,0x11805a026010c08403c81840aa008), (352,0xf806c02e012408a04302100e2069), (353,0x2e00f105c02c014608604202000fe07903881b00a0030), (359,0x17106402600ee06802c015c0a004901c0080032008), (361,0x3bc1740ae05602ac14408a), (364,0x6c82d813c09904b824810c016), (365,0xbf05c029c14009904a0220108018), (368,0x7203501980c8042019802800c004), (374,0xbe04041ec0e806c03081820b80430210100078030813406a02d), (375,0x3c41600a3043021009c02e), (381,0x1ba0b404a82100aa014), (382,0x170078033c1600a3043021010007f03881a00a0030), (386,0x17007802e01600a3043021010007f03c81c40a0030), (387,0x7e83b01a00cf066830417a092047823011404c), (390,0x1fa0ec06783341820bd049023c11404c), (392,0x2d813c09804b824810c084), (398,0x17807c028c13208604202000fe07903401600aa038), (400,0x3a01b00d70678324132048), (405,0x7c83a019e0c905b028c13c0970490218108048), (406,0x1f20d9064828c13c097), (409,0xb0038010007f030817009e020), (419,0xe106f03601a00cd0658314140060), (421,0x2e00f006f03601a00cf06303141840a0049023810c08404001fc0d8030), (423,0x1920c504302100a804c), (424,0x7403841bc0d806803341960c906302800c0048), (425,0x7f83f41c20de0680334140060), (429,0xbc03841b20c9061021810808003e81c4052019), (431,0x3e01e80c005e02d41500a404c0250070034), (433,0x29011806402600ee06802c015c0a004901c0080032008), (438,0x17007f83bc19e08003881a00a0030), (444,0xaa036810807402c015804800c004), (465,0x2c00ff06f833c10c08404001600a0020), (466,0x1da0ad04302100da04c), (467,0xec05802a8118086042010407a02c), (468,0x14107f02000fe076038817809e03e), (472,0xfe06002000fe079038817809e04101c00dc060020), (475,0xe106f835c18008604202000f207102f00e006e020), (476,0xd0054824811408604201fc0e206f), (477,0x7c82e014609904302100ac036), (478,0xf905c028c13208604201fc0f2077), (480,0x141070028c100079030815409a020), (481,0x52013208903401600a0044), (482,0x1f20d0051826410c08403f81840be051), (483,0x1b00d606a034019c0cc064828c110048), (486,0xda06082fc16e0b504c825412408a), (488,0x7c83241700a30440218108028), (490,0x7e02000fa07903b01d00d806802e0160078038), (493,0xb803c010007d03881a005a021)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb049d803c402620135056c83ce201e3099104c7803fc15ae00f1007c804ee172e0d66809bc1acc14620bfa809ac25141aca079b05b882e4c00ae00cb009a804b404e6053b0509821b410c60aa305fd8309414620a2d05af82bfc1692093b079c8241c165e0a9507698359c16ce013380f882eba025b0b93050982dfc17120aa30376404ae1b960b648089c03fc1522010f807880436150e0b448083c0804041a0b4b057f8012c15a1010384a98090406f60385053b403de057202a5015a82d8c16c20a13007ac289c0dd90005857f8256403020b7700a182d220007086d04358218c10c200030002833b41a0900bf86e282d1201130a0304ff82c040e3204c08037c2eac12b602a5053f80e14070e0cb1042f80afa0097099d01e88037c0016007b0320824ec009600f70087804b4176609f70428814f40a7600f5007882a74150a0ad706b382cbc1ac609a5054a82d2416c6095505d580af4059602d10163801bc15020b7105b38359403e60c4a8037c20ec01be0847002b802fc0112006e807bc24ec01be007b004b827dc020e010305d9803d401ee00f106b382cbc0f520c888083c280c13fe0b0105b88130c1aca072d008682ecc01ee00f102a382834165d009780968327c02060051809c835920097093b04ce80f4401be000b003d8190414060a0104ff827f416ca004b06b280144012e0107058082a0409860731008983274174a0b2f007b8281408e609af054d4044e109a0a07054d826dc135a00bb85be81662012f093b006f804b417660a07007b803c41536007384d782b5a00a3099d032080f440016004b06b282d94127600df003d821b410c60a4b05248044c025a0bb304fb820fc109a0a07028b814740a7600f5007881064153a0b0105c282b5c1ace0af5042782af4152a0a9f06378214c0ba606e90605815a40cfa004d83988181200970b65049d8037c00f6004b02998147c0259004b85b2824ec01be007b0025804b4176609f703cf8281c01ee05468025c04e416ca093b006f801ec177e0b6305d58256c00960c9d00788013413ee083f041d8281c08320af7040881b8c176a02c701648364c1791004b85df82d8c12b60bab008382d9401be007b04368218c140209ff059782a9c140a0d6707dd803d405be0bc104d9826bc13520ba5015e81064153a0ad7040981e7c108e036b04ee813fc1ec2035d04eb81c440ebe002b833f8064a0017007b04ce80f4401d60939000e8002c17fe083904a58208c009601390015802ec02060051002fc04ac193a00f505538359a00a30b6504ad820dc17560831049c8084411f608150075801ec1102086b0430823b4026a0191013980b34180e021f05718324400da0db7053b80af4057e082d05a582cbc00be0d4f0419804ea0097000b05ff8208c133a03d104a5801ec003a0831049c8084411f608150414803ac0c820a0304ff82074025a0133009a809cc059a0331005d82c041502052d058481c4c16ce0b6506b1801cc00960b4b0002801440d66079b05e981d4416920701002dc2ebc1acd0051803d8220410d60861047682d8c1756095b0036801ac15aa0c37002d80144012e0d790560402ee00f6099d01e88002c17fe094b049c8208c01d6012d0166809cc03220137009a820e4003a08310108823ec102a088104358218411da00bb05b182eac12b602bd010f82b8c1922006d06db83a8c180e0a77015f820cc16960b2f002f8353c16ca082d009dc2814175900bb84118252c11f608150075820dc146206b303cd8017417f60a0f0504821fc16ca00f1005bc013418b5002b803d8267407a2000b05ff8252c12720823007582d8c0356012d00f28068c027601370099820a414620641035981664104e079b0758820e4003a081705268291402720819001581d4405ea005d05fd83a340f260a0f03b1821fc1ace0ae70385401760daa0bdb002b82d920057021100758220410d60861047680c5c0e220b67001582f2c03b200b7005d8000c000a0235011e80174010b00850614404e6140609ff009c406ae17fe0a0304ff82efc103a0139858081c4c0985000b803d80074106209390108820a4133a03d100758280413fa0d6500d58252c1046023b05b1828c40d660ba100058098404e60c9f00958327416ca00f5007b82cbc14120a9306b34002e0c82082904ce808ec16c60eb10359806ac104603d104a58359400f6001d040b824e4042200eb0501827fc12a6095505b082d241816054907c682d9c0016007300158358c160204c50089804b4027201cf012f408ee0356082304ce80f4412960d6501de801ec003a09390108823ec102a00eb05d5820dc12b6027b0182826d40475027b84a580b34067e02c700958328c0651023b84ad820dc10460831049c80844105206410500827fc133a0da7011d80afc16ca0261041a8121c04cf027300e6c044c1e6d01ab86b280ef400f6001d01088267407a208fb040a803ac166209f700d582eac129a083704ad807341b4e03050104c281c16c901cd859880cfc058e0f1506488359c1ce60b2e80d5c2cc413ee0d650418820a40c82099d05b1828c40d660eb1050981ecc0b320ba1037681bac17220835060080dec070a0a7704a98255416c20b4902e1801fe0b6609c4803dc0ebc072a004f85ff83592003b0ad105a582d140422082904ce80f4401d606410501827f4009e0b63051881acc1d620ae502a6801ec1ace0221016e801fc04e60369013d82d5c003a0dc5025581cdc10360b9f05d28028e142606ea803dc2b440c82082904ce80f441696004f05b183ac415ca0a31035981664168a0a4b052482e5c0e0607a50360801ec16620751037583a3407060a09041a82d9401460b7d038881b9a01470c0b036982d9c1aca00818086829fa00ff0b630418824e404220221074382e8c12a603c5041782d841aca06d303cd82fec1d1a09b502d58172a009f0831049c8256c009e01350135801ec1d0e0d668027c256c106e094d05d5824e411f608150075801b4009e0273016880af4057e0835003d801fc1acd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14303d982e4c04d6092b048a8244c121e099104c7806441aca011906a280604048e0b5e80c8c2ffc15f20b8706b64060613ee099104c7828cc0ce20ebd01238207c009d015d80108050c0f660a130134824ac122a09130487821b410c6099104c780114151e021900fc82d7c18c20b6704fd828cc0ce20ec705df83512028702690495824541226090f04c88263c09da04ef026982c0c16020021002282a3c043201f905af8318416ce0a33033882e2c1a8a011906b2401661102086b0430823b41bed0027847e8242c1322098f00ae801641daa0d3905808009c15da04d3009ac022416cd00f984c88263c1aca079b050982fec145a0b49061282d7c171209bb009b82bfc16f60b9304a182dc4177e) (ReplayFast.packedGroup 1 0xe7c359417fe0af905df803c402620821002b80174025901ab849582454121e011900d1c09441a890181850982b340042))))
def a20 : List (Nat × Nat) := [(1,0x5be051827010c08401a806402a006), (2,0x2900c8062828c10c08403401840b0008), (5,0x1f20c905c028c13208604201e40c2019), (14,0x7c83241700a304c821810808003c8184068019), (19,0x2c20f9060828c09e04901780a4032007), (21,0x8003fc1f40f606d835c15e07e), (37,0x14007c83241700a304c8218108079030810406a030), (38,0xf907483781b00d706903180f2056), (39,0x1700a304302100fc040), (40,0x7c82f81700a304302100fc036), (44,0x5181fc0fa07b00f007000c004), (45,0x2c00fc0700218108080030816009a020), (46,0x4b81fe0f1077828c10c08401f00dc060029), (47,0x140060028c10c084040010407e03801b80d4060020), (55,0x1fc0f905c028c10007f03c81c40c205701f00c005e020), (57,0xbc058028c11e02c), (61,0x2e014608604202040f2061), (63,0x76834019a0c5058028011c088), (64,0x2fc0fe04001fc0f206e030815c08202f), (66,0x2d010806e035019808803c01c009002800c004), (68,0x7c835c1700a304b0218108036), (75,0x2800f906002f81700a3043021010004101c00c005e020), (81,0x4001e20ec0740340182070), (91,0xc0054020008203c01c00dc06a03001780b4052008), (93,0xe806c03581a00ce064828c110048), (95,0x3d01700a304a0218108034), (120,0x3e41820b0051823008203d), (122,0x4001e20ee074033c160070), (123,0x8003a018208604201fc0de02f), (124,0x3e41e20ee074030414607e038013c08202f), (129,0x3f81c008003f81e40ec06e030813c07c019), (131,0xa003e41700a304c82181080790308164082030), (134,0xf905c028c10c08402080f406802d), (135,0x7c82e0146086042010407a02d), (137,0x4001f20c105f02e01600a3043021008203d), (149,0x25c0ae04302100dc04f01f00dc060029), (150,0x9404001f20f1077030414608103800e0060026), (153,0x16007002000fa06102b8134092020), (154,0x7c82e014609604302100ac036), (155,0x8003e41e20ee06482c0146070), (156,0x7f83e417c0b80518218108036), (157,0x3e41820a304302100f8034), (161,0x16107c83c41820b9051812403e00d), (174,0xb083e41e20c1051826009203801b807c03200d), (192,0xb083e41e20d7060828c13204901b807c03200d), (200,0x25010007f83c41ae0c105c02a014609902480dc052008), (209,0x16104f01fc0ae03e010007c02c00e), (213,0x5840fe05701b807c02c00d), (230,0x14006002fc0fe0790308104070030), (231,0x14009704a02000f907883041700b0051826411808604201f807003701800a4040019), (260,0xc1058821810802e), (307,0x16106002fc0fe0790308104070030), (317,0x2e20c005402000f2076034016008203801a80a4040008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4b001882a3c15fe015b05b381c440f3e0279013b824ac1232090f0484821b410c60a0104ff81484020a0117049b82ffc16ca0af902698281c1f76048f05b18317c136609b704d8826b40dc60adf02a182d84035a0bcd02b98359c0b3a0e7905f582b9c17ad01ed8168809ac122e091304c88263c16c6028501d582fd419220079855f8359a00d702d101358245c1226099104c782d8c050a0bf500358359c00f20abe8066c13bc019a0bfe80adc2644131e0b03061f832ac0541003184c782644005e0d65013b809a412560919048a8244c121e088304368218c140209ff05af827ec0f46015b06ee80aec1d8a021505b082df416ce024d0018835140a420105008b82ffc16ca0af90276813bc140e0fbb05b182c0c008a054304db826c403f201ed070f81a6c15fe059d05a5821fc1cf20e6c815dc2644131e063b0309818f416060b6706b7838b4054304ef05ff4056e131e099100178359416be07a304fd809d4067a0269048c8244c014a006d06b580a840c2a0629031b818fc16ce0b4b057f80c2405120183062a8056c16920b610510819cc0c760c7b0151c0d4c1acd02a181348263c1322002f06b282d7c13f607a30052801b404d6092b048a8244c121e0ec505b08085416ce024d07d9835ac014a099104c782d7c0f4609fb04368218c140209ff029080414022e0bff05b282be409ce04df050383eec16c60b4502a1826dc050a0e1f014cc324410fd021584c88263c16be07a304fd824240cda0c0d034e82d8c13860a2b00d5c2d24120e0ac3008cc2f5c15ad006d84c88263c16be0915048982c0c0042004500fe8085404360b67057f819b418c9002f8168809a404e6092b048c8245c122a090f04c88263c0232006d05b1800bc1606002100d58351416ce0255012c8091c16c20b5f0512827ec01aa069d03da81ebc111a0d6705f5829ec186500d584c88263c1606091504898184c111a00d500ecc185c0089002f84c78264400da0b63008c809b4121e088304fb835ac005e0b5f014d8281c0532039d01c680e4c07360d6706ee813b4185e01d9043f828ac1ba5029b84c88263c1b7e0b64814cc2644131e0b5f06b5827dc16c602d1013982464122e091504848220c10da0863012080a1c050a0aff06ee828bc0c8204ed03da83b1c04c300cb0019c03c40261002f86b5827dc131e0991003682d8c023202d1049582464122e091504878220c048e039906a2800c40042002f001982d9c04020ddd027682fcc18620aff04de8097e050e0241817e808ee15720b608100c263c13220b63048c8245c1106086b07c580a1416c20da7010480bf201a70d6b030f8188c111a0301005283cfa00db0119019e824ac122a090f04c88263c00da088d018080294040209f706b58034c0476024701ca83514018a00310010800cc15fe0d5f05b38186c1539023b81008034c13ee006d044680294142601190135824ac122e091504898243c1106086d043182644131e0b5f03db828cc046a0d4500188008400660b67030a83184153a069b020e8198c1362099b06af8277c17060dda811ac2644131e0b5f01288096416ce0221830a81a720403006d044680294023202690495824541226090f04c88263c1606002106a28011404b20247010d8087a01a7006d04468029406020a13013580cf4122609090500827f41322098f06b58139c09be0b4500698080415fe02890648837640285020184c88263c16be0a3303db82d1413ee006d04468284c02320369049582454121e090904ce818dc138a0c61034d82ea41a8a0021001982c7c13be0a9f074882cec0cae0b4906b380e2c15ba02df056d80d6201a70d6b003682234014a030105098046404d60279019e824ac122a0913048782424140209fd04c88263c048e039506a2800c416ce00c5057f8357c0c3600d3010082d2c01ae0c9105558050e165e0aa506b34035e1322098f057f828c4142609190487824241ac20285060581664162e0b6102b982d24035a0e1b048382b4c15ae0af7029c82fea01a7099104c782bfc1462088d013c80cf41232090f018f80c8c1ac202df0605816641ace0b6102b9825dc1ef500c5814482f1a014b00d70546401b61426011901c280da412560915048782424110608810436821ac10c608610522823b41322098f05c981ecc00da04ef00628032c01a60b4505cb82ffc16060d6704fb82b4402ba053f05a58091c071e0c1302838142404420d45043f835a40062002f00528241c120a0bf305b380dec06fa0b4900a3830c413020ad301a0828b41d4a09b1055482e7c056602eb0560401b6023202690495824541226090f04c88263c00da0b0300108050c1a8a0045057f80964048e0643010fc318416bd006d808c809cc1256091504878060402ba02470036800841a89015d8276827dc0f660a1304368218c1322098f05af828cc016b063b0763401b613ee04ed050981ecc04e6011900c082e340a7e0acd00ae807941726026b01b4824ac122a0913048782644131e024706a2835a400620bf305b382bfc1862061f04df826c4083a020d06b382f7c00da0d6105d880a1c043206eb03a382d2415920be10570401b604d60385048b8244c1322098f0638801b416ca0aa9005a83042043309dd06b082ec4050e074700348128c0a21020d850981ecc0a7e09dd05c982e5c1eae0a95054f832440e020d6105d881d1a03cb027304c78264414260acd00ae835940232018103d982e4c04d6091305c48076416be039901c78359c172e0a9504838324416920d6107d04076613ee0b8d029f80464125609150487821b410c6099104c7818ec1d8e024701c7835141ace003106ba82f3416ce01cf833181a92030307b305098245c122a090904c88263c01e2013101cf80e4417120b5f074b8359c152a065906e9405760f660b930509809b404d60273048b824541226090904c88263c17fe0af905df803c402620d6d002b801740576012c80a1c050c0f660b930509809b404d60273048b824541212099104c78008402ba018105b3806ac039d) (ReplayFast.packedGroup 3 0x86122a091304c88263c160600210065c08440089001b80188263c1322002f06b2809a4122a091304418377401960b03000d80084019a021300224032e0062098f04c8800bc1aca0273048b8245412120d6b027682ffc019601050024804c4076a01e505b1401261322098f007882834021e087e800dc263c1322002f06b28220c1bba079f001880b4404d2092b048c8245c122a09130487821b41606015b00108033416ce0045054781c4415fe001b06a281a2c0486025d05b0815a40bfa0c5f0259812ec17fe0bd103a481e3416c6084501b64006e1322098f05818244c005e0d6500668245404d200210022801240036))
def a21 : List (Nat × Nat) := [(13,0x5841820a303c00dc03e00d), (16,0x11805182600f206101c00dc03e00d), (23,0x5841820a303f80dc03e00d), (24,0x5841820a303000dc03e00d), (25,0xa003e41820b0051823010004101f00e0060020), (36,0x3e41820b8051823008203d), (53,0xb083c01820a805182000f206101e80e005200d), (54,0x8c04001fe0a305002600f206001c00dc03e00d), (60,0x2e00c1051821810808003e01c40d002c), (82,0xc105181e4072037), (90,0x10007c83841a00c105c02c014009904902280c0040), (98,0x17807c02000f20760308124070029), (101,0x11804c01e40c2038010006402c008), (102,0x3fc1f20c105180e406e019), (105,0x17806c835c1820a304c81fc0e2037), (106,0x11807083641ae0a304c00dc02c00d), (107,0x5381e20d806b83541820a304401fc0f206902f012005200d), (140,0x7803301820b005182300d802c), (161,0x5802a814808c04302100f802c), (173,0x2300ff07c8304146098030815c06e008), (174,0x3e41e20c105182640c0040), (192,0x5001f20f1060828c13207f02080f807000d), (213,0x1e00cc06082c014608c04302100e200d), (231,0x8003841b80db06c035c1a00a0), (236,0x2300e106c835c130038010006402c008), (246,0x5841e00c1054028c0f206101c00d405200d), (256,0x2e00f0060828c10007f03c80a401a006), (262,0x4a01fa0f907883601820b8054028c1400950248100070008), (266,0x3fc1b00d7060828c0c000d), (268,0x8003f01f20f106c033417a0ba05c02c01460950348124078029), (271,0x3c41bc0d80608218108060), (272,0x8003841bc0d70680280132060), (282,0x100068028c14009903f81800be01f), (285,0x2e00f0067021810808003f81c40d0030), (288,0xb803c01600a3043021010007f03881a00a0030), (303,0x17007802c014608604202000fe0710280124060029), (304,0x14007c83041600a3046020008203e01b80c0052020), (332,0x12805602a014606801c00d4052008), (333,0x9702b814607f03880dc05200e), (337,0x1fe0e106f034019a0a004302100f8060), (349,0x2300ff07c83841b20c105180dc03e008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41d04df83af41d2e0a350035c277c16dd0047800d8263c1322088300078377400860b7106b282c0409a6027501c2809cc12560919048a8244c121e086d04318280c13fe024706a28007c1ad20b03004481304098a09f706b582d9c0e36051705f980dec16ca0aff015c80a94056a01f105b182d84142607b30513803dc1ac2072f00c181074153a0bef04d883a9c16de0045875d80efc030200d905a24010e131e099105b883594160204d304958292c14920a0104ff80444023e011d05b982d9413ee0a07024781504153607b304d6836bc16c5001f84c7826441602092b048a8243c00460d4505b380fdc0111000f84c78264400360b01019e809a4070a091504898220410d6086104768280c13fe006b05818038c001e021100d18011c09a604d502678131c008a0bbb002182c14126a0933000f812f411de072503958359406f6037d018f80c8c1f120981014180392008f092b000d801ac1226026900718003c03460047050982644131e0b03010882c04067a0385048a8243c1102086b0430823b4140609ff05b982e740a36051706b282d94048e0d4501fb8007c011204c1018180dec06fa02ad056980ad4056600e105fb80a0c00e200430191823bc01cb0987056040386131e099105b08289c14260275019e824641226086d043180c7c01d600e5007082bcc152e0b4505ca8042c15fe018304d88304c17de0ea68023c2644131e0b03058080b4412320b63002382dcc173a0bab028b807f61aca0da705b24011e1322098f026781324008e0b4480d1c2644131e0b7901d582d8a001f091301348006c00d600e304c88263c16060b010135824ac16be000f02698133c09920b0505a28068c16f20b6301d680e8405220d67072782cbc035b0a0d06de4068e131e0991058282d7c13f60279048c8243c121200470509828cc0f6e01a305fc80a1405120a99061282bfc0c22021506308395c0d360d65033882d8415a601ad02b9831cc0b620b4905728241c14fa0b2f027f82b5a0347098f04c882c1416be09fb013580cf41c9e0dcf059782b5c169604ff030482da2008f098f04c882c1405a2026b048c8245c16c60285015e8393c17d600788007c2644131e0b5f0489809a40036006b007182c0405a2092b048c82dcc049a0b9d028a8145c1aca0b6500d1824d404aa025905b082894001e0b6305d58369a001f099104c782d7c13f60b03019e809a4122a091304368218c0f6e0c61034f818240c22021b06ba82d2c15fe004500238359c001e00eb05c982ec403d702dd0526829141322098f03868375c017d01a384c78264400360b010035824ac16e6051705b28244c04d200e305ce835940a2a051b012682d7c13f60b03019e80e14122a090f04368218c140609ff06a280fdc011204c1018180dec057202a5015a82d8c16c20a13051981edc0cd60c25034f8395c1ac205f106ba8373402630b4b0076c0b741acd0023849582454121e002300d14038e1322098f0581824ac13fe09fd05b382a2403fa0e2d0075803b4160a0b6d05d3828440e62044c8035c263c1322001b05808246409a2006b010982d9c01c60aa1017f814641ac900e384c88263c00d60b5f01688006c160204d10126809740f6e0a3305098246404260d6b04fb80cf41212026d007182fe405120bfb057f8357c0c6e059904e28170c16f900e384c88263c00d60b5f01688006c160204d10126809740f6e0a3305098246404260b6706b5827dc067a027304958245c122a090904368218c0142069b07638038c05420b4b00f580c7c16e200f1003e804c20543099104c782d7c1d220a7d05a481454120e0547013bc13fc165d026d84c88263c16be07b705198284c160204d1012682d9c1ad609f704368218c050a00a107638038c10ae031f0192807ac10aa0b4b059082e6c1b920d668050c2644131e063b031f818a4174e0327018f82d2c080e00a10173802fa04bb099104c782d7c1ad609f7048c8245c12120883052282d8c050a02bd05f58359c157e07af06ae8241c16920a2b032c830541cea05b7031b8051a049b099104c782de416c6039301d68013a0427098f04c882c0409a20a0304ff82e7407d60ca106b2801f409820517018182d940426024385bc808f607260b628109c263c13220d6506b580b44070a01f305b1807e6050a0da680f9c263c13220d6505af8185413ee0a33063081edc046a066b00f6c0dec03cb02b505b0401ae131e0991000d82c0409a20d6b019e80e141256091504878280c13fe007b003583594048e007d06a28358c098a04c1028b80c0c16ca037b015a80a9416c20b63004182a0401be00f7008283584007f00e3001f4037e131e0991003d835ac0f5a053906b38042c01be0dc9016f8031417f20323057f8357c0c8a0c0a8085c2934148a099104c782f12020b098f04c880a9416c60a13015a82d84144e02b90181813441ad609f704368218c14960a45029f803dc0dde0d610564800fc01d600dd05a282e5418260e71033e81b3c0b4205cb063b826c401ff05f306c7400fe131e09910268801ec1ad600c5018f82bfc1abe0645001f8363a0107098f04c882c04140609ff02628145c16ca0d65026080c0c174e0ab10398803da00fb098f04c883594160204d104fb8280c13fe0111008f80474194204c305b280c0c15620e588035c263c1322001b05808134400f60d6b019e824ac122a090f0501827fc16e20b9d028c82ffc16120b6700718358c03e6023d055083514063e010b0018c0a14005f0af905b14006e05a2026d0134809cc12320917048482644131e002f06b2800c4003600a50010827dc1ad60105008b82ffc00f60bb3007f8015c16c6006b014282844057a007d056b4015e17fe00ff048b8243c12120a13057c832b415ae0057003bc01dc0105011786b58029404da026b048b8244c1322098f02738137c168a01ed050981e8415f2005d05c1831c415fe0d6101428043e146206ec8082c09a40062001b0052800841ad6098f04c8800bc1aca0105008b82ffc15f204e7026f807b41689) (ReplayFast.packedGroup 3 0x11e131e0b0306b5827dc16c6001b01238010c160204d305b8824ac1232091504878145c16ca02a5000f8358c09720d4703a482fe41b4d001f84c78264416c60b01048c8245c140609ff026082fcc0e360aff01bd80a1c1651001b84c88263c00e1000f844182644131e001b00078377416e20d65000f8011c00e30b7901cc82d8a003f001b04c7826441106000f06ee8010c16e20d6505808134c16be09fb03da801c4003e00230072c095401c30b6705b0803660c260e568038c263c1322088300078377416be07b504fd8006c00860b7106b282c0409a6092b048a8243c10da08630501827fc16060a81031d82d9c04a20d4506b4813141622))
def a22 : List (Nat × Nat) := [(7,0x161060828c03e00d), (13,0x1820a304081fc0c2036), (15,0x7f03e41e00b8051828012c08003f81b80bc03e01b00a403000d), (17,0x5840fe05701f007c03200d), (23,0x3fc1820a304302100e002e), (24,0xff060828c10c08403c81a405c029), (31,0x2f00f806b830416e0a304c81e40ec0680308104052017), (33,0x1f20c105180fc06c01f), (34,0x28010007c83c41b40c105c02c01460a004f0274132095049022810c08403f80f805200d), (35,0x4001f20f006c030417e0a304301fc0f006101b007c03000d), (43,0x9703fc1e20c105c028c14003e01e80dc05200d), (53,0x6e83681820bf05b825412408a), (59,0x25c0ae01f00f406002f016809801c00d), (62,0x7f030414609903c80fc06c01f), (65,0xfe06b03041700a304b01e40de036), (80,0xbc03841b20d605c028c13208003c81d80d0036), (108,0x4001f20e106b833c140060), (111,0x2f010107c03c41ae0cf06082fc1700a304c81e40ec061), (112,0x10007c838414008604201800ac04e), (113,0x11806b030414609803c80d803e008), (114,0x4001f20e1050021810807f030017c0ac01f), (118,0x1f808604201e40ea055), (127,0x7b835c18e0c105b8264110018), (130,0x17808003e01ee0d706082dc14609e04c81fc0f206f030810005e017), (133,0x1f80f805e02e0146034), (135,0x4001e20ee0740324160070), (139,0x5841fe0c105c828c13207903080f806e00d), (152,0x1f80d404302100f2075), (209,0x1820a304081e40c2036), (214,0x1fa0e106082dc15a040), (242,0x19c08604201fc0de02f), (245,0x2f00fc07c03501700a304a02000fa07903401600aa019), (246,0x5f81fc0ce043021010007f03b017807c02f), (249,0x17e07f03c41ae0c1051826410007603000f805e01f), (252,0x17007802000fe079038814005e029), (254,0x2e00fe07802b810c08404001c40d0050), (286,0x1e008604202040fe079), (289,0x60828c10c08404081fc0f2036), (294,0x1820b805182040f2036), (302,0x170078030414609904001e40c000d), (315,0x1820bd05d821810802c), (336,0x10006e83601aa0c105c02dc1600a305002780c000d)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x38c2454121e0a0304ff8130c098a071b06b18350406f602a5015382d94140e0af68023c2644008d
def a23 : List (Nat × Nat) := [(35,0x2000f907803601820bf05181fc0f006101b007c03000d), (56,0x3f81f20c105f02e016e0a304f026410c08404001fc0e205e01f00d803e00d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2032 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2032 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2032 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2032 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2032 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2032 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2032 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2032 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2032 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2032 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2032 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2032 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2032 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2032 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2032 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2032 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2032 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2032 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2032 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2032 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2032 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2032 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2032 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2032 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2032 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2032 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2032 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2032 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2032 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2032 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2032 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2032 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2032 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2032 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2032 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2032 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2032 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2032 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2032 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2032 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2032 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2032 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2032 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2032 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2032 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2032 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2032 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2032 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2032 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2032 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2032 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2032 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2032 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2032 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2032 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2032 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2032 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2032 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2032 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2032 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2032 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2032 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2032 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2032 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2032 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2032 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2032 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2032 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2032 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2032 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2032 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2032 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2032 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2032 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2032 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2032 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2032 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2032 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2032 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2032 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2032 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2032 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2032 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2032 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2032 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2032 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2032 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2032 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2032 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2032 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2032 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2032 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2032 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2032 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2032 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2032 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2032 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2032 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2032 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2032 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2032 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2032 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2032 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2032 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2032 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2032 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2032 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2032 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2032 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2032 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2032 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2032 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2032 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2032 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2032 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2032 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2032 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2032 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2032 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2032 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2032 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2032 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2032 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2032 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2032 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2032 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2032 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2032 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2032 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2032 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2032 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2032 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2032 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2032 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2032 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2032 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2032 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2032 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2032 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2032 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2032 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2032 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2032 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2032 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2032 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2032 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2032 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2032 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2032 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2032 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2032 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2032 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2032 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2032 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2032 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2032 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2032 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2032 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2032 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2032 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2032 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2032 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2032 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2032 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2032 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2032 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2032 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2032 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2032 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2032 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<2032 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<2032 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<2032 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<2032 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<2032 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<2032 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<2032 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<2032 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<2032 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<2032 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<2032 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 64, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<2032 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg182 : ∀ i : Fin 64, outRef (11648+i.val)%2≠0 → outRef (11648+i.val)/2<2032 ∧ newAt (outRef (11648+i.val)/2)=(11648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg183 : ∀ i : Fin 64, outRef (11712+i.val)%2≠0 → outRef (11712+i.val)/2<2032 ∧ newAt (outRef (11712+i.val)/2)=(11712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg184 : ∀ i : Fin 14, outRef (11776+i.val)%2≠0 → outRef (11776+i.val)/2<2032 ∧ newAt (outRef (11776+i.val)/2)=(11776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11790) : outRef i%2≠0 → outRef i/2<2032 ∧ newAt (outRef i/2)=i := by
  by_cases he0_92 : i<5888
  · by_cases he0_46 : i<2944
    · by_cases he0_23 : i<1472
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
        · by_cases he11_17 : i<1088
          · by_cases he11_14 : i<896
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
          · by_cases he17_20 : i<1280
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
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · by_cases he21_22 : i<1408
                · have h := routePg21 ⟨i-1344,by omega⟩
                  rw [show 1344+(i-1344)=i by omega] at h
                  exact h
                · have h := routePg22 ⟨i-1408,by omega⟩
                  rw [show 1408+(i-1408)=i by omega] at h
                  exact h
      · by_cases he23_34 : i<2176
        · by_cases he23_28 : i<1792
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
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
        · by_cases he34_40 : i<2560
          · by_cases he34_37 : i<2368
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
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
          · by_cases he40_43 : i<2752
            · by_cases he40_41 : i<2624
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
    · by_cases he46_69 : i<4416
      · by_cases he46_57 : i<3648
        · by_cases he46_51 : i<3264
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
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
          · by_cases he51_54 : i<3456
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
        · by_cases he57_63 : i<4032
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
          · by_cases he63_66 : i<4224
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
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · by_cases he67_68 : i<4352
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
      · by_cases he69_80 : i<5120
        · by_cases he69_74 : i<4736
          · by_cases he69_71 : i<4544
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
          · by_cases he74_77 : i<4928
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
        · by_cases he80_86 : i<5504
          · by_cases he80_83 : i<5312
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
          · by_cases he86_89 : i<5696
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
  · by_cases he92_138 : i<8832
    · by_cases he92_115 : i<7360
      · by_cases he92_103 : i<6592
        · by_cases he92_97 : i<6208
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
          · by_cases he97_100 : i<6400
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
        · by_cases he103_109 : i<6976
          · by_cases he103_106 : i<6784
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
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
          · by_cases he109_112 : i<7168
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
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · by_cases he113_114 : i<7296
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
      · by_cases he115_126 : i<8064
        · by_cases he115_120 : i<7680
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
          · by_cases he120_123 : i<7872
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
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
        · by_cases he126_132 : i<8448
          · by_cases he126_129 : i<8256
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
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
          · by_cases he132_135 : i<8640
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
    · by_cases he138_161 : i<10304
      · by_cases he138_149 : i<9536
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
        · by_cases he149_155 : i<9920
          · by_cases he149_152 : i<9728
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
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
          · by_cases he155_158 : i<10112
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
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
      · by_cases he161_173 : i<11072
        · by_cases he161_167 : i<10688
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
        · by_cases he173_179 : i<11456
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
          · by_cases he179_182 : i<11648
            · by_cases he179_180 : i<11520
              · have h := routePg179 ⟨i-11456,by omega⟩
                rw [show 11456+(i-11456)=i by omega] at h
                exact h
              · by_cases he180_181 : i<11584
                · have h := routePg180 ⟨i-11520,by omega⟩
                  rw [show 11520+(i-11520)=i by omega] at h
                  exact h
                · have h := routePg181 ⟨i-11584,by omega⟩
                  rw [show 11584+(i-11584)=i by omega] at h
                  exact h
            · by_cases he182_183 : i<11712
              · have h := routePg182 ⟨i-11648,by omega⟩
                rw [show 11648+(i-11648)=i by omega] at h
                exact h
              · by_cases he183_184 : i<11776
                · have h := routePg183 ⟨i-11712,by omega⟩
                  rw [show 11712+(i-11712)=i by omega] at h
                  exact h
                · have h := routePg184 ⟨i-11776,by omega⟩
                  rw [show 11776+(i-11776)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11790 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11790 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11790 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11790 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11790 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11790 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11790 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11790 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11790 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11790 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11790 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11790 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11790 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11790 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11790 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11790 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11790 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11790 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11790 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11790 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11790 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11790 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11790 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11790 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11790 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11790 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11790 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11790 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11790 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<11790 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<11790 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 48, newAt (1984+i.val)<11790 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2032) : newAt i<11790 → wantedMask (newAt i)=get4 s24 i := by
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
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
