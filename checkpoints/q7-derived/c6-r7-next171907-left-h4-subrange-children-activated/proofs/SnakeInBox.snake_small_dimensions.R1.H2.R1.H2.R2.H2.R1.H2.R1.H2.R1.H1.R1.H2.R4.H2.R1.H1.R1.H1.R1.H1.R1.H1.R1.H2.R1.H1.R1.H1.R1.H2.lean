import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xf1485c0c09f4e34382b10a782e323682dd0b84b100b81fbd085c2310894b042c39f4c7c34131051813a7a788ca02fc8c1230083b20e805a20d483401648330819f347a700f403d80f80cac0fa04300fe14d844b0df9e9b113407c01fc44e02c84410e2c04c0e0c04b7a680720078037 else (if page < 2 then 0x1dd476f1da4dcc4091026427d0227a8d1111c807211cd510d1ce8d0c1cd106942a8c0e1c08eb51c150a71c24c091c04eaf3ab87042fd8ea6248860715a056740a46031808a2c15985d127dc5623a845d027d8eb13a8ce9e207835f0d643cf0e84eb20f303cb21883a00f1885d0e78dfc else 0x124449012812e7123d2e612352e4802df6e7a9c307567a0547f11f800af52ab0b3c2c80bb52d80bc02eb814dfc309202414a182754a0d27c7a981d807653f98149fc27df9f53058d256059016505b416706adea502392d603312c14ae9ea400c006649b5fc17e31f7d7d49f121d80d86)) else (if page < 4 then 0x4f217f582888af82aa08b813a00f7dc9eee7aae0ba828609681fe058807dffe7fb5fc87e05f597c61ec21e9155e1ef07b61eb87e059ed51b5d0552c54a56781d0d675546966f7d046f052496e4523c64c1ab16bb1aa464a4ec166e1a646484e9069859a93a310992ae109c43210a04a2 else (if page < 5 then 0x82ee0a3826a08381720017fc1fcc7e0df5d7c6cda25584dc036c8dac377557f604181260398913514d44356d53c3599542350d88f358953f3568d5d60e985f61414b131054a3310185a31894aa52894a652958367ab181e605894229cd3cc29c8ac84f28a702b0d3c74f18a712b153c9 else 0x41b99b141c96f060fd90e83ee0f8836a0bd829209b821605e808a0027f39f847d7df1c40056aa4061015404100941016c1411582140f582340f9043607e0fe7ddd9473cc96855a49684650968e5ff568b642a0e082b60377dd9eaf394ce543c10f033c417ec3c30f0b641d90637aa0d8))) else (if page < 9 then (if page < 7 then 0x6e51b720dc04076dd44046dc1b6c0b4824f05fd7c247f98ed484d7bb5ef98e85f018ea63ba104840e0fa83720a6821e0607f41f867d8572d43ed0f843d90f54475894447912544ae10283e60db82fa0a58272086817e0237fcdfcf7e15f605bd1093424108e42310b94321860805505e else (if page < 8 then 0x3c7dc5e6df0f253c69cee6dfdc5a73b1ce737b9ce832d4cbe32e8bb62f08bbf7161b2f31edc9c6cc5c522bdcaf82dfcb7e7261abc258898e25c49682ba1c4a22c89187190825209889a2260897712c72c6ae04fe148c503144c5081b786d66db46e26e5c6da6e604b212c1b9d12b9b99 else 0x6ff513c7455cc544f5d167001cc67451099425dbe34369cb26f9d0d672d50d97411cb172d10d8740dcb074cdcb3740901c416104d6f1dc876f010577449bc67219cfd6f0dc8373f1d103d38f5f3d54f4f3d48f516e8dba971e1ba26e99c756e81cf26e95c7471dce6b3a04e7339b4e71)) else (if page < 11 then (if page < 10 then 0x784ddd07849dcf78456af5b3d6d96f4dbcd76b56d86f49e0f76b1bd17831dab782d65f5915646592169b5a9d6a67851e1078355ea574d5d45755b8e6e31e0e77794f053c955b51594576cedabe4ccd3344f993e54fc1c1845fd1934629188461118148e523748e913e44d5c0144e1cc7 else 0x620587e62758a573418a06291ccf62a9cd577ad84a611d87072e587c72fde6a602d809601180560ad82f60b9c8d60c9c9376d9c1f5e917a05e7179b5f517df70bd7de70b9e3e77bd7365cc57355cd1732701d7605d797585d8dc0b5d71c067795c087785e365be1bed6fa5dd15ca1bec) else (if page < 12 then 0x750da097a519aa66959a66701d3c78f1d2166199856605984660d99a749d99d74a9e2f6679d2b6689d2f79b199c667de326685e6b7a2de8f64f994d6545d1b6541d1a748191864a9d0964c1d087865cd763818d663798dc63658f463f990077dd8fc63e990177e18fd63fde76799de7c else 0x37c5cc13355ca92f69c972bedc7d2655c6322e1c4720adbb614c1b9110edb660de610f846211a849a12b6905a3f68f9d59691dd5a7575e4f756dd5e7941d607a05d5c757de517585e827589e547a0de926885a20687da1e68cde4879259f067bd9ee67b59ff7505a087515a077511a0a)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x23cc6cb1ae8657195062e18b462a18a4628189861d16ec56b153c53e12243f90fd9a437a59a2c7a559f77a4de916635e8e6501e8a7a018e479ed88479d584d799980d79397af5ce16fc78a16b378695f077e5ddb5441dca76e5da4762dd707561d4c74f909d74890213d89cfb3a21ce6 else (if page < 15 then 0x67c598763857ab59715e7542146e4d451963d80e85333cbd52649c3e205c52b6d7832a6c801fb63ad8e75efd7bd5ef17b95ed573b51ed3db4f613c24efd215485121248311ff47f51f847d11ee473d1b246bd1ac44a510943150be4284ecc3b28ec63b08eb93860e162d78a5223e88f4 else 0x5f8a2c987222c75b8a2c58b122c28b062bf8afa2bc8aee2b98ae22b68ad62b28ac61878ab61868ab10628aa22a78a9a2a38a862a08a7629c8a6e2988a5a2958a4a2918a42154854e152852e2898a2072e851e1468a146f78a0a28184ee13a89f627c84ca13184ba278024612d00c9a24)) else (if page < 17 then 0x11644570b5070c0e6c25a5bcd0761d281c841b47181be158737a47e60364dd91f647ca06d01a0063c27209841810ba42da06082590be02e60b540ae0a0426f0974049011c04506dc19c0628188010003c028c0ba02dc0ad01880550148048011001364122d2878183487662ce5fce1d6 else (if page < 18 then 0x6cd1ad26b29ac76a8da7939015b464315b26424b73509583c60e12f24bc57fb4bc17f75fd129b4a697e922312995f997e41fd583e5ff141a569d6e355d53864e114825201363544d477383906b4190dd627889e02fb8bec3388ce02714bdb1f5453914dc6fd1bec5311cc873014c873c else 0x777dddd7699dcb4955d667595d64758dca37281d347285cf374c9cde7209c8172bdcae71f9cc4730dc7f70a5bbb6ee9be06f79bb76ff1bb87011b446e7dbe86cadb776dd9b276dd1aeb74ddc026fb9be66ab9cdf70a9c226b69ad36b2db3c6cb1ac06d51b4d6d15ac16c99b4c6d0db41))) else (if page < 22 then (if page < 20 then 0x6bcd9791fd8708359518008111923d2d8c45e302c925b0333251517d25dc52813e88ba239051e0a0c50963600641fc0520147d5e5141c0c95e5052e62f051b14bc5251498012367478887b86a81fe50e9281067a37a0dc32e6d46b75a9d6975a1d6778dde3578cddf276a9da97739da5 else (if page < 21 then 0x75b01c3633812803b081b3af4ffa5dfdb0a7040d835e8968f24ad76e4d38867073134213e5a556c4013e0b3800e1f1c14303bc7b51d650894630a321e48eba3058c195a580e05aa420d6bc80ed65c116b45f80ee0439db70891af903f010258e99c5591d87b676d44632bd9cd1ee045b else 0x4d487c0541415f62d001b61a188c615415e0040978635134f1ed145151413cf1f107731d9c68761786db365553e5744e7557a11850e6134d3b455be43c4ebe0de0d9e4f3916f46097aa5c34ffd539915b03542891e758173a018bb2eed787022196233719673358da12e9401575b5d6b)) else (if page < 24 then (if page < 23 then 0x6b80178328076d34a09241da178b7330d8968894ee1a189903ffc1135329afd14f081c1a152c35430eec40293314d314da06d5bf746548a81fc807101e40821ee424700662a275b807a45ec78663018c363181220e4950d542808002040180e19925571582d5741332048ddb85718753 else 0x3751081616134713c9346009508a3ad15c44524db9541c17e597981955955bd32355066c0417d56194db51c16771a747a20e4d81d2f486181a21c8a6fd955d34854eb57a44302b2c17b514c7a0057479e0450c91688caca6be078954115e160b157953b116e532514753451910444cd3) else (if page < 25 then 0x5f17835dbc12f05581505e0824959757646fc56514d21ac92e3589a4e0170851a986761644ba487121b2650dd51e3d85641dcf126f5cd8262381bf3610d995ec15682f614713338de47065162248ce8437399fb1b9c22b10c41b1622937f615d345137d2aa1e6c4ef559872d559d88d else 0x22d605e8dd34e4d39245c8de733451e365c59723805bca1d7965259511e21d3097c0d84db832f53cb5cc0bac0cdd65a36dd6531bb96740cf04c53afcfb3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x66c49ee077878d3750fd30b6031365893d2443023b08d816f69bd2288f5d0a519584cd33504a405c54520e48d3b5d74a475750a7b3e08d1d28b47d860351fd44b5a361e850a461cc0c205ed1438f5d0a00b55691260990537a52015a6e3d78f5c0015a499781b1404605f16cc00856a6 else (if page < 2 then 0x3c263d78f5dad68f5dd518f5c7e000641982d7c007012a3d7480a3d706751bb1f1d69c26107b6570079e02207a005dc4ec3cacc34307ce05621826c469c90b5d287db1d988fd1195414195c36524119c507ac1811e8969321e10a61f483b934c07a50f4175405c16c725fd09b7861698 else 0x6023d736e8fe704bd250653523b8f5d5d1733a3d7737c7ac47081978f5e3d7426a3d73c71e70442888376491bd27be3d704e4d2f5afa3d7009410319091534e001604c987d98f5e3d7395c90c8f5e3d71e723d74dbd9ae8f5c9fa48b89f82649bbc1e281dd1f915ba8f5c9324fe58cb)) else (if page < 4 then 0x4e3c7da30c47908f5c2758f5e3d73b68f388f5e3d78f5e3d78f5e3d73fd4eff8f5e3d71e9e3d78f5dad78f5c63b6fe23d78f5c7d05d723d71e4cf5a44f8fe0185141b38346135a596c845617155b023d73959d2f427c74248963d78f5cff48f5c16b18f524a8f5c7e23d5e3d721c23d7 else (if page < 5 then 0x6b6cef768e1121541c8a5466c7d365fc2483bd09a238780781458ff106891ff453a3d701fe3d78f5e3d7262a3d73fc015d14e97b672595d80678d97512cfe669b1b2e3b4e3d759841a064f87d656847263b6d5e08f5c1321ea59378f5da5b5f3516e56bc7d18f5e3d75c9e3d78f5e3d7 else 0x14ee3d78f5e3d78f5e3d7546e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d73b323d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d707b63d744882608f5e3d73c223d73c1e3d764ea3d73b488728f5cfef3bc52d73bcd5a58f5e3d73bd81308f5ce048f5e3d7))) else (if page < 9 then (if page < 7 then 0x8f5e3d70f3e3d706ca3d78f5e3d78f5e3d78f5c4fd21bc9856c4e3d78f5cef23b3a3d73c0e3d78f5c56c8f5e3d78f5e3d78f5e3d78f5e3d707a23d78f5e3d7050a3d78f5e3d78f5e3d704463d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d62f8f5e3d78f5d0a38f5e3d704223d7 else (if page < 8 then 0x8f5e3d78f5e3d78f5e3d7054a3d70eba3d78f5e3d78f5e3d78f5da578f5e3d78f5cd378f5e3d78f5cd288f5c13d584e3d78f5e3d78f5e3d78f5e3d734ea3d775ae3d78f5e3d78f5e3d78f5c0148f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d2392ffe3d75065c128f5e3d7 else 0x34923d78f5e3d78f5e3d78f5e3d78f5e3d78f5c13c8f5cc1d48b23d78f5e3d78f5e3d78f5e3d78f5e3d769ba3d78f5c3b38f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d76c7e3d78f5e3d78f5e3d78f5e3d78f5e3d7)) else (if page < 11 then (if page < 10 then 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5c1290fee3d7043e3d78f5e3d700123d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7009a3d78f5e3d78f5e3d78f5d2de1f523d78f5e3d78f5c1058f5e3d78f5e3d78f5e3d78f5e3d78f5da6d else 0x8f5e3d734423d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d748fe3d78f5e3d78f5e3d78f5e3d76f8a3d78f5e3d78f5e3d78f5e3d78f5e3d704ce3d78f5c9938f5e3d78f5e3d742c23d78f5e3d705e63d78f5e3d78f5c1278f5e3d78f5e3d78f5e3d7) else (if page < 12 then 0x8f5e3d78f5e3d78f5e3d78f5e3d719723d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d75afe3d78f5e3d78f5e3d77804f008f5e3d78f5e3d78f5e3d78f5cfab8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7 else 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5c87a8f5d5a3396e3d739563d704923d78f5e3d78f5e3d78f5d6a38f5cdbb8f5e3d78f5e3d78f5e3d78f5c1258f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d7928f5e3d78f5e3d78f5e3d730c23d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d700563d78f5e3d78f5e3d78f5e3d7 else (if page < 15 then 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7 else 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d5ce8f5d5bc8f5e3d78f5d9448f5e3d78f5e3d78f5e3d7)) else (if page < 17 then 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d749623d78f5e3d78f5e3d78f5e3d78f5e3d7 else (if page < 18 then 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5c6438f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7 else 0x8f5dce08f5e3d78f5e3d78f5e3d78f5e3d734e23d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d73c0a3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5c0878f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d3de))) else (if page < 22 then (if page < 20 then 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d74b8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d63b8f5e3d78f5e3d78f5e3d78f5e3d73b363d78f5e3d78f5e3d78f5e3d75cde3d7372a3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d6bd8f5e3d7 else (if page < 21 then 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5cd4c8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d47133da3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7 else 0x8f5e3d73c063d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5d97e8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5cd4d8f5dcdc8f5e3d78f5c4d38f5cd498f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7)) else (if page < 24 then (if page < 23 then 0x4a3a3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5c3278f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7 else 0x5c6e3d78f5e3d78f5e3d78f5e3d78f5e3d758e63d78f5e3d78f5e3d78f5e3d78f5c1288f5e3d78f5e3d78f5e3d78f5e3d73c623d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d707923d78f5e3d78f5e3d78f5e3d7) else (if page < 25 then 0x8f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5ca618f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d721b23d78f5e3d78f5e3d78f5e3d73d123d78f5e3d7 else 0x23d78f5e3d78f5d1ba483e3d78f5dae48f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d78f5e3d7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3d01a80cc02be80d40660259902c80e403a01b00cc044012978467f81bc07e02f9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f017803f780fc05e027fc05e027007ef01780ac01fbc07e02f015fe02f015803e5a1299602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cda03d01680af580ec05e02b948466521119402a007003001480980480089402a00d003801800a404c0089402a00d003801800a404800893840e9c0ce029013e7014809c00f4e02f014809f380bc052027a501a80a404b9406a029012ea02901280169405a029012e501680a404b680a404a005d405a029012c7013805c01e008003a01400646c22f1b081c600b0038010006402c014004460130038010006402c014004460130058010006402c01400446013005801c008003201600a46013005801c006402c01400446013005801c008003201600446013005801c00800320140044c80e40420199901c806402fc806402e0158b840ec815c0320178b025806c01e00c005c0240068b02580ac03600f005c0240069702b806402f5c032017003d700f806402fc80d4032015d4032015002ea01d00c8057a01900a80161e10387023809c02e00f003c01400686023009802c00e003401400482021008802400a0030010005,0xf460f190eec0e880e720e440de00d7c0d4e0d200cf30cc50c970c6a0c540bf00b8c0b280afa0acc0ab60aa00a3c09d80974095e092f090108d208a408750847081a07eb07bd0790076306ff06e906d3066f060b05a7054304df047b041703e803b9038c0376034802e402800251022301f501c8019b016e0142012c00c800640000) else (if page < 2 then (0x140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418204101c80c70408203d01ce0810407e039c102080fc07b0407e03d01ccfc207820bf02080fe7c0be02000fc074036017007a7c0be03f00fc074036017007bf80fc05e01fbf03f810407ffc08203f00fff02080fc05f0407e02f00fff02080fc077820bd02080f6f40fa03d016fd01e80b403b7a07d01e80d7e80f406a01dbd03e810407bf408203d00efd02080f405b0407a02d00ede810407a035fa04101e80d6080f406a01d8203d01a80b6080f40760359c02e00f004001c80d8068028b903c80e4033720390148067c80e4052019b903c81040737204101c8067c8104072019f204101c80a6080e4052019f203901a8067c80e406a029e406a02900cf902080e406b0407203500cc101c80d4053f40ea03d01af903a80e406b0407a03901acd016807401e00e006a0320124d016807401e00e006a03200a4d016807401e00e006a02400a5a81d406a015ea0350128056d40ea03d01ada80f406a015ea03d01a8057a80f406a025f406a02500af501a80cc02bd406a033012ea0330128057a80f406a033,0xd5d0cf90c950c310c020bd30ba40b750b470b310b020a9e0a3a0a0c09dd09af09810953092508f608c70899086a083c080d07df07b107830754072606f806ca069c0638060905da05ac057d054e052004f204c404960468043b040d03df03b103830355032702c3025f01fb01cc019e016f0140011200e400b70089005b002e0000) else (0x1ae057023805fb815c08e017ee05f02b805f5c0be057023df02b811c02fdc0be057023d7029811c02fdc0b2057023d4c2675308dd4c2075206901c80b40540298108025cc0b6057029d3c2834f094d3c23b4e03701780a004f025011801d4e06701b80bc050027812808d4e06701b80bc050027812801d4e06701b80bc050027811801dbc09e047007ef02f813c08fbc09e04b007cf025811c01f4d0a0d342534c06601b00b805002681280194c06601b00b805002681100199a06d02681176813408a00dda05d026811768134096045a5840e940ca035016809804b021002a940ca035016809c04b021002b5813c09a04ba4850692129a4847692119a401a00b00500248118088008a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008d204902380268e103a303180cc056027011c084006ce057027811eb812408e007ce057024811eb813c092047a2840e880c4032015009804502100126812408a005ca04d024811682129a0847e8211da0846682111a0020008203e01e00e0060020a0030010004101f00f0070030,0xda50d760d480d1a0ceb0cbd0c8f0c610c330c1d0c070bf10b8d0b5f0b490b330b1d0ab90a5509f1098d095f0931090308d508bf08a9084507e107b2078407560728071206ae064a061c060605f005da05c4056004fc0498043403d0036c033e032802c402960268023a020c01f60192016401360120010a00f400de00c800640000))) else (if page < 4 then (0x1c40d2067024f903881a40cf670a7d981cc07603701a00ce04601358c2a7630a5d8c27f63099d8c23763086d8c207610abd8429f610a6d84293610a0d8426b61097d8425b61094d8423b6108cd8422361082d8010006102f01700b00500105801c008003081780b80580285801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107081840ba021df03f817c0affc0be057027ef81fc0c205fdf030817c09ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813f0817c0b6057ae845eb80dc03e01740b40540260073e81840ba04dfa06102e816f081740b604df20590248067640c205900cec81e40c2059f206102c806708164092019f206102c8127640f205902bf902c815c033640ae04900cf902c815c093840b205700cf903081640af840b2057024d580ec05e02c015c0a404600b5581ac07602f01600ae0520235581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602c015c0a404600b6b81dc0ae017,0xc010bd30ba50b8f0b2b0b150aff0ae90ad30abd0aa70a910a7b0a650a4f0a390a230a0d09f709e109cb09b5099f09890973090f08ab084707e3077f0750072106f306c4069506670638060a05dc05ae0580056a050604d804aa047c044e041f03f003c2039403660337030902db02ad027f0251022301bf015b00f70093002f0000) else (if page < 5 then (0xb8855ee214fb88536e2149b88506e212fb884b6e2129b88476e2119b88446e008003881b80d806802800c2e00f004001c40dc06c0340142e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c40e2069018f881c40d2051f103881b40d3e207103781a7881bc0da069f107781c40dfde06f02780bff81bc09e02ffe06f03380bff81bc0d604fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067017f103781ac05ffc0e206f035f883b40e206d8103e81c40dbda07d0368137e81b409a02dfa06d0328137881b409a02ded03e81c40dbf40e206d016fd03881b409bc40da065026fd03681ac09bc40da06b026fd03881b40d769081f883a40e20698103c81c40d36807401e00e00690330190051e40d2049014f481c40d2049e206902480a7c81c40d2029f2071034812748194092029f206903280a7c81a40ca049e206903281274819c092029f206903380a7c81a40ce049,0xbb40b9e0b880b720b5c0b460b300b1a0b040aee0ad80ac20a5e09fa0996093208ce089f08700841081207e407b507860758072a06fc06cd069e06700641061305e505b70589055b052c04fd04ce04a004720444041503e703b9038b035d032f030102eb02bc028d022901fb01cc019e01700142011400e600b8008a005c002e0000) else (0x1f40f606b01dfd81fc0fa07bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc85cef2171bc8586f2157bc853ef214dbc8526f2141bc84d6f212fbc84a6f211dbc8466f2111bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81a4073f20790348167e40f207501cfc81e40ea069f207503480e7e40f2077034f903b81a4073e40ee07501cf903b81d40d3770baddc237f20f703c81deec0f603f01dc0e406602b00dbf81dc0ce057f703c81dc0afe40ee06702bfb81fc0f2077fe07903b815ff81e40ee067f2077039815ff81e40ee073ba858eea153ba84e6ea11bba840ee80f403c01d40e406402a00d2e80f403e01d40e406402a00d3e81d40ca035f207503280d7e81e40ea035fa07903a8197e81d40e6035f207503980d7e81e40ea073f207703a81cee40f203d01d80e807302900cae2161,0xb950b670b380b0a0adc0aae0a800a6a0a540a3e0a280a1209fc09e609d009ba09a4098e09780962094c08e80884082007bc075806f406c5069606670638060a05db05ad057f0551053b052504f6049204640435040703d803aa037c034e0320030a02f402de02c802b2024e01ea01bc018e01600132010400d600a8007a00160000)))) else (if page < 9 then (if page < 7 then (0x2dc13e09904bec8354132095b404e026012a09204200535416a09500aea82d413a095d504c825402baa0b504c82575413a09904ae702b813c08f045021801d980ac04e02341140840066402a013008904302100110104081c40c30207103081060208103c81c6040f2071020c081e40e20618103e81c40c30207d03c81c6040fe071030c081fc0f20718103f81f40e37f0bedfc2f37f0b8dfc2c37f0a7dfc2937f0a0dfc2537f08edfc2337e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0ee05f01fff81fc0ee06ffe07b02f80fff81ec0de03ffe07b03b80fefa179be85c6fa161be855efa14fbe8536fa149be8506fa135be84b6fa129be8476fa119be03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa07502e80f7e81ec0ea03dfa07b03a81b6f6133bd03e80fc07b03901a80b403a,0xc460c170be80b920b630b340b050ad60aa70a5109fb09a509750946091608e708b80889085a082b07fc07cd07b707a1078b0775075f07490733071d070706f1068d062905c5056104fd04cf04a0047204440416040003ea03d403be03a80392037c03660350033a0324030e02f80294023001cc0168010400d600a8007a00640000) else (if page < 8 then (0xbd05a829406bea0bd05a8296f416a0a504afa82e416a035b905a825406bea0bd05a82cef416a0b304ade82d41660a5bd05d82d4167720b705a82cfc81740b40598288124032bb05b82d41677c0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0175e02c015a0aa0520230059d80bc05802b415408c0167602f01600ad0520230059da0bd0568296f415a0a5046f682b415602ded05e82b41577a0ad0558236f415a0ab052f502e81580ab0510228055d40ba05702ac14408a0155d82b415602baf05682ac057760af05682afa01700b00548298148088b805802a414c0a404400a3a01700b00548298148028e805c02c01520a604400a3a01700b00548290110028a90538294053d20a905382979815c0a8053828810c026b7057829c04f6e0af054829f901580a80528288108024e405a02a014a0a20420092d415a0a5012da82a414a025ad054829404b6a0ad05482977817c0a004f825811c01ed805c028013209604a0222e014009904b0250110018d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018b904c8254033320950448066e414209904aec826412e019d9050826412f3209704a8066e416e09904beb82dc12e017b704f825c02fae0b704f825edc13209700beb82dc132097,0xf680f390f0a0edb0eac0e7d0e4e0e1f0df00dc10d920d3c0d0d0cb70c610c0b0bb50b5f0b090ada0aab0a7c0a4d0a1e09ef09990943091408e508b60860080a07b4075e070806d906aa0654062505f605a0054a051b04ec04bd048e043803e2038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2fc16e0af04fdf82ec16e03fff05f82ec16f7e0bb05b82bf0417e0b701fff830417e0b7c105f82dc13f820bf05b82bf0417e0bb05bfe030017a0ba0560270079f80bd05d02d015809c01e7e82f415a09dfd05e82d407bfa0bd05a82b7f41820bd04ee082f415a03dfd06082f415b820bd05a80f7f41820bd05ae082f416a0adfd05e82ec15b7a0bb05a80f7f417a0bb05ade82ec16a0adfd06082f4177820bd05d82b70417a0bb05afc03001720b40540260071f20b905b80e6e416e09901cfc82e416e099f905c82dc153720b70548267041720b701cfc83041720b7c105c82dc133820b905b82a7e41720b705adc82dc16a099b905b82d4153820b905b82d70417e0b905bdf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806dec0be05b82c814c09601b7b82dc14e097f705f82dc12fee0bf05b829efc16e0a704bfb82dc166097f705b82cc14f6e0b3053825fdc17e0b7059df82dc166097bf05b82cc14fee0b905b829ef01700b50590290128034f405e02e016a0b205200d3d01780b805a82c8128034f405c02d41640a404a00d3d01780b805a8290128034,0xde20db30d840d550d260cf70cc80c990c6a0c3b0be50b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f0849081a07eb07bc078d075e072f070006d106a206730644061505e605b70561050b04b5045f040903b303840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000))) else (if page < 11 then (if page < 10 then (0xfd07083741abc20dd06a8337f41ba0db06aee836c1aa0cde106e836c1abf00e006c835819009802c6c8354132059f906c83540b3f20d906a8267641aa0c904cfc83641aa0c9e106c83540b3c20d906a8267e41c20d906af083641aa0c9d906b8354133f20d906b8357641ae0d5064f083641ae0d5f606f03601ae0d2063015b781b00d7069031812c056f606c035c1a40c604b015bd81bc0d7069031812c056d906b825c0afee0d906b815f7c1b20d702bfe83d41ba0d5f907a83641abc20dd06c8357d01b80d806a8348188054dc06c03541a40c404a0153d01b00d50690310128054f406e03541a40c404a0153d41ba0d504aee83641aa095f506e83641abe20ef068833f781a00cf065031811c04eee068033c1940c6047013bbc1be0cf027ee034019a0ca0620230099d80d0066832818808c02676837419a08de806c03401920c60620223601a00c90630310110048e8068032418c0c40440123a4192089024ec8324112049e906c83240930006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105f02f01600a00204001820be05c02c01400408003041780b805802800810106082e4083820bd05c81070417e0bd020ff82fc16e03fbf05b827c07ffe0bf05b827efc16e0af01fff82fc16e0af,0xf480f190eea0ebb0e8c0e5d0e070dd80da90d7a0d4b0d1c0ced0cbe0c8f0c600c310c020bd30ba40b4e0af80aa20a4c0a1d09ee09bf09900961093208dc0886083007da07ab077c074d071e06c80672064305ed05970568051204bc04660437040803d90382032c02d5027e022701d001790149011a00eb00bc008d005e002f0000) else (0x3f81e00ef075039815c06efe07783a81cc0ce05701bbbc19e0af037ff83bc19e06fff077833c15fe20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067fe03c01da0ea07202b00d9f80ed07503901980ac0367883b415a06df1076833415bfa0f107681b7f41e20ed056c041f20f1074fc03c01d20e607203200d1f00f007483981c80a80347803a41cc0e406402a00d1f00e907303901900a80347c83a4152069f907483240d3e20e906481a7c41d20c9054fc83c41d2069f907883a4153f20f10748326000e106f03701b00d00504001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307083741420618083841ba0618083841ba0a1e106f83740c3c20df06e8286020e106f8377841be0dd068ff03801be0da06b03380bdc00df06d035819c09e02f7f03801be0da06b02780bdfc0e006f836819c09e02f7f037c1b40d606702780bdfe0df067827ffc1be0d702fef836c1ae05fe106f827c0bffe0e106f817ffc1c20df04ff0837c19e05fe106f833c13ffe0e106f833f841be0d704ff0837c1ae0cfff070837c1b7f80e006e836819809c02e7e83741aa09ddd06a833413bfa0dd06a8337841ba0d502ef083741aa09d,0xeae0e580e020dd30da40d750d460d170ce80cb90c8a0c5b0c050baf0b800b510b220af30ac30a6d0a1709c1096b093c090d08de08af08800851082207cb0774071d06c6066f0640061005e005b105820552052304cd0477042103cb03750346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000)) else (if page < 12 then (0x3f41f60dd05efe83ec1da07d8083fc1fa0fbfe07e03ec1e40ea06d01ebf01f60f2075036817407afe07d83c81d40da05d01ebfc1fa0fb03dff83f41f60bbff07e83ec1b70007c83d81e80e806c02e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907483640f3f20e906c82e6020f906c81e6020f906c82e6020f90748367e41ea0e903cfc83d41d20b98083e41ea0798083e41ea0b98083e41ea0e9f907b83640f3f20f707481e6020f907b8367e41ee0f503cfc83dc1ea0e98083e41ee0f58083fc1f20f7fe07c03dc1e40e606b01dbdc1ae0b703bff83dc16e077ff07b835c16ff20f705b81dfe41ee0d705bff83e41ee0b7fc07c03d41e40e405a01d3d41aa0b503afe83d41aa0b5f907a83540ebf20f506a82d7f41f20f506ac001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41d20b1038c041e20e9038c041e20ed038c041e20ed068f883b41d2071f107783440e30107883bc0e30107883bc1a3e20ef07481c7c41de0ed038c041e20ef076f883bc1da0e98083fc1e20ef,0xe720e430e140de40d8e0d380ce20cb30c840c550bfe0ba70b500afa0aa30a4c0a1d09ee09be098e095e092f090008d008a008700841081207e207b307840754072406ce069f06700641061205e305b4055e052f050004d104a20473041c03c5036f031802c1026a023b020b01db01ab017c014d011d00ed00be008f005f00300000) else (0xd980cb5e0aed780bb5a0acd680b3560aad580ab520a8d480a34e0a6d3809b4a0a4d2809332098cc80632e096cb805b2a094ca8052000ff07f03f41f80fb07d03e01ee0f607803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc0652020fe07e03e01e00e00404041fc0fc07c03801800808083f81f80f007003001010107883841830107c83041030107c83841830107c83c41830107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41830107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0f706f81fffc1ee0ef06fff83ec1de0df8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd06e82f40fbfa0ed06e82f7f41ea0ed03efe83d41da0bd8083f41ba07d8083f41ba0bd8083f41da07d,0x14a0148a1474145e14481432141c140613f013da13c413ae13981382136c13561340132a131412fe11060f0e0d160b1e092608cf0878082107f107c1079107610731070106d106a106710641061105e105b105810551052104f104c10491043a03e3038c0335030602d702a8025101fa01a3014c011d00ee00bf0090006000300000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x3c41820a7038810404ff20f104c81e40e2019f107082640e206100cfc83241320790248067c41920990388124033f60c104c81ec082019f906082640f204100cf883041320710208067bc1820990378104033da0c104c81b4082019e106082640c204100ce4830413204902080670416609902080cc033820a904c8104052019c1053826408202700ce082941320410128067c4182097038810402ff20f104a81e40e2015f107082540e206100ac02080ff83fbfe07efe83f3fa07cfd83ebf20f8fc81e3ee0f6fb81dbea0f4f883c3e2070f783bbde06ef683b3da06cf483a3d2068f08383c2060ef817bba05cec8363b2058eb835baa054e9834b9e0cee7813b9a0cce5832b920c8e3831b8a0c4e083037e0bede82f37a03cdc82e372038db80db6a0b4da80d3660b2,0x94a090108b8086f082607dd0794074b070206b90670062705de0595054c050304ba0471042803df03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 15 then (0xfc06181f3e0186078f006181c380186060d6061815b50186054ce061813b3018604cc806181230c180040c305b00db0c168034c305700bb0c15802cc305400a30c14786023c304c00630c12786013c3045e1802ffc1f20f103f81e40e3f60f907881ec0f2071fd07883840fa071030fd83c41c207b0388187e41e20e103c81c40c3ea0f107081d40e2061f107783840e206f030f883841be071030817fc419e0cd038813c09bfe0f106481fc0e2049f907883240f2071024fc83841920790308127c41c20c90388184093f60f106081ec0e2041f907883040f2071020fb83c41820770388107e41da0c103c81b4083e20e106081c40c2041ef07083040de061020f8837c18207102f8107c41ba0c10388174083e20d706081c40ae041f106783040e204f020fc83241820790248107c41920c10388124083c20c90608184092041f907882fc0f207101ff8830417e07102080ffe41e20bd03c81c407be20e105e81c40c203df106082f40e204101efc830416a07902080d7c41820b5038810406bc20c105a8184082035d706082d40ae04101ae4830416a04902080d7e41820b303c8104067e20c105981c4082033ef06682ac0de04d015f8830415207102080a7c41920a7038812404ff20c105381e4082027,0xe980e760e540e320e100dee0dcc0daa0d880d660d440d220d000cde0cbc0c9a0c850c700c4e0c390c240c0f0bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x9901c8064e046efddc6d912deee36dcb40da02d6da363ed8362ec6359ec4358eb234feb034ee9e345e9c344e8a33be8833ae76331e74330e62327e60326e4e31c88ef2718ef2618dc477930c731d02e80758e8c4f8e0c4b8d8c47898c27890c23888c1f848bff840bfb838bf77f8bd77f0bd37e8bcf7a8baf7a0bab798ba7758b82223ba85bf111dd22de888ee016ac43f6f8b576f0b530f027803d6a8b2a21db5059310eda82cac3809c00e5942c0d922bfd802b5884ebf15a44275a8aaf5a0aab558a8220baa853f105d40295881e9f14ae06043001a950816040420013f818607e,0x71406f006d806b3069b0677065f0647062f061705ff05e705cf05b7059f0587056f0557053f0527050204ea04c504ad04890471045904410429041103f903e103c903b103990381036903510339032102fc02d702b2028d0275025d0239021401ef01d701b3019b0183015e01390121010900e400bf009a0082005e004600220000))) else (if page < 17 then (0xbe01f00bfe01f00bfc02e00fba03d00efa01d00af402a00ddb02ddd80ee7c03f1a02d00e803c01c009002ad80eed8077e01dd1028d880c6840431002800c004000e0060022880c6880871010d1004e200984013880361006e80271007c200ff004f80363c01f3c05e00fbc03e00f9e00f003c68036680b401b3403a00d9a00d002da00d002f401a00589004c90148026480640134806401324012005c802400b9004801e3805c00f3805c00f1c01e0078a025002c500a8016500a80162803400b500680160404201100480140060024e40f20397563a1f4239689ae6a07501ab971c644cfcb0e333303980cdc60e06265,0x784076307430724070306e306c406af069a0685062e061a060605f405df05ca05b5055e054a05360523050f04fc04e904d604c304b2049f048c047b046a04550434041403f303de03bd039c037b035b033c0327030602e502c502a40285026602450225020401e301c201a201810162010b00e700cf00aa00860061004900250000) else (if page < 18 then (0x6682b411b920a9044e4826411352099044e1821f0c10bec0e6033f6073029fb03b81cfa81cc0a7ec0ea073f606b015fb035812fd81bc0d7ec0da06bee067023ef033811fb81bc0cfa40ce047ee069033ef034819fa819408bb40ca045ea06d032e903280974819408bd40d2065da069032d880e406a0330190084022e606be6067f605b025fb02d814ef81740b7c40c2051e2051024e102881278814409b840a204da204d024e1028813e8813c09bec076033f603f01dfe03d01df102080c7880c405304062029e2031016c101880b7880c405f0406202fc405e029c405e02dc2041010e10108066080840338404201d8202100ec201d00ce1010807e0808403f0807c0337c07e01f,0x843082107ff07dd07bb07a607910770074f072e070d06ec06cb06aa0689066806470626060505e405c305a205810560053f051e04fd04dc04bb04640450043c041b03fa03d903b80397037603550334031302f202d102b0028f026f024e022d020c01eb01ca01a90188016801480127010600e500c400a300830062004100210000) else (0x78834419fc20d1067e8833c193a20cf066e1810f4c187960c3c7061e2830fec1760abbb05982afec17a0bbbd05d82aef41760b3bf05e82efc41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9e1060828784142099c105082678414209dc105082768413a099e1050827e8413e099df05f827f7c13e08fdf04f825f7417a09ddd04e82377413a095bd04e82567412a08da104e82576817409e04e0248115b60bbbb04fed8276ec13ba00b00500238118088d1058e88286c4143a2089b1044d082274411b4208d8d044e8823ec411f4208f8f044c782373c15e08fcf04f823ebc13e08f,0x7a30781075f073d071b070606f106dc06c706b20690066e064c062a060805e605c405a20580055e053c051a04f804d604b404920470044e042c040a03e803c603a403820360033e031c02fa02d802b6029402720229021401ff01ea01d5018c01770162014d01380123010e00f900e400cf00ba00a50090007b0066004400220000)))) else (if page < 22 then (if page < 20 then (0x10007f83f41b40c105c02d41600a004e0248115fa0f907a03c41b00c905c01e2ea07203501980c80420115e82d408003d00eff03781a00c604701c40de02fff06082f01700b005001038010006102e01600a003c010007402800cfd07083041700b50580102f81700b705a829814a09604a80da000fd07883a01a00b005681c3f41c20d806a83401820a003058419c06e02f014009e0460075c02d415a0a90530220051700b405002701320960440210030014f105c02a414c08803480a2000ff06082e016e0b00500103e41e20b80548298110028f907082dc15209904b00626010c08400c53821006c028013d4829c108036013ec03541820b505002641100188f02780bc04101f007c02c00ed806b82dc16a09904a0220031fe0f107603a01a00b00384a015006801c00d4060029002c0c0e406a0330190084022d806b830416e0a004c8220031b00d705c02dc1400990440063701b00d5069031016a054d805b82801320940440062500a803400e006002f014801ff41e20e106c03541a00a00306c035c16e0a90500264031f20f107703841a00b005481c3601aa0b5054828013208800c6c035c1aa0b705a8280132018d805b82a414009904b0063601aa0b705a828013209600c7203501980c804201100480140060025c01e008003f81c40d004f0187f038010007f03b01b80c205e02e016007c020eae273d604f026012e092043015c0336203f81f40f606603201080457e07f02000fe07903701840ae03ebc03e010007d03c81a00b0035014d801c008003c81840bc05000cc001dc0c305b81c406370078030c10007d03c81b80a0030ec06503241880c302600b3b01a00cd065031015a04cf3061f5830f9c187ca0c3fb06f836fec1ba0dbdf06e836fc41c20d1f10688327841a20c9f106883374419a0c9,0x14b5141d13ba1363132712c4126e11e4118e111e10ba10570ff30f9d0f200eca0e660e100dba0d8b0d4f0d130cb00c4c0be90b930b2f0ad80a750a1209bc09660902089f084907e60783072006ca066705eb058704f004d80475041103a0032f02cb0281021001ba0164014f013a0125011000ee00cc00aa00880066004400220000) else (if page < 21 then (0x109030ff81f40f6066032010804401e00e0048015e20ee07403841820b00384400c204f02680bc05a0200044400c204d01780b404000e0044b015806c01e00b4054024fc07002000fa07403601840b8058028010406b40060020008203e01e00e2000e106a834019a0a004c8183681820bd05a827812408afd070830417c0b805682830010007d03c81d80d005802080f80700350187f83c41c20d806b82800c1820bf051021810807903b815fa01c00c005c02a4144088043021010007d03881780b005001c00a3841ae0d5060828814008604201f80f8060e8064830c162048a9052828810c08401a80963405a02080f406a01e009002ba01920c30468122e012c0940468218108018e405a02b014a0860426d03041740a1049022a500a8038812407002901200229c0ce03701780ae050027812401d8c06602b013808e04201100480140060024b815c06e01f00c005e026010fc02a010007903a01a00b003801800a404c008e0067032010006102c015c0a004f02681240600200070022320e004001840bc0580280083c01c008003881b00c205802b813c06002f0105841f808003e81d00d805c01e7f83c41820be05c02800814003c818408203e01e00a6c00e004001f40c20580268082f80f506e82000fa071026810406b7c07e02000fa07402e013408202dbe03f010007d03a01b00b8041016ff03e01ee0f207303580f205788014009e02f0148080018008b0038010006102f01700b12c05601d40d803501800b402a00cff07e83ec1b409e04e024811510030813406002d01000380110007c83d81b00d506082d40f10007c830417c0b004c8102000c105d82e01600a002070033819006102f01700b00500278134092046018008001c008b082600b0038010006402c008fa06f03701b60d20654a415806c01e00c005a0240066d030417e0b704e02481156809803a016007803801a809004001900a0022d015007403400f007003501800a40480140046b0218108056fc051021810807cff06c035c1a40c604b015bf41e00ed036c001fa0f407883701780ad03e66021810804cee06f82c015e0a604f823805d0007e83d01d80bc055827813809204501f2f20e004001840bc0580280082f016007c038010007903401840b005702800e0040017,0x1a0919f21969191318af184b17f4175d170616a2164c15f6155f150914a613ce1344130812b2124e121211bc1173112a10c610550fcb0f670ed00e120dae0d170cb30c5d0c060ba20b310ac00a4f09ec0988093108c0085d07f90795073e06e7061c05b8056f050b04b5041e03870358031c02c602970233020401a1011600b20000) else (0xe806c030c0916006f83741ae0c304001840b805001077034019e0ca06302bc09d28080030c1820bd05d82e01600a805001a00700350044001e20ec07402c0112070a705202000f906182c00fe07d03d81c00da06102c014003c01c0040013c41da0c303e81b70c15c07f03881bf3c18607d03881b6500c306082c40e204901c00d4011a407202d01500a6042011004801400600274030c1700b005302200510007883b01d00cf05801c3601860b10245801b80c304602000fa06102f01600a0020e106e030c11804cdc06803281880c304601330c1500790348126c00fd06e83541860800308160041f80f907a83541860c004001b00b80380180083f018008003e81d00d805c02080f00700300106e036018609c04c0150033c20dd06a830c0e206dd506182d013809804a8066e007f03e81c40dc06802801340610007883a01a00c303f81c00de04ff906c03541a40c405a82500a9aa0c304c8254069f80f806e0360186054f1070830c17c0b80580280081aa0c304a806402bb00d006483181880a90245f01f20f507083741aa0c305482000820358003701ae0c305e82e80c0054a083f810007f03b01b80bc03ef507803841ba0d506181f40d005002080d7841860b4050825402970078030c10007f034013c0610007e03c41a00cc06182e016a0a905301e40d2049ff07083681860c105c02c0138040ff070830417c0b80580280081e20e106f0360182060dd06a81840bb7807c02000fe079034015c092038ff077033c18c0c105d028412408e045013a000ff07b03b81820be05d02e016009204501f80814806401a00b0050027812400f4e06701dc0dc057028013c02e00eb003800fe07103081600ae05001068032418c0c404401e40e2069d505e02e016a0b205200d3e41e20ec07083401600a90387602ec1600ad05202300590007f83841b80d004f81824c0b7057819806c02e013808800d0007c83d81d00d505c02540f17007801fc0fa071036014006002f8003f41f20f607402d4152078b803c00fe0710340140082030017dc01e008003881ac0d00500187e03c01c80cc05e02c015a0a404601b00591b021008802400a003001222061c140c3,0x18e018b1183317dd172b16d415ee15b21576153a14c9143f13e91392136312d8129c1246120a11991102106b10150fcc0f760f050e940e310df50dac0d490d0d0cb70c2c0bc80b640ada0a910a2d0988091808b5086c083d07cc0742069d063905c8055704f4049e043b03e5038e031d02b9024801e40173010f0085002e00170000))) else (if page < 24 then (if page < 23 then (0x36815e0ad05582781380920455201fe0f907883841be0c305802bc0e005802b81400920088003fc1dc0de05f02ec1600af04701f805d4006001f408203e01c00c00414e06701b80bc057028013c09202fc305682940680288c830010004101e00e0060020ff070837019e0c10500183c41bc0d0067830c15ff008003c81d80e206e03601a00b005001c00c3841be0cf06181fb781a00c3047013be01b00d506182d013809802a0067a01700b705802bc1520a40145e01f00f106d03601860a9050027013207d03b01800b005401c4601f80f807403601860b004c81d80b805802a0134082038014006402c008b803c01c20dd06a830c0f2068028013b841be0da06782e81380920456183000420199602b00d804d01e00c005a024f807883701b00c303001500339c0c302b812408ffe0e106f830c09df00d806182f412805401ade01f007d03c81d80d005801c78830c1520880247c83541860a90247f837819e0ca06301bc09d60068832418608003c81840ae009fd06d030c1820bd04f4001fe0da06182f01700b00204b815c07102780f805e0268d81c80d406603201080457c0bc05302900fc07c03c41da0e006703301900c304a02000e406603081780b005402780e004001700a802000d4c066030c0e406c03301700a004f0248054018006c304a015008a03400e005400d6007603801aa0d006182000fa06102c01400414c08003b81d00c305801c00b8050022003377087c1b40c304a015006801500300131c184797830f0c12805401a005401a0068003f41820be05802b4140040a003fc1f80ee074030c1600ac04001c00700208003f01dc0e806182c0158070f107703a019a0b005681c3fc1fa0f107703a01600ad0385041f00dc061826010007602c015007002000c8023701aa0d2062030c0f207502a006402bdc0de067832818c04eff078835c18604ea603d01ba0c303f81ec0ea07203301900b805402800d003c01900a801ac60f406181fc0f607503901980c805401a00780320150036182500a803400e005400c00499c4ca20706e835418607903a80d403c01900afa835418607903afc036018609403a8153e01d20c3034fc03601860b404a0153601a00c6062030c1100488c03d01b00d5069031018609802c015007002000c8023fc1fa0db06b8354195f00dc06c030c0ea054a0030010007d02080e005a020,0x1afa1a9719d8194d18e91878183c17d81782173916a21666162a15ba1557148b1398131a12b71288122411c11185114910f3108f105310170fc10f500f070ea30e4c0df50c8d0be80b850aed0a6209e209ca09b2095c08f8086007fc07a60743069e062105d8059c04b603f7039402fb02bf0276024701fe01a800f600ad00640000) else (0x2000ff07c830c18209903881000637107e03c01c20dc06182000e806102c00f3841b80c303e81c40dbc20d806182640910007c83a01ba0d806a82e01520a004c81e0031b00d00618264091560a7035819c0c303d81d80e406e02f015c0a805002300580097107e02000fa07403601700790006183041700a003e80f406bf00d806182640fa07502a4001fe0dc06182e013206002a0102e00f0070830c10007f0340140061dc0de065031818604ea403841a20c303401600ae0500047f83e41c20d8061815b6018607903881a6e00f007083741aa0c304001fc0f206802861826410207903881800a9c20ca063030c0fe071037813805ddc0e1067832818c0af0277f83841be0da05d027012408aa403381900c303401600ae0500046c030c132071028c001fe0f107403401860b0038013b841ba0d50618133c418606102f815ec00f107083741b00d5061826410006102b8066c00f107083741aa0c304001840b00570280083e01b00d506181d40a801900afc0360186071034f603441780b005682900590007e83d01860be05c02d016009802a0100033e80d806182d013005400cfc83841b00c906182a7f41ba0d5061830417a09eb803fc18607d030817c0ae050a483380dc05e028013c08c02fee068032818c0c3047013bf41f20e106c030c0a95606b01d80c205802b813c092016d806181c40d2029a4032018606802c015c0a004f0047603341940c9062023009960070035418608003e81840b00570280082c20f0064030c10007d03401600ae0500180022c00e006182bc10007103081600ae0500107a03801b00c304001840b005402800e003201600478830c09c02ef1077833c18607ef906a830c0e2069014c001fe0fd06d03041740b805a82c01380920455801e20e006181840b805802b8140082020f106182bc09df20c305a82640a9860c105881a7e41aa0c30308147fc1a00ca063030c11c04e8003fc1b40c305c02d416009c0205c01fe0de06181f40c20500274001c00dd06d030c1700b5058028013805c0270103f81c00da06b030c1820a102f013a000da06182f81700b50580102300d506182d412a058010006402c008ff07883bc18602e,0x18ea187917ee17a5176916d1169515c91565150114ab143a13c91380130f12c6128a11ff11a9113910e31080100f0fd30f620f260eea0e520dba0d570d1b0cc50c2d0bd70b8e0b380ad40a700a1a09d10960092408b3085d07d2073a06af060b05dc05a0055704bf0434040503c9039a035e030802970233018e011e00ba003c0000)) else (if page < 25 then (0x5201f20f1074830c0d005802b814009e0088003c41b80d806182640c1e20d806a830c14409904302100f80608804001fe0fd07883a01a00c305801c00c20200045201e20c806181a00b005702800b80112805401a007003501680a4011fa0f106c035418609903053019806c02e016c0a004f0268033d81bc0d8061815a000f107703601aa0c305802800fa06d0307f83f41ba0da06a830c1820b8058028013dbc0d806903181860b704c815bc41b00c304c8123e01d20c304c8227f01d80c005a02c015a0a404e023007802cf1077830c0fe06fb003c41c00c304001840b80570280127c41b80c305681f40c205df106e030c15a04c8003c41dc0e806182c00fa06df1074830c0fa071036fe03e41e20d50618304168080036017007002800c7e03ec1e20dd061830417a071020fe03ec1e40f107503741820ba0388107e41e20e906180a3e41e20e106d030c18209c04c81c0082031b003c41c20dd06a830c10006102b8140092020e106a830c0fa071036df02000fc07883a01a00c304001d00e005c02681040790007c83a01b00d505c01f40ea0358003fc1c20df06d030c1820b805802b414009c8003f01f20f107703401980c305d82bc15606c034012407803801a80c3c418607f03881befc0fe04001fc0fa06e03301900bc04201f008803c01c009002a580fc07c83c41c20cc06182c015807001e00d4061700b005201e00e006182000fe07903681a00c204d0185c02c00fd078038018609c04c82000fe07903601a00c37007f83f41e00dc06183041700a004e02000d0050fd061830417a02cec06e030c099860bb05682ac05dfa0da0618270132071018ff83f41ba0d506183041780b80580283fc1fa0da06082e01600a004e0248114040e806182e01600ad04400d0051860c105e82b4069fe0c306082e01600a0038810007a031fd81fc0fb7c07e030c10007f03601980b803c01a80780392c06182b00d803c01800900195606b030c0ec07203501900bc05a02c015c0a804900b6182a0092009dd061830417e09c03f81c40df6007002000fe06102e015c0a0049dc06181f40e206dd8066830c132048a403fc1be0d806182e014009f03401600a004900c52013208903401600a00490235801ec0dd06c035c1a40c606182000c205c02b01400410007c83741aa0c305c02800e206900c5c01fe0fd07803841b80d8061830413809904a82000f80680284001c20de06e036017c0a004f825803d7008003f41ea0f0070837018609904001f40d0050de06181fc0e206f,0x1cbb1c301bd91b5c1ab71a3919d5197f190e18d2184717bd175a171e16e21658161c159e1548150c14a8145f13bb134b12ce1292120811701127107510040f6c0e860e4a0d7e0cd90c270b750ad00a940a650a2909d3095608cc0869082d07b0078d06f5069105df05b0054d04dc04a0046403bf035b02a9022b015f00e1003c0000) else (0x7e03e41e00e006c03541a40c406183041700a004c82000fa07103401840b005702a01400920350185201f80f006e030c0d005802b8140098008f9070030c13208003e81c40d006102c015c0a805002000c7f01f20f0070836018609904001a00a8049fc07c83c01b00c304c82000c0054024c001ee0c105c02dc1600a705001030c1820bf05b81c4063860c105f82dc05df20f006c030c132054020ff83e41d00e106c02e016e0788003fc1f20e806c02e016e07899030c17607201d00d8067d00d8068032418c0c404cd001d00c306002e016e09904001fc08203c01a80c0041f20d806182dc132056f606c035c1a40c605b82640adf20d806182040e2054020d001d00c306002e016e08804001fc08203801a80c0050020e805c02dc1600af0548220051700a404602200fe07803801b40d806182e016e09904001a00c204d024810406a014b803c01860be05b82a410007d0340140061dc0be05b82c015e0a904700ba000f907a03601860b803881a4093fc0e006f836816e09904b817a000fd07a03b01780b0056827813809204602280f802cbc05202300f9061826410007903501a00c805802b814009a04901c00d404001900a7c83781b00c305b815ae00f006182000fe07d0340140061fe0d806182dc132056be053028012807e03601980c306002a010007f03881b00b804902080d40390006c030c14007f030017c0af1c02e013408203c00e80525810007b83681b00c306082e016e0b405802a414009c04c81b009a03c0180062000fc07c83d81e00e106e83601aa0c305c02000d005002080d70c0a8037,0x1253111310880fca0f400ec30e520e090dcd0d770d140cb00c590c030b510b080aa50a4f0990092d08200795073206c1065e05ac049f045603e5039c02a9024501ee00ee00220000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1635 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8918 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x120100010124001a010000010200000120020102019102000021000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8919 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8919 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8919 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8919 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8919 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8919 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8919 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8919 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8919 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8919 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8919 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8919 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8919 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8919 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8919 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8919 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8919 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8919 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8919 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8919 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8919 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8919 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8919 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8919 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8919 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 35, refAt (1600+i.val)<8919 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1635) : refAt i<8919 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<8919, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1635) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8919, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1635
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c703448078403aa02ef00e98076403c60281016680b3c04c20a89013182fb4051208d10506808bc11ba06d1046381d9403de0ca7064f83234066a05bb036a82ee40bf6062b030181b3c0d2600fb007e80304018a008b0040812240cfe01b7035782eac071a0957032ac305c0ec5038d864081dac0912076503bd825cc12e2038d048a8241c171e03cb81248091c0ece03bb81e380f92071b0691033381a3c0d920765033b81aec0eea0373034280dd40cb6077b0361832040ed606870352825cc0d3609750351825c40d2e096f034a8264411ea076101ef80f74078e096b01e580ebc0cfa07670213810a40ce6024700378092c0706038d01c080eec0d3e066b035f8197c0cc606a70337819521757076b04cb81d6c0eae076105d5406de0eaa075900d8806dc10d90bb983b581de40ed20c9f03bd82f4c185a026105068224c0eb6075705dc8252c128200fb049680324196b05f1030a4329e0872043f007d81d8c18d3008b060bc20b414a10bb983bd82f4c185a0261011781d94141a0779044981da40ed6099703ad81d5c0ec20c9f02dd82af401f600fd0064802040912061502f882eae125a03eb01bf8109a157b045f02a840f66023a077d016981de40336077b05e282f4c1902076b03ba826441326097304b781dfc158e0bed055582af40eda094b021c830140c9e0c8d023a8305c17d60bb9024d828bc065202ef06128228c113e089b03b181d940ece08f9023080ecc06160ae901e1808b40452055b01ec82eac0ee10c2583be81dec04c20c9d011581d8c0eca09a306124305e0eda094b03bf81df40ef2019b05e282f4c12e60971019580bc405020279016a80734038e01b300dc805d410a6089103b983034024e09d50577825ec096a0769018582434180f00d5024d430160eda043904a581dec178a0bd305bf82fac09260475023881e040ece089b06474300e0ef20c1500da82dda17d7077b04318256404c2022b03b242dfe0eda043904a581de40efa097504b880bc4050202d500e682d7c0eee038105ff42d7e0eda08f7047a825cc12e207610532806cc0372049303b982484121a04b4855ec1de41556077b05e281df417a6075b03ab82294112601c7017780a04059a02610053802c40166022d0114808ac0ed2076303b881d9411f203a704ab826e40a0e04f9047f82a5c0a870941049640b4e0ef6011d05e282f4c1902076b03ba825d412de094d016981db408720543027f818fc098a04c301b88271c05e20c0305f58218c113e0c3302484271e12de077504ba827140ed20b03064081dac0eda043904a681df411ee08f503b08271c033602cd016a802ac015a076304ae826f416be049284e3c2c0c1902076b03b6810e4129a077d047b823d40ec2053d048d82484138e049105118124c05aa0abd05afc299414250543816981db40ef6011d05e281df417a60c8103b581dd40efe0ac705f68150c0c6a053103c082f7c05e2099f050cc064c13c302a9016a4267e12ea097106344150e1902076b016981db40eea011d05638140409ee097d028181dec0efe0c4905f6810e4129a0bc503be82f4c0bde0493048c8271c0a85097d83ad81d5c143105ef83bd832040ed6077501308099c16be024904cf4150e0efe076d03be80cac05e2030b016682fbc0ed209d5022e802e40922038b84ae81d8a05a7077b008e82f140efa0bd3064081dac0eea097504b8825bc114a09e1027f82714098a04c3058181da406e200a701c5818a40f020be9017880b4c155202ab81558329c0eed038b83be8029c0ef608a504a682f1417a6075b03ab80e2c1126019b016680b9405e2026105f48300c141a078105f5803ec01fa00c90244818440bde05f10496821bc06fe0519060240e2e129a077b05e281df417a6097504b88150c0a7a090f048a8246c1242097d057081dcc16fe02f1016980b34032609c703bb80e2c17ff05bd026a42dfe0ef6075b03ab8098404c60be9011780924048e078103b281d9c0a32050d024082dfc07c909c780c980694138e077685f5c1dec17a60c0705f481e0213c3077b045282534023a0bc503be82f4c1902076b03ba81dfc158e0bed06248140c04c2032b017880c2c018e076901b98221c059a019300d2826de136e07768443c02c401660763047c8270a0aa3075b03ab8256403970a19024e404760ef60c8103b58110c196a076d008e8191c04fa077900e582fe204fb0c8103b581dd411ee08f503b080d8406be035b050881e040b4e023782d9817a20397076d03238252c172a0769064081dac08860775047b823d41766077f01ae80d7c06ae023705f781e0417d60bff02d9805c409fa05e9048c8257412b20a09025e81d8c0eca03990416800e4107200a9002f8019415d9011d865a81db412960c8103b5832a4172a0769022181dec17a60775047b823d412ea096f060b81dbc16960ae5057f82fd417f20c1102a881d8c12f60a09045181dcc02e20781055a80cac06a2027d0140804740b4e063902628124c092204fb023982d12023b077903b9806cc0efe022900d58072c039a084904438223402390171831782782023b077f03b981db40f02024100ac8047402e20c1f019c80354197b0477024d4305e196a076d064081dac1952044303bd82f4c0eea08f7047a825d412de0cbd02d382ecc0c7204c503bc8326415560505027d8142414120c2d065f81e04182a028101308098c045e0c1703b28256414490cbf83bd8110c0eda0639064c8252c1322099303ad81d5c0b6604750614817b40bd20497048c82574168a055701bf81be407350cbd865a81db412960c8103b5832a408860b9503bd82f4c0eea0991047b823d40efe0cbd00c6832fc042a0baf05f082e4c0ec608f901de80efc14aa03b303b3832ec0c8a062f03c0806d416ee0ba9060a82244155601ab04da830c4083203db024d42dde0ef60243044d8079c05020a8f057782ddc0ee50cbb865d81792197f0c8103b5832a4197a018d03bf832d40eda094b05ca81da40886077b05e981dd412ea096f065f833041989) (ReplayFast.packedGroup 3 0x1ef80e48098404c60a0d0618830e40f020c8d00d9806e4169207728062c0f6405a6077b008e82f1417a60c8103b581dd411ee08f50282813ec0a120a090616803140eda094b021c825f403de026102fdc08bc0eca038d84ac8117c093501ef864081dac0eea04fb028481db412fa097504b78132c0982037303b481de41556077d00cd82f4c050201cd056d8214c03de062b03c083054066b01bf04cf407be04e2076d021c8252c0efa077900cd82f1417a60b7f02498027c15d900c583ba825d412de03d902658130406e6076901ba81b140a12077b027d830b411ea08f70282828240d3a02d303bc82aac0d5a011d03be8066c0d6606d905e281ad40d9a0bd30355832040ed6075f04bb8224c014e))
def a0 : List (Nat × Nat) := [(98,0x7803741b00c304c82000a8049), (142,0x1f20f006c030c132054), (184,0x7f83e41820b805b82c0140040), (219,0x46818606102f815c07401c), (229,0x4001b40c105e02e016e0b0050027012408a), (247,0x2e01600a403f41e00e006e03601940c606182dc13208003c81c40d006102c0140060020), (283,0x8003fc1f20f406c02e016e078), (318,0x10007c83601860b804081c40c2054), (341,0x1b00d2063030c16e09903f81e40ee056), (361,0x7803841b00c304c82000a8049), (410,0x6c030c16e09903f81840be056), (453,0x618304162028), (454,0x3f41820be05c02b4140040), (477,0x7702f81760b005782b411c02e), (485,0xc305f02ec1600ad04701c40de04f), (492,0x7e03c01b00c304c82000a8049), (673,0x3681740a104e026412408a), (680,0x2000da06183041780b805b82b414009c), (759,0xb804001e00e106e830c10007903601a00a8050), (765,0x1fa0c306082f81700a003881b409a040), (810,0x4a01860a80388124070024), (1091,0xd806182dc14009904a01e4082039), (1214,0x1b40c306082fc16e09c), (1231,0x1bc0d806182dc132056), (1243,0xd806a830c16e0b505002640ac018), (1251,0x17808003e01c20dc06c030c1320800340150092040), (1264,0x17807c02000fe07903a01a00b0057), (1292,0x17807c02000fe07903a01a00ae049), (1374,0x2000fd06d030c1820b805b82b414009c), (1455,0x2000c305c02800f2077030817c0ae040), (1467,0x2c20f006181fc0fa05e02b814009202f), (1493,0x3d81b40c305f02e81700b404e026406c032), (1525,0x170078030c1820b104001f40d0050), (1535,0x6c035c1a40c605b82580ee056), (1537,0x3c01c00c304001fc0fa05c02b814009202f), (1538,0x2000f807803801b00c305b826410007d03a01700b0040), (1539,0xc105f02e01600a003e810007a035), (1547,0x4a015007102480e0052024), (1554,0x5e02e00f8078030c1820be05e82dc10007d03401600a0030), (1588,0x12805401d40e204901e80e006a029), (1619,0x5002500c305c82dc13208003a81c409204101c00d4060020), (1626,0x8003fc1fa0f407602f017607c), (1629,0x8003e41d00d806082e016e0b005382800f0040), (1630,0x6082f01700b7058028008003f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24b0259417be0ef2019d041581dec114a08bb01318098412e6096f0114808b4191e022b057781dc40f02076503b9823fc095a024901238243c1242076705bf812040ec603e30297c02bc032303b50029400ee0ef2089104ba825c4038e019103bb816d418150029847a823dc018a09db03bd81dd412ea096f03b0800a4138a04c3056a81da415860949049882b84116a003b03be82f14070e0ac70581802b4034a082b016680b6c05ce02f1001282164111e0891013082fa40eda09eb05fd8298417ca0a12801dc1dec0052097504b781dd4098608f5047b8031413b60ad5049882b84116a093304a4827140ed204c5064081dac176605ab03bf831240076076d0322810ec09220bef049082e4c15ca0beb029e8067417f9003b83bf81dec116a097304b882294111e00c70052800ec04c2026505d782f840ec6044102a9832cc0f02026f81218090417b5004785ec81dca007702770195803ec0206030b0322810ec01da01ab024e800be1242053c8014c1dec0eea08f7047a813f415a60a09045a800bc0efa0bc501c3814bc0eda002905ef817bc006f063503c0400a6018a07750280800bc130a077b0569823d411ee04fd0504822d4070e052f03b681df413b601a5041582f1409fe077f027b8140c1322099304b8825bc04da02f1013d809c404f2003704908246412ba095904a981d8c0ab2076503b3802e409520839016680b3c14a2012700a582c3c051a0287001d82b0c0052017d043181d8c0ebe097703aa81d6412e2005304e08011c102201eb00908231c0272011e801bc09bc04f6032b064081dac0eda042f04be8253c0efa077f047a823dc14120775054182a0414fe099504c88265c1562049b03c08116408ba044b03b280c2c061a0839058780a34050e02fb017b80be402920ac303ff8203c0fa2080903fb8044413560783040681e1410160789040281e341002079103fe81e540ff6079903f981fbc0fd607e703f181f7c0fb607d503e581f140f7e07b903d981eb40f4e07a103ce82224006d0985847a823dc13b60b6703ba414be0ef60bc503be823d411ee00c504ed82294111e00b3013080fce04da02f1013f40e1e0ef60bc504c88264c12e2096f03b782bfc130a0ac102ac409fe0efa08f5047b8276c0eea082b00d2800f6004a0bc70166400be0ef608f5047b81dd409fa0a09045a813fc0efe0ad3027b814040a0600c504ed832040ed6075b03ab825d412de002f03b68253c0c8a097d021d8124c092e0921043182e4c15ca095d04ac8254c17d6076303b280cac04f60273013f8036410720061002f80c2c061a014b0474800e4007a05ab0475823040ed204c101f9829b4076e04290215816dc0b6605b501c3824ec0f020a13029f80644036a0c1a81dbc1d9c0ec608f704c981d840093004901db400be0ef608f5047b81dd409fa0a09045a813fc0efe0ad30062832040ed6097304b882294005e0baf05f081d8c08820553065981e0417ba0265054780904048a0c0103b381dcc0a5e0afa85eec23d411ee09db03ba82ebc0ec60b4b064081dac17c2044102a980474032a0cb303c0807fc040e082b0447813fc0efe04fd050482b4c0a06075f04bb81d540eb2097504b780cac06a2026d01378063c0b5204c1064c8179c15860b830298816dc004a0011060082ee4019e00f1019fc29f4067d0bb983bf81d7c12ee075503ac8321c171f0a7d01864063e11ea08f704ed81dd40ed20abf05df4047612ea097103bb816d409b2053102f2400be11ea08f700628276c111e077b045281dd409fa0a09045a82b4c1902076b04ba825c412de026101368063c0b5204c1056180474169607630057820a40037002500178006c15730777055ac16d402a30389026a404760eea08f5047b8031413b6097504b78063c0b5204c10561832040ed6043503bd813f4141208b5045282b4c04c202790135809ec04da032b0447813fc0efe04f702808140c0ebe099104bb81d540eb2075b03ab820ac023a0b830012802bc016600a503b182ef4024a012700888043c10420811014c826bc019a00d103b28255c074e0407054380fa4107609150483824b40296085f00a881dcc0a2a0b6884d7c0c2c05a7030d00f7c23ac052d018f83bd823d411ee0775027e82824116a04ff03bf8031413b60769055c82efa023b08f5047b8031413b6088f03bd822940eea04ff05698140c1902076b04ba825c4032a01a503bb816d409b20531008e8063c088e0435056c82efa031f077b047a823dc09fa0a09045a813fc190605e902d481da2023b077b047a823dc0eea04fd0504822d409fe0c8103b5810ec144e0c8303b4403160ef6011d03be8031406c20bdc8062c1dec023a0bc503be82f4c1902076b03ba826441326097504b7803140ede0aff05fa82fe40ab2091f04bd81de4087e077300c780b4c138a04c3056382c0c0ed2037100f781db40d1202ef0178830d40f0201bb04d78193e10b201c88169c32040ed6011d03be8264c0ef60bc504c88031415fe055905fa8247c17f2077900c781dbc12f60773021f8243c15ca0bd303ba81d6c0eae0aab05bf81db405a602810327813ec0a120c2d061482ad40f01064f864081dac0ef60bd3006282fe41326011d05e28264415fe055905fa8247c0ede097b03b981df40ef2018f016980a0406520ae5048782dfc0eda043f047a823dc18220a0903bf82fb404520c05013080c2c1846064e8169c1de4038e01cd0448806cc05a50b7f83bc81dec114a089300e380a0404c60ab501248091c15b7078104b5c1d9c07b30481064d4063e031e019f0169c26f40eed00c583bd80474178a077d05e9832040ed6077504ba825bc05a6077900cd80f64018a09c5026182c0c0ed2037100f781db412960439034480b9c05de02f1061a81e04186e0a0d0618830e410b201c9054f80cd20d13076d021c8252c0efa08f7047a81d84059a02d50055802b40ec6095d04de8284c05520a6503c0818ac092501ef83bc81dec178a077d05e9825cc12e208a504498029c059a02e7017780bc403dd) (ReplayFast.packedGroup 2 0x78d84b9825bc0452022d01158266a0f130c8103b5823d411ee00c504ed800a40ef60779045d81dd41556003b01408229404c6026100ec807541122097304ba825c412de07610415806740bde0a1102d381414141a0bbf026082824086a0ac30117800940eca00af023281d8c12ae03a701ee824541222090701e182dfc076607730322c1d9c0c6b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc8103b5823d411ee00c504ed800a40ef208bb03ba82aac0076028100ea8224412ea097104b781d8404c2078903b782d2c0ec600af041481e34142205a7026082b0c0035) (ReplayFast.packedGroup 0 0xc97064b0509803dc00220bb883c4c16a414720768800dc1dec114a))))
def a1 : List (Nat × Nat) := [(13,0xf907803741b00c304001a00a8041), (20,0x1e00e106c030c100054), (23,0x4001c20dc06c02c4140060), (27,0x101070830c18207e), (29,0x5801f20e006e83601860b704001700a0019), (30,0xbc04601f00d806a830c13008003c81a00b005401c0080032008), (35,0x3b81c20ca063030c15e04e), (36,0x7302b81500a7051021805e029), (98,0xf006c030c132054), (142,0x1f20e807083741b00c305c02dc0f0056), (168,0x7b03601ae0d206302dc0ac017), (199,0xbe03e41c20dd06c030c1680a904c02000a8041), (200,0x2500b705782a014e06801c00c0052008), (247,0xba03d00f607803a81900a8034), (311,0x3841940c606181fc0e206f), (319,0xbc04601f00d8061826010006802a0124070020), (361,0x2f817407e03d010007d03c01d40d806402e0150078034), (415,0xbf03f810007f03e81d80dc066032010807c02200f007002400a), (451,0x1f00f00708360186048), (475,0x6182b81500a7), (492,0x7f83b816e0b005782a411c02e), (505,0x5c41f00d8061826010006802a0124070020), (663,0x4a016e0af054029c0d004101800a4032008), (759,0x17009403c01c00c305b82000fa06802e0124082019), (794,0xd0067832818c08e03881bc09c02f), (802,0x1a00cf06503181860ae04701c40de04e), (805,0x5f023810107f03f01e00e006b030c10c08404001fc0d8066032017009a04101c806402e014), (807,0xb0038010006102f01600a0031), (836,0x17807e83e01b00c305b82641000740340160080035), (964,0x5f01f20f506e835418608003e81c409a041), (966,0xc906181f40e206d), (1205,0x7f83b81860b705802a411c02e), (1218,0x3e01b00c305a0270130054), (1239,0x17c0ba03f01e808003e81e00d806402e0150078034), (1370,0x7c83601ae0d206302dc0ac017), (1372,0x7c83601a40c606182dc0ac017), (1389,0x77030c16e0b005482380fc02e), (1471,0x1e00e006182dc1600a904702000d005c02c014009e041), (1479,0xbe03f010007f03e81b00cc06402e010807802200f007002400a), (1500,0x5f02380fc06182000fe06c03301900b804d02080f003c014)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35901b281db41422077903c0813fc129e0475026182b540a7a093304908125201b30c8103b581dd4194a076d0323810ec04fa077905d98253c0efe035d01ab81e040b660171023a8289c1242095d04ac8254c092e053d03b280edc127200d90214800a612ca046a800dc23d411ee00c504ed81dec1902076b03ba81d7c12ee075503ac825d412e2096f001481de411760891000d81df4178a019f00fa8271409860b0303b482b0c015a02cd016d80bbc004a002b00e4820bc105608230412821fc0ede0811025382d1c003a07770498c0e24002d01f5801481de411ea08f700628276c0036077d00cf81dec178a0891045d832040ed6077503b082aac038e028100fa81db40b9e042f03258098404c609310508813ec0a1205050506825f41412022f03b28256413d7076503b68116c0eb6075705c28126c0c560913052981e0407be02430617424c60ef6002903bc822ec00360bc5047a823dc018a09db03be8067c1122077505558071c05020c8103b5807d40b9e064b013081db405de01d5064781e340f02076f023a809fc193a08d1805c81d8a0c97076d02178218c1146089f044d81d8c0eca076701d9811c40a5105cf8585824d4130905c383b481df41322099703bf816c6051e05b080fac0a0405de01d5001481de411ea08f700628276c0036077d00cf81dec178a0891045d81dd40ebe097703aa81d64114a00b301308098c151202cd016782c3c11a20285046e82b0c118e002500f5807b61046082504084006e11ea08f700628276c00520779044881dec11760c8103b581dd412ea096f000d8131409860ad502d3824bc1266077f0609807d40eda043b02e78067403da0b930248805c4093605c303c0811c40ece089b054780a04175201c900df831ba0b9f076d057282bfc0aa705cf0248407b61902076b00fa81db40876077b000d81dd412ea096f02628169c0efe0c130261823d411ee00c504ed82b54125e0931001481de4112208bb04b98067403da01ab03b8812bc1242097900b881dcc0f0201bb012082b8c0502026680f6c00a40ef208f5047b8031413b6019d0415807d40eda077b000d81dd412ea096f02628169c0efe0c13026182b0c138a07690448822ec038e032900ea80a04004a026105f5802a4113601ed03b3407d60ef6001b03ba825d412de04c502d381dfc182604c3047a823dc018a09db056a824c4158605ab04e281da4005207790448822ec1902076b04b981d84114a00c70052807d404c20baf03b182d2c08820553041580674142e0a7300128297403560107002c81dc401f60aed0110c12bc123603bc80fac1dfc11ea08f704ed8224412e6096f0195809b4061601ab03b8812bc1302076f0415804f6033a0024800dc1dec00520779045d823d411ee00c504ed832040ed6077503af825dc0eaa097304b782aac0076032900f38006c0eda043b043a81dfc0c960baf05c981d8c169605530103807fc140e0bbf04f5816ac04ae02290116808ac15de022103b881d940ee60507027c823fc12fa04ad048f8246c02e2049b057481e0408c203b300dd80c3c0ece02f9017a82104118e015b00fa804f2140f002903bc823d411ee00c504ed81dd40ef6064b05d781d8c1696019d04158154c0036076d05c982f8410ea077f064081dac087608bb0555800ec03aa089104ba825bc0b5204c1064c8179c1706062f02da81e0414260c03000a81d9c0766047104f7c27bc078109eb832581dec175e076302a98006c0eda0b9305f08031410ea077f064081dac11ea08f704ed800a40ef208bb03ba82aac00760281019481da4177e05ab0185803540f42062f03c0807b41383076704cdc226c151d01ed83b181db41902076b01d9811c403d907a183b6810ec0922049902f28245c08360ae88325c03140036087503bf81dec0c9607a10480c1e340edd0875864081dac0eda043b047a823dc13b6077502d3813ec0a12063905df825f4170a045b0409c2474092d07a1801481de411ea08f700628276c033a082b064081dac0036076d021d81dec117607750555800ec050201e304b9825d412e2096f03bf82fac0c9602290116808ac15de078d03b881d940ee60bad027c823fc0eee04ad02da8136409aa091f00de80e1402e205268325c1dec00520779045d8006c0eda0c8103b5823d411ee00c504ed81dd41556003b014081dfc17d6043b0194809841146089f044d81d8c0eca076701d9811c403da0529822c8279c122e049a80f6c1dfc1902076b03b6810ec11ea08f704ed81dd40ed20bbf02d580c2c01aa049b024c8245c0b9e0ae8800dc32040ed608f5047b8031413b6002903bd81de4117607750555800ec03be01d300ea80ca41122001b05d781d8c1696044102a98081c03fe019d0294807b40b4e0505050682efc19320a090301808bc0eca05c184ab80e9c07ba091101de407b611ea08f704ed81dd40ec60b4b0415832040ed60441045281d7c12ee075504b9825bc0efe02290116808ac15de022103b881d940ee60957047f812b412360ae901de80ecc074e03a903b381da4177e08410063802940b56085f004d80094061e0813043a823cc0007000300f68231a0a53001b03bd82ebc0ec60553064081dac0882077505a582f84114a08f5047b8031413b6002903bc822ec1556003b0140809940b8205a7027d832640bce062502da81e0414260243012283004036a0767029482544076609010503417061902076b047a823dc018a09db001481dec0ef208bb03ba82aac0076028104528099400360baf03b182d2c033a0553022082f8412e60971032581dc409f2079102d4832640bce05c102da81e0414260243012080914180201b503b381dcc0a520799848081e5612f204b283c8c1dfc0ef208f5047b8276c0eea076905df816ac14e5064b83bf800a40ef208f5047b8031413b6077503bd8006c175e076305a58067403fe020704158154c1902076b022082f8411760aab001d8075c03aa03290448825d412de078905df81304193205e705c182b0c0b8205b500128192c0f01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11103b28217c1022000700fa80014015e00b5005281d8c0c8f076901abc0e9c04fb0465020040016108601d500f08009c01fa001100388001203eb0765047a81d8411ee0a1103ad81d5c0876063904ac8117c157a061504898294c018b096d01ef4006e0ef60c8103b581dd411ee08f504ba825bc0ec200c504ed8006c01b2077d01b180d7406c2) (ReplayFast.packedGroup 1 0x2c20ac09be0a130264832040ed6075f04bb81d540eb20761009380494175a026102f78098c02360a11027d814240a0a0a0d0504808bc028a))))
def a2 : List (Nat × Nat) := [(1,0x8c03901a80cc064026010805802200e0034014004), (2,0x1700b0852025011007c83c01c00dd06c83541900c304c025010c08404001c40d005c02c01500a004902080c0040019), (13,0x780360186054), (20,0x3f017a0b405982b013803c), (98,0x7d83b01780bb05802b411802c), (108,0x1f20d806182040e2054), (158,0x11804c01840920380100064028008), (246,0x40808402200c8048014009), (250,0x1f20f407603681860c105b82700f802c), (272,0x74037019a0ca06202e01600a90520230098028), (318,0x7e83d01700b50568290128034), (427,0x7e83d01700b505682a4128034), (660,0x1820be05c02d41600ad0548298080028), (681,0xf907a83a41820bc05c02c0140040), (728,0xfc07c03d41e40e405a01f40f2035), (736,0xec07402f01700b505682a4058028), (737,0xfc07c03d41860b4), (743,0x3e01ba0d806182d0130054), (803,0x7e83d01860b805682a4128034), (805,0x1860b705a81c4080031), (968,0x1f80f907003601860b404c02000d805c02c01500a0041), (970,0x3b819e0cd065031811c04e), (972,0x77033c19a0ca06302bc13e04e), (976,0x4001f20e806c030c1780b705801e0080028), (1033,0x4001820be05e02e0162040), (1082,0x7e83e41ba0d806182600a8040), (1128,0xc305401e4072019), (1152,0xc303e81c40da048), (1176,0x11606b82dc0ac03600f005c024006), (1229,0xb803c00fe07d03881b00a002f), (1248,0x170078030c15c07f03e81c40d8050), (1269,0x7e83b01b40c305f02e016a0b003881bc08002c), (1271,0x7402f81700b705a82c01520a604b025406c028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7790448822ec09be0a13027581dbc09e20c8103b5825cc12e20a8f01098083c042a0763022080f3407c20781054f80a0404ca02410121809140ee6076704a880ecc120a03bf048d812ca07c3062502d982a42079b001b03ba813ac0ede077b02778139409e208f5047b8276c0ef204df0509825d40992096f0002812fc158608a505478084c0ec601ff01038083c10560891045d826541322077f05d480ca403aa0281001280994014a03cd04ab81d940ad200cd0618806ac140d03cd847a823dc0036077502778276c12ea04c904b780014097e0ac3027581dbc105604f1027281de4112204df050981dec1176077f05d480754004a00a503b482294050202650194832040ed60a8f010981d8c088201ff010380854041e099504c8825cc079a0a0700d581dc4186205690110c0e9c11fe022081e6c23d411ee001b03ba813bc13b609750264825bc000a04bf0561813ac0ede082b0278813940ef20891026f8284c0ef608bb03bf82ea403aa0025005281da4114a02810132832040ed60a8f010981d8c0882021504ca826440eae097304b881d84019a00d103b280e9c153603bd01e080fa412360909048880ecc150e03e103b3812bc079a0707052182ed2036b0775047a823dc003604ef04ed825d40992096f0002812fc158604df0509813c409d604e503bd832040ed6076100da828440c72062f0506830c40c1e0b778117830ca0c5f08f5047b8276c0ef2089103bd822ec0ede0a8f01098083c042a0b9303b18018c0f020a9f0140809940486062e8547c20ac112208bb0130809b4050202790016807240c8f01770093406d6000a08f5047b8006c0eea04ef04ed813ac0ede082b027281de41122077b045d8137c142604c90278832040ed60c1305d482e9c050202130107808541726026503b18018c0f0201b505bb818ba000b08f5047b8006c0eea04ef04ed813ac0ede082b027281de41122077b045d8137c142604c90278832040ed6076105558071c0502000503b6810ec0c8e0a11027d814240a0a063904be82824151e0b6705c98256404c2022f03b242d9e11ea08f704ed82e1417810a8f847a823dc13b60c8103b58218c0c960bc08323c1db4087601e300f381dec0ef208bb03b7825cc12de06470114808b404560aef03b881d940ee608ff0256825640366011705d68246c04260215012b82a3c0ec50b31842081d9a0c8f076d021d81dec0ef208bb03b78191c10c608a3044f8226c0ec6076503b380ecc08e20921010a82ba414c703c1048b82424142f049b01e8c0f4407cd092183b380a0403c6077b05d68099c0ee6090502bdc15ec07c50647814081dec0ef208bb03b782e9c04ca021301078085417260763003181e041806062f865b82b8200c7043b02d9818bc0bd5000583ba8006c09e208f5047b813bc13b604e503bc822440ef608bb05558071c097604eb03b7820ac09be0a130264832040ed60b2f054182644132608a500028084c041e02150103807fc0ec607ff040181104100e080103fe81fe40fea07f103f681fa40fca07e103ee81f5c0f9e07c903e181ef40f6e07b1050b8298c09f6050902828282400c6022f03b28191c0c8b0a8303eb81f3c0f9207c303de81edc0f6201d500f0823d411ee09db0540829fc014a00250013803ec001a000b0009800440182078303ce81e1c0f0a078b03c781e4c0f2e079b03d181ea40f5607af03d281ed402a709290035c1eec0fa207c103ec82cc200c708f5047b828240ed6044103bd82294050201db00e98079403c209db0448822ec12e60971013282d9c17b2035703b2820e41452014b04218054c0ee600630490825440c89006384218110406ae0765045281d6c0eae0bdb020081014075603e90031824b400d6076701d9815ec08ff047f01f142f6e088208a503ad81d5c0c0604670229817ac01fe092d02d98121c15c2078085ecc075403c200a500128023e011e00fa85b3c1dac088208a500ea8078411ea08f704ed82a0414fe099703ad81d840ed200a500128009c01f600fd00068002c00fe00150009800440186078303ce81e1c0eca078504ab81e2c0f1e079303cb81e6c0f4607ab03d2824a4090e03eb05708109c0b6607808531c285c1902076b000d81dd409d6076f03bd800140426076302208085409ca0779045d823dc11ea04df0509813bc13b604f104b9825bc0ec2077f05b3808a4045a022b057781dc40eca0773047f812b412ae01b3048d8298c077a00a505e3c0e9c0ed10b6783bf832040ed6001b03ba813ac0ede077b00028084c0ec6044100ff8081c041e08a50278823d411ee04ef04ed813940ef20891045d82aac038e02810194812ec105604df05098132404ca000703b48281c168f00cd006881d9415f703a702004281e0efe075f04bb8281a142f0c8103b58006c0eea04eb03b781dec000a021303b181104042a020f0452813c411ea08f702778276c09ca07790448822ec155601c701408132417260a17027d814240a0a063904be828240bd605b303c082b8404ca02290506808bc03e90ae181208090c048a077303b382b0607660ab1848280f8a142f000505c9832040ed6001b03ba813ac0ede077b010981d8c088202150278823d411ee04ef04ed813940ef20891045d82aac038e01e7026f8284c12e6096f03bf8285c04ae02290116808ac15de077103b281dcc11fe04ad00d98045c12360a8f80ac80efc10820a6181d981d9a142f077f064081dac00360775027581dbc0ef60005010981d8c088201ff01038083c114a04f1047a823dc09de09db027281de4112208bb05558071c05020329025d820ac09be0a13026481d7c12ee0265000381da412a6076500668281e135e030b018680a8411ca08eb04634254e074e028b822c81002000f077f047a823dc13b6077904488071c03aa032903af825dc0eaa075900528031c14e60025001380c340516000d0009823941361000583bd822940eea001b0278823d411ee04ef04ed813940ef20891045d82aac038e028100f18076403a604bb0275800140edd) (ReplayFast.packedGroup 2 0x4c904b780014097e0ac3027581dbc105604e503bc822440ef608bb026f8284c09e2076101228304c14220a0d0618808bc0eca03cd0307817640bb6062503c082a7c03aa00250057802940ec605c103b441196122203dc81e6c23d411ee09db0232811a415a1024583bd822940eea08f5047b8006c09de09db04ba8132412de0005025f82b0c09ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x76b03ba823dc11ea097504b7813bc099209db0002812fc048a076d021d806d410c6089b032581d9c15a204710497824cc0935024583ba823d411ee001b02778276c12ea) (ReplayFast.packedGroup 0 0x161902))))
def a3 : List (Nat × Nat) := [(2,0x3e41e00d906182000e2054), (3,0x7e038018609804001bc0d806603201700b0057028010406a008), (49,0x3fc1f20f4074030416e078), (53,0x32717a417403a), (71,0x2800c005a820008203801a80c0040015), (169,0x32717a413e03a), (272,0x74037019a0ca06202e016a0b005682a4098028), (325,0x7a03041700b50568290128034), (486,0x3f41aa0c305e82b4130095), (488,0xbe05e82c015e0ad053029411c02e), (496,0xff07e83e41d00d505c02dc12a078), (562,0x3b01780b0056829011202c), (575,0x7702dc1600af053027c11c02e), (701,0x6782f81600af05302380de02e), (802,0xc9c161061830013809804001600ae04101a80c0040008), (803,0x2900c8034017c0b0057028012402e008), (1168,0x5841e00c806182f81600a604001b00d005802b814005c008), (1193,0x7a03041700b505682a4128034), (1291,0x6082f81700b005782b414c0a5050023808002e), (1328,0xc305b82a414e02e), (1329,0xe806082f81700b005782b41520a6044810005c028), (1368,0x3b819e0be05802bc14c02e), (1376,0x77033c17c0b705802bc15202e), (1392,0x6182f816e0b005481fc0e206f), (1405,0x7a02f01700b505682a4128034), (1432,0x6182b809e00f), (1443,0x1e80c305c02d415209403e810407a034), (1459,0x4001fa0f406d030c17c0b805802600a8040), (1467,0x3f41860c105e81c40da04d), (1507,0xc305682a414a034), (1516,0xb0830016a09804001600820350180080032008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77903bd808fc155601c700f1813b40ede020f001581db41902076b021c8252c11ee08f503b082eb40ee606c90577817ee142204fb02848141412fa05fb050441b260502001b03ba8139c0ef6023f001581db41902076b00da832e40502077b000281df400360775027681dbc041e04e70122808fc1902076b00da8218c1146089b03b181d9c07660920811fc22ec11720779027181dba0057023f03bd822940eea001b000281df4048a08f7047a825d412de0761001581ddc09c204db026e8276c0ef2076f0447802cc041e082b01e6806d418260a110506830c40cff046900928050c038e062980ea80bbc03f90469847a823dc13b6077d03ba825d412de01310173807f2079b08f5047b8276c0efa077504ba825bc04da02f100fec0094163e02cc8015c08fc0eea001b000281df4048a077b03af825dc11ee08f503aa81d6412ea097104b781d8400560c130508828341862022f01118089c0eca046904ed8223c0166062905868083c042201fd03b781d8c09c608fd054e8297c14b2077904bd81dcc036601c900ea80bbc0cfe082304128204403d608c7015280b4416220289025f81da4079a06c381d380f720cff08f5047b8276c0efa077503af825dc12ea096f001282b0c097e0b1102d680b440ed202a504e5809920c53000503be823d411ee046904ed802cc111e002b03bd808fc0ec20c13050882834186202270111822940eea001b012281d7c12ee075503ac818a40ef201ed0178819fc059e0823041281a3e055a03a880f6c1dd40036000503be809140ef6026301258075405de02cd0588807b20497077904b9825c4174a024b00e4419fe04da02f1014082804004d0629800281df411ea08f702348276c0166088f001581dec047e0761060982844141a0c31011781d94114a0775000d8091412e60971027181dbc1056062f013182fa40f020629031c82c44059a02e705d681dcc0ca3051305a4418e611ea0761047b828440eea097504b7812fc079a060e8317c20ac04da02f1013c8009c059e062580be8049a08d308f503b0823dc0ef6023f00158304c142208a503ba8006c000a077d0122825cc12ea097104b7813b409ce037d03b781de4097e020f044982c440b5a0769005380b3405de02f105d28072404c6024b83b3806cc02f701b9012582f9a0057077b0452800140efa001b03ba823dc11ea097104b7811a413b6088f00158083c0422076f03b18138c11fa0a9d03bc806d412f6028103b9806cc1341002b800281df411ea08f702348276c0166088f011f81dec114a0775000d8091412ea096f0130809b405e20281016680b3c162204bf0561800940056082b00bd81dbc09c601c903bc411a6047e077b045281dd40036000503be8091411ee08f504ba825bc0ec204ed027380df40ede0779025f8083c11260b11013080bc4050202cd05d48029c142205ad03b44091609d201a103bc408fe0ef608a5000281df40036077503af825dc11ee08f503aa81d640ec204c703bc822ec112601a105558071c03aa02ef00f180a04036a0245050881414141202230113808fc0eee04e1026e8276c0ede00b30107820ac04c602cd01678009c024a0127046e80a14104202578088826c2047f099103bd822940eea001b026381de41126000503be8068411760aab00e380a04036a08f5047b81d84048a0a11028282824044e07ff011781d9404460509017780754097604b9064081dac0ebe097703aa8264c0eb2097104b7808fc13b600b300f682c34041e021100fe8095c0ede0a5f03b18200c11fa0a9d04bd811a4104608250408807ac118e02a5016880a240ed205c1821880d5a08d30b2f0403820040ffa07f903fa81fc40fda07e903f281f840fba076303be823d411ee09db00598079c05de01d5064081dac004a00270234810c4086e064503b4411a611ee001303c3800440ee6076303be832040ed60775057480ef4076603a703b381da410820b13055080b4203db08f5047b8276c000a077d03bd81d7c12ee075503ac8098c059a02cf046e80a94118e01eb015080a5403da0265847a823dc13b6075f04bb81d540eb2002500138003400260810811fc1dec114a0775000d8131c0ef20893000281df4034208bb05558071c050201b5047a823dc0ec202450508814141412022701118078c05de04ed03b78083c08d20763000281dec0eea001b026381de41176077d00d08224c155601c701778078c11ea08f703b08091414220505050482294050201b501118089c09da076f0107811a41326099102ad8098c045e0765064081dac0ebe097703aa81d6411f2043f04ab82ba4077a026501d980e9c0cc6076703b4802cc1056023f016680494024e02890088812be023609b08234c1dbc0efa075f04bb81d540eb2082d005880494024e02cf00888046c023203a98152826c204cb0c8103b5810fc0d16077b045281dd4003604c703bc8224c000a077d00d0822ec155601c70140806d411ea08f703b080914142205050504808bc0eca0957047c8264c132204ed03b78083c0ab60263035a81a6409c206a7033b8089c04460a0d035d81a740a1204fb036880bbc03c206ad0354812ec0cba06b3025c81b140d9a06d9036181a1c0d4a0973034d825d40d460971034b825bc0d2a075f04bb81d6c0eae066f057480ef413ae03b301d380ea40cd6067d03b381a140ed2066705458091c0496023f005381b540f02069f03b981afc059a02cf058e80a240b7601b902918231c0d9206af0496807c410e205f1023d8115c195e06cf031181a440d1e067f031581a4c01fa06510034819ca048b077b045281dd4003604c703bc8224c000a077d00d0822ec155601c70140806d403b20c8103b5823dc11ea078d04ce82bbc0ede025703b9817bc191e024703ae81e040ece04e102408284c193a0c1905d3406d6000a077d000d81de40342077b045d832040ed60775047b823d412e2096f013280984161a020f010881dbc14be0763026e823f4142604a50487825ec0ee60a4301208092415b50005800d800140ef5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba5054f8072404960a1103b381e041136062b013182d7c0da302f1016a4180e1326099100028006c0eea04ed03bd81df40ede020f02ad8139c0ef2023f001581db41902076b021c8252c06fa0245047b823d40ec20aab00e380a040d92082f042a820b40742076304ae80efc08320c9d024d8124c0c060a108364c1dd40036000503be8091409ce) (ReplayFast.packedGroup 1 0x411c208c0efe05c306098192c0369082383b6830d40c56046382318125a0e0f077903b681df40ef608f7047a81d841752))))
def a4 : List (Nat × Nat) := [(2,0xf9078030c100054), (21,0x1e00c304001500a0041), (189,0x1940c606181c40de06102f815c09c02f), (218,0x17007803801860800360150060020), (246,0xb803c01c00c304c02000f806a03401900ae05402800e0060020), (254,0x2f011807c03701aa0d2062030c13008003c81a00b005401c0080032008), (287,0xd906a830c0e2051), (290,0xd906a830c0f2059), (293,0x2c00e006182000e206f02c015c0a0020), (299,0x3901a80cc064026812408a0420110048014006), (306,0x23010206182600b005701c00d4040008), (468,0x3c81dc0d4066032015c084022009002800c004), (486,0xb883e01b80c304c02000d005802a00e0040008), (561,0x8003f41820be05c028013a040), (564,0xa483e01b80c304c02000d005802a00e0040008), (599,0x3901a80cc06402b812408e0420110048014004), (736,0x7e83d016e0b505682a4128034), (765,0x1ba0d506183041700b7051028010c08403e01c40da040), (769,0xf006e830c13208002b8150040018), (786,0x2900c803b81a00b0057028012402e008), (788,0x16107c03701aa0d2062030c13008003c81a00b005401c0080032008), (791,0x2e20f8064026010007903401600ae05002480e0040019), (796,0x10007a03b01b80c305682600f8054), (808,0x3fc1c20cf06503180de04e), (831,0x3e01c00dc06a83481900c4061826010007903681a00c205802a014009a04901c0080032008), (839,0x1e40ee06a032015c084022009002800c004), (865,0x7602f016a0b005682a411802c), (868,0xf006e830c13208002b8150040008), (872,0xb883e010007903b01d00d0058), (899,0xb003e01e00e006a830c1700a004001d00d005802b8140080020), (1041,0x5c01fe0f807a83c01c00dc06182f81700b705002000e206802a0140080020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23f001581db41902076b009d81284093e017f00a58006c0276049f0250823d40ec208f7003a8284400b609db001b81de41122013f03ba81dec047e002b03b6800140efa0c8103b5806d415120a0d0618808bc044e076500f682564087a00ad005c8309a029708f503b0823dc00ea0a11002d8276c006e07790448820ac027e077503bd8006c047e002b03b6800140efa0245064081dac050203cd054f810f4015a00b903c081da40ec6047503158116c12ba0498809dc23d411ee005b04ed800dc0ef20891041581dd40ef6001b011f800ac0eda000503be809141902076b027a81344099e013b00a58098c1146089b03b181d9c04c304370125c0ecc02f3047102114052e0036005b03ba800140efa0245001b813d4099a08f503b0823dc00ea0a1104ed81de41122077b011f800ac0eda0c8103b5825cc04960c0100ea8078c0f020b05023a8052a02770281013c8072402f20126803ac23d411ee005b04ed800dc0ef20891009f81dd40ef6001b011f800ac0eda000503be809141902076b060982ea40502007505f5806d40942049f009d400de11ea08f7002d8276c1056013f03ba81dec0036023f001581db4000a077d0122832040ed6076102718253c006e08590448809d41422063f00e680bfc04c200ab013382834085e042d05d6830c40ed2013501178145e15da038b859581d9205ff077d0178809e415520be505d681e0416a60540813ac23d411ee005b04ed800dc111208830448821640eea077b000d808fc0056076d04a78138c1056013f000281df4048a0c8103b581d7c132a097703aa8264c0eb2097304b88312404c203510178809e417ca0125009382eb40236011903b982dc40f0202a9055480b54039a028d01438330c14fa01110408807ac118e023b01a08145c163a0b690482815fa006f077503bd8006c047e002b03b68253c09c608f5047b8016c13b6082b009f800140efa0245064081dac0ec200370508807340c5e046905d68099c1146089f044d81d8c0eca0767021b811c414d5026783b981dec12e60971013182fa40ca2078080e6c1db4087a00ad005c81da40ec6017584ae827c2006f077503bd8006c047e002b03b68253c1902076b0624805d417d6026101338228c1136076303b3810dc08e204930570800da02eb077503bd8006c047e002b03b68253c09c608f5047b8016c13b6082b009f800140efa0245064081dac0ebe097703aa81d6406a2026d0178809e40c5e01250093810f4015a00b9008d804640ed2076304ae827c41986010f00888204403d60175023a82aba02eb077d03ba81d7c12ee097504b781e04055202d5058880a1c097e08c705c180bdc0476017701a0404fe11ea08f7002d8276c0eea077b000d808fc0056076d000281df4048a0c8103b5825c412de0761026381de411220aab00e380774027e0b0d0107808441726076f03b1810dc11fa0ae902528275c0766091f04c0825ec0ece0a0903b98226c16820a43023b81e34045e049b061982842027f0775000d800140efa0245047a823dc00b609db026381de41122077b011f82aac038e02ef025c800ac0eda0c8103b581d84027e076f00e68284402ea04fb02848218c1146064b04be81d8c0ed20437005682f04059e062b015481e02039b0775000d800140efa0245026381de41122077b011f82aac038e02810177800ac1902076b03c6806d40c96076900dbc0a3c036300ad0166404fe0eea001b000281df4048a08f5047b8016c13b604c703bc822440ef6023f05558071c03c601d5001581db41902076b03b0804fc142204fb0284825f4029604a1024f805d402ff0863009d405d611ea08f703ba81d84142205050504832040ed6050903bd8006c047e002b03b6813ec12fa000503be8091400b609db026381de411220aab00e380a0404c60a8900da82834045e022703b2807b412b2043d0056827ac0ed1014b847a823dc13b6082b03bc822440eda077d03b581d6c0eae04f5009381344099e017f00168009c001e043d005c81da4084e0763022d80fa412ba0a53024d404fe0eea001b000281df4048a08f5047b8016c13b604c703bc822440ef6023f05558071c0502002b03b6832040ed60beb003a81284093e078d00da804ee1146089b03b181d9c086e0ca0803ac23d411ee09db04158078c03aa0779044881dec09ea012705d3805fc0c96002d00138003c0ed1005b83ba81dec0036023f001581db4000a077d0122832040ed6097504b7813b409ce037d04a5810e40ede020f03018214c10b2005b025f802ac050200748055c1db40ef608f7047a81d8404c60261060982844141a0c31011781d9412b2045f04fa8126c0f0204710578401d60efa0b1103bd81dbc041e077903b6823dc11ea07610178809e4059a02d5009380aa414ca017503c08073400ea0a1102d6818ac0ed20493005580e2a00eb01ab0618818241985005b83018216410a6077b000281df400360775027681dbc041e023f001581db41902076b021c8252c048a08f7047a81d8400b6028105d3817ec04c1005b83ba8006c09ce07790555812e40c06088d042c8212410a6084f03bd800140efa04ed03b78083c047e002b03b6832040ed6043904a5809140ebe0977047b823d40eaa075903ad81d5c12e6097103b0828bc182a01b300dc81e040ee60b1d023a815e40aee0263019580bc404f60275013c80494024e011b008c805d405aa02cf004f823540ed200750504804441022005b0114808bc14220765027d814240c56095904ff4016e0532013f047a823dc141201b300d881dd41556076d04bb81d5412e6014b009d82314052a005b030681814092d007583b981db40eb60757027c825e416d2090d0481829b413e9005b83b381d7c12ee01eb00198231c036e005b017f801d4114e030c8301c006c0eea04ed03b781c1c0d92082b030141c1e0ef6000503be8006c0eea04ed03b78083c047e002b03b6832040ed6043904a580df409ce0245047b823d412ea096f03b0812fc16220707017780a0405aa02a905328208c0f01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc3101178089c0eca01ed04ac8117c087a00ad005c802ac0ed20763048981b0a00eb08f5047b8016c13b6001b03ba800dc0ede04e303bc822440ef6023f001581db4000a077d0122832040ed6099104c9825c412de076105d482a7c03920a1103c0806cc03720475031581dcc12f60b69048582424121a04930252810dc0ab1003783ba81dec0036) (ReplayFast.packedGroup 1 0x4ee0ef20891009f81dec047e002b03b6800140efa0c8103b581d84036a0a89060982844141a))))
def a5 : List (Nat × Nat) := [(27,0x3c0186080034015c0a8049), (45,0x1e00c304c82000ae054), (58,0x5801e00c304001a00ae054), (85,0xb803c01b80c305c02dc1400800340140080030), (157,0x5c01e00e006c8354186098043021010006802b8150060019), (159,0x1e00dd06182000ae054), (186,0x3f41c20c105c02d4152040), (188,0x7b03041700b7057829812c036), (216,0x17807c02000f2074034016006a019), (219,0x17807c02000fa079034016006a019), (230,0x7e83841860b703c8100072019), (293,0x7b03041700b705782a412c036), (304,0x3d81820b705782a412c036), (307,0x1700780384186080034014009c030), (383,0x17108003e01c20dc064030c14008003401800b00570280124070008), (453,0x10007e830c1820be058028008002c), (651,0x25010007e830c1820be05001c409204001c00d4058008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x641064081dac11ee08f5027e828240372076902d482e540bd205e304ed816cc0b6a0549041581e0414260763061f80654015e01b30134406e611ea08f703ba813f414120503002b81db4114a00050272806d411720bb303bf831240c820c8103b5806e404d20c3f03c0816cc196605e902a482b6403db00a303b1406e60eda00c70452800140eea02770195803ec0f1200a306278178a00af000503ba81394036a064104c4832040ed60961021d8253c00ae073703a582b14035a053c80dac1dbc0a8e0afe802bc253c1902076b021d8001412c20775027282ecc0efe0c4903208262411ea075b04ba825bc1172005705628124414460171023881e040ece089b0121809a4065601ad02628130c0a7a074900d7827140db6093301bd406be1902076b021d81dfc000a077505ca81da417de037101858317408d501ad864081dac0eea0501027b825f200af08b904a7832040ed6043b0002819040eea04e504c4823dc11ea07310391814f4155a001b04ed820ac035a019500d781d8c06d600af064081dac0876000504b08253c0c8207750272826240e62053d0280813dc12fa049d047a823dc09fa0a090556822941766077f062481d6c0eae01b30134802ec0eca083901b68248c1086093d042f829b4125a0057057c81da2036708f5047b8276c0eea097504b780cac04da07890583406be1902076b03ba8253c000a06410272826240e62053d0280813dc12fa08f5047b813f4141208a5021d825841766077f062481524196605e303c081e2415c2003880d6c23d411ee0775027e82824114a04e505d981dfc189200050320832040ed6077705f1816d40a1e078102f481dcc0f120241001cc0cac04d1001b84a7832040ed6043b0002825840c820775027282e540de20769000d8028c0ec608f902a482774138603bf020f82a4200370b9503b4800140de20c8103b5810ec12c2094f032081dd409ca09890398814f40a0204f704be8127401b608f5047b813f41412072b05568229411720bb303bf8312418aa082d03828006c04d200bb03b2831d400720839050d402ee129e075b03ab8310c089a0781049680904006f051503b94006e000a0705041681da412c20c8103b5825f4093a00db045281dfc132e075b03ab81d8406560271018582be414a200530042824b40dfe03eb01bf810aa000b0c8103b581dd40ef6001b0002800dc0436077d0272813ac0992077903b780d9c06b6021503b68018c0f010037800281dd40ef6001b011f832040ed608f7047a81d840176077902738131c09b604e502748138c006e09db050981df40ede086104298223c06ba035901b281db41422078100e6811d416e2077305d6804d402fe042f021b81da40ec60c75028b405fe0eda0493024b82bb402af045b03b4402ee000a001b03bd832040ed6077504c8823dc11ea099303b080d8406ce035f01ad80da40efa076d050881e0409de04eb0264810ec00c6047504ed8155c12ba00ab824c8016e08b60bc0801bc00140eea077b000d808fc1902076b047b823d412ea096f03b08139c098e04db0272813a409c609db050981df40ede036301ae80d8406b20365041581db41422078104a78073408ea0b7103b982eb402620135001282b0c097e05ad03b482bb409260495021b8117c00570763063a81d92000b077503bd8006c047e0c8103b5826441326000503be800ac0eda003703bb813740ede020f02ad8016c10c608a3044f8226c0ec6076503b3810dc07660471053180efa00b7005b04c982644000a001b03ba800dc0eee04dd03bd81df40ede020f02ad823d411ee04e104ed8136c0ef20891011f800ac0eda0245064081dac0ec200bb00da8304c14220a0d0618808bc0eca0959009f810f40172013b00558052e0ec6091701de404fe11ea08f704ed81dbc10560779044881df40eea097504b7819fa027700ad005c82dd20177005b04c982644000a001b03ba800dc0eee04dd03bd81df40ede020f02ad823d411ee04e104ed820ac09b607790448808fc0056076d0122832040ed6075f04bb81d540eb2097504b781d8404da02810139809e4079a01c700e480494024e043d0056802e4117a076903b18257402760a1102d6812fc170603890410821fc002e001d00d782044102a0111040d830c4035a00bb0506821e41839013b83ba81dec0036023f001581db4000a077d047a823dc006e077702708276c048a005b026d81de4112204dd03b7820ac041e03cd005c81d8c12ba00ad03b4832040ed6043d0140807241326099102ad8265412e6097504b78304c14760c31005d815a40c12045b0300817f4097e049901bb825f40a3e0a1c805dc1dc40ec6097304b78088200b708f5047b8006c0eea003703bb8138413b604dd03b7820ac0ef6000503be8083c09b607790448808fc0056076d0122832040ed60aab00e38075405de005b04518226c0c96076303b381da4086e03b30238802b4004e02cf01c4801d60b7a0422802dc006c0eea003703bb81374000a077d012281dec0ede020f047a823dc09c209db0415808fc09b60779044882aac038e01e3009380494050201d30015832040ed6075f04bb81d540eb2097103b0806d404c608df002d828440a0a0a0900888051410be0157040e8293200b7028103bd8098c03b202ef03b6825cc12de022905f58323c15de022d011581dc40f02077303b2823fc08ea02470124812b4193a0c2503b38247c121e076304fa80f8c01760190801bc1dd40ef6001b011f800ac0eda000503be809141902076b047b823d412e2096f03b08016c13b6013f001b82c34041e021105c981dbc0ec604e3021b823f4077e0779054e8275c07660891048f8260412f60767050481dcc11360a4300d98304c045e01c9050881d9403ba045f065e82d02006f013f047a823dc00b609db03ba81dec0036023f0015800140efa0245064081dac12ea096f001b81dbc09c607790448801d403aa02ef009d821540c9607690056807f2027700750140823d411ee005b04ed8006c0eea003703b78138c0275) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b5045c82ecc0efe0c490320832040ed6094d063e81bec04360269061f81e041966054902c881d8c186200a300d582b6204370c8103b5832a4000a0c7d05e6806d4031a076d04b781dd412ea09c503b48031c04ee0281007d82b8c0146091103b180e6c13be0549010ac107c0bc901b9802b81db4114a000503ba81394036a08b905d981dfc1892) (ReplayFast.packedGroup 1 0x45b0ac3007d82524020e0221809e814f20437096f03ba8139412ea01b904e281da4098a005703b682294000a))))
def a6 : List (Nat × Nat) := [(2,0x3c0186054), (13,0x7c83841860c104c82000f00710340150092041), (21,0x94030c1580a803400e006a008), (27,0xe106f830c13e04e), (28,0xbe82000e206e03601a00a0030), (43,0xf9070830c18208003881a00a8020), (45,0x10007e83d01860c105f02f41700b004c0150080019), (58,0x6b82f81700b705302580ee036), (85,0x8003f41e80c306082f81700b004c0150080019), (93,0x100070837c1b40c306082f41700b005682700e206f), (157,0x1860ad05281e4072019), (159,0x1f00e006e032018609804001b40d005802a014009a038), (165,0x3a01860b80580290142028), (171,0xfd061830417a034), (191,0x9404001fa0c305f02e01400710248100070008), (214,0x1c20dd061830417e054), (215,0x17c08003f01f20dc061830417a0ba050026412a08003a01b00c2054), (217,0xb883e41ba0d8061826010007d03881600a804d02080e0040008), (218,0xf90788360186048), (220,0x3e41c20dd06182e010007803881a00a8020), (246,0xc30540104072035), (266,0x10007c83a01b00b805b829c12e078), (269,0x3e41c20c305c026410007803881a00a8020), (272,0x23010007083701b00d005002600920380100064028008), (278,0x8003841b80d806a83401860c004e826012a08002481040780380180080032008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750238811dc035a078103b3830fc1136017304ed8069c047e04db02748284c14ca027301a880d4c04d202cf0609807341421027384d280ce4038701c302a04071611ea08f704ed81dbc1056078103be82aa408d20353016d8049c0672017780bb8009a034f08f5047b8276c0eea097504b78130c12660ad480b9c015c0eda0c8103b58253c000a09610562811c40ece089b023a81e04187e01ad0324812440036098903ba825d412de04e705fa81314158e0bd304e38181c08be02f1061881d94045e0268802bc006c0efa0005064081dac0eea005704308216c111e089303ae8139c18e6007f04438029c1591007f83ba81d7409ce001b05638140c0efe0bed06248001413120bf5045281df41902076b003f809a4187e022703c08323403260117016680cb405ce030b06068031c159209c2803fc1d740efe0bed03be832040ed60775019580bc4061602cd00638064c136e0768802bc22940036077d000281dd40ebe0977047b823d40eaa075904cb81d8400ae01c500d3808fc09ce04db02748138c13b60a1303b7802cc0c5e082b02348049c024a0bad008d80464172e07670113809a4182602390469828441862063b00888088c045e081103b2807ac0c7208c70588816b4054a02cd03b482c8405b602f3007d803f4004e002500648038402e6007f030881e040be602828113c1dcc12e60971012a830fc16d60b1c80d3c07140036077d0002826240eea08f7047a825d412e2096f04e28130c1606076900538069c13b60b5705618067c059a02db0012820bc10560b0880d3c006c0efa096f03ba8071412ea09c503b48029c000a0ac7031d82c0c098600570452826240ebe097703aa81d6417a60bf504a6831f406e2054503a781bec03360745016680b9406a602e7017780bc401f600fd00e78030c01920765062d8157c034e061103a68098c0f020c3f0071809a406820a5b01118089c054602a7059f4098e131e075b03ab8303c145501c5802b822940036077d0002826240eea08f7047a825c412de04c702818140409fa04f70569813fc1412077f045a8086c0ed201c504ed802cc04e6076f057282bfc094e059102a68245c105e09110138809a404c6019f01364098e000a0c3f03c0823d411ee09db000d81df404c60a6700cb8284a04e30763013b809c401f60b010028803440eca027581d680f7204e708f5047b8276c0eea04fd0504822d415a604f702808131c0036077d0002826241902076b03ad81d5c105601a501f9809a404aa0c3f03c0818c404da02630485824740a66094305b4824b4048e047b05bd81d9a04db0005061f81e040c620255047a823dc0eea04fd0504822d409fe077f000d81df41902076b029a82e2c048e07670240818740b7605b901678284c05de0bc88131c0014187e078103188006c0efa0989064081dac0eb60757029f8299c0a320513049681dcc07d2047b012381d9c048604270215816ec076603b5016781d8c049302df00294090e11ee08f505098276c0eb609a880e2c1dd409fe050305698015c114a001b03be81dfc04360769047a823dc09fa0a09045a813dc0a0204c70002826241902076b04b9825c417da0bf504a680dcc110e01c5037b820ac034a02cd017380bc404d20255061f81e04191a0bad0120c1dcc04430513058e407161902076b03be81da40eea0373044382fb411ee08f503ad81d5c1366039901c080dfc105e08f90509824b40ec6019301f480b3405ca02df007d82c0400a200d103b2806e6075a0408802bc006c0efa000504c481dd411ee08f503248253c0e620057029e81504047e04e7026d813a409c6072d04ed8284c0ede00b30415811a4175a077305cb82dc40ece078101218038405520aa9005dc0d4c06710057800281cc4129e064904b0822940036077d04c481dd411ee08f503ad81d5c098e04fd027b82b4c035a053f050481274116a005704ed8173c01660a6d0288814540a320a1303b981e04032e0241015482db200af000503ba813fc12c2094f0324806b4093a0c53006d823d411ee04fd0504822d40efe073104c48131c0a7e0ad3027b814040e5608a5000d832040ed6099504c88264c0eb6075705f682fd40de2030b039180c6c06560269012a830fc0176078102b3814640c4605a50536832140aa9001b864081dac11ee08f5002b8006c0886043b05ad8276a00370057042c8214c10c2000503ba81394036a08b905d981dfc1892064104c4832040ed601b904478224c0036075d029e814fc0e7e0b9506548140c0ed20193006380a3c06160321019582eb404d20773061f82daa03730057042c82184000a07750272806d411720bb303bf831240c820989064081dac12ea096f03b682584158a049100b8806b40f0204c5029e830fc0b56071900e2806ce17e20268800dc015c10b208530430800140eea04e500da822e41766077f06248190413120c8103b5823dc11ea088f04458224c0eba053d05ca8006c14de0503028081da4141200c700d9809a4187e078102d9832cc0bd2054902c881664097a0a3903b180e6406320911005181d8c0ed20c75052881d94008a0c6280d9c23d411ee0a090002806d40efe0c8103b581dd404ee032b013d809c40f1205e902f1816cc0a920c8b03c04015e000a07750272806d41766077f06248190413120c8103b5823dc11ea097504b78015c0eda08a500d9806e4088e0443021a8276c0ed2082b05df8031c15b200fb02818041c09860ad5056182524044101b38002819040eea04e504c4825d412de074b00d9827140986053d036e82ada0367000503ba81394036a073f002b81db4114a08b905d981dfc18920641064081dac11ee08f504ba825bc0a0604fd05048086c0ed205a905ca8130413b603790415802cc034a002500d98041c02620269007e80954187e071f03c0816cc17c6061d0116c2eb416a5021b80638029c051e0ad680dcc015c0eda08a5000281dd409ca01b505d981dfc0c820989047b823d412ea096f00dc827140986076900638086c13b6082b0052808b415a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb704528001413120c8103b581dd41322099305fa82534087e043305e981d8c0ed20b0b041680e5c00fe04ff031d826fc1606054504498066c0e7602cd03a28155405be02e7017780bc418ea012500e781d9412b60c5b02af8050c0b4a074701344015e0036077d0002826241902076b03ba823dc11ea0761002b81db412c2064904a782b140922) (ReplayFast.packedGroup 1 0x14380d281d8c10520005064081dac04fe02cf002c804c4055e0053009381c0c0841007f800d81df400ae))))
def a7 : List (Nat × Nat) := [(13,0x3e41c20c304001c40d0054), (43,0x3841860b804001c40d0054), (63,0xe106c030c13208003881a00a8041), (93,0xbc83f810007f03b01b80bc03e), (161,0x2f00f806c030c17c0b2054026012c08003c81c40d005702a014009204601c00c0040019), (187,0x23009802f81600ae04701c0080032008), (211,0x1b80d806182f4130054), (217,0x7e02000fa07403881b80d806802e0140078030), (220,0x5e02e016a0b20568250068025), (225,0x10007083701a00a003f81800be057), (226,0xfe07c03701900c304c02000ec06e03401600ae05402800f8070020), (269,0x3f018008003e81e40d805c02080d4060020), (272,0x3fc1dc0e1067832818c04e), (275,0x1e20e106181c40de04e), (278,0x5201fe0e106f832018606802c015c0a0008), (288,0x3fc1dc0e1065031818604e), (289,0xd60618278130097), (292,0xbc82a00d003801800a404c008), (305,0x5201fe0fd07d837c1b00c305c028013806802c0140092018), (310,0x170070837418608003881bc0d006102c0150070020), (312,0xb883b01860c005a82c015008c04001f40d004101c00c0040008), (313,0x2fc10007f03841b80d005002000fe07903b01b80ae03e), (314,0x7602f016a0b00568230058025)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x775000d81de415560893045d8027409e601c700ec80bbc03c204ed03b7813bc0efa08a5064081dac059a0271021980bfa04e308f7047a802740eea04e10509813bc0efa04f3000d81de415560893045d8071c05de02cf0157813b40ede0aa903c080b34050201e300ed8076403c204bb025c82294000a0c8103b581d6c0eae0761013880cac06b600fb007e8122406ba0a11027d814240c4e0467020280fa4125a094101bf8108c06c203a1041582eb40ee6056b01b1c148c0c3903618417823e406bf0bad05cb80eda06bb08a5007d82c0401a20765020080e9c075a065481adc0abc0f0208a5047b823d40ec2096104a5829940c66049d022c8116c18a6076503bf8188c0456035982b7809a2065708a5038980246012200fa8138c2294000a0c8103ba823dc11ea076103b480a3c142204fb0284814140c4e0a090138803ec01fa00c30064802040eca0279013fc157c0c29009d83ba8006c0ef20aab0449822ec000a08f7047a825c412de009d04ed80cac0efa05cf00598067c038e01d50177809fc059a076f05878261c094e035181bc820bc0049032b847a823dc013a09db03ba8006c0ef20aab0452822ec000a0c8103b5806d40076082b00ce8078c050202ab005980294015e076903b1816a40a920447000d81de411760005064081dac11ee08f502f18179c0c5a063702da81e040efe0a13061f809a40f1a0aef05ea40aae1902076b03ba81de4155608bb047a823dc13b6003b00ea80784000a01b500ce820ac112608a504ba825bc004a0ac30260816a4099605ab03b481dfc14e600c7003f803ea013b0775000d81de4155608930452822ec000a0c8103b58319c013a077d00cd8071c03c202ef00ec80aac016e0433016680bfe194e07688155c1dd40036077905558224c117600050633802740efa019b00e380ca41902076b04ba825bc055600a70059802c40ed2076301b9823e4137204c1058780e741226091f026581dfc0452030b0066803440eca03a704f38104c1535022984b9825bc047202290179c12b40ee102ab83ba8006c0ef20aab0449822ec000a0c67004e81df4033601c700ed80bbc03c208a5064081dac11ee08f503b080b3c059a0b0f058882fb406e60371050881da409f605050504809c401f600fd0061803240102076502af809ec0f0206270141c09e40c29027b84ba825c4055202aa813cc1dac091205bb02f882eaa04e307690452800141902076b04b0818f412960735055e825f40eca049d0061808bc1072044f002f802141755009d80028319c0eea001b03bc82aac112608a5045d832040ed60b950221832a40ed20c5f00f0809c4014a00a70051802740ec608f902a4809dc195607810316832c204ef044303218252c0bc604bd04e1409c6000a001b03bc822ec0eea0aab0633832040ed60ca9062f8078c03c2018d05ca81da4088608930452823dc11ea075b03ab81d8404e20913048e8252c128a0941007d809b4018e071b0061828440eca05a7031b8157c1929027180028006c0ef208bb03ba82aac18ce0c8103b5832a418be01e301a780784179a018d05ca81da4088608930452823dc11ea0761013881cdc0dfa00fb007e8031c0e3600c3038f828440eca05a7031b814240abe061503a8809dc0f0202a9061f80d0204ef0005031b81dd40b4e0c8103b5816cc0ea6026302f6816240c39027180028006c0ef208bb03ba82aac18be028100f180784031a08930452832040ed6026d04b08190c00fe0269012a830fc0f0205b3023a817a40c46049d02658314a04db0005064081dac0eea08f7047a81d8401f600fd0063828440b4e063704fe817a40bc605b302a481e040ec600e10416831da047f0bad05cb401fe000a023904b9825bc12c20643003f808a404560c57062c81dc40eca058f04cc401fe000a0239064081dac0eea08f7047a81d84142205a7027d814240a0a01f5002bc08bc1411001b8002832040ed60775047b823d41312001b03be8015c00fe076d04b081924129e043d021c810bc086e042d04ed81da40ec604950451820a40286023f02638136c09d204e3050981dbc02e6026d04488150405fe0269061f8089c0f020bad028682a5405ce0b4504d181dfa04db0005003f81db412c2094f03248015c1902076b0216812540eea001b021c810bc028604c700b9823dc11ea04db05098138c09d2023f04ed810dc0ec608290451810f4079a0469013482eb4044d0173847b823d40ec20c13011c8284416ee0c3080a1c173c034d007f802b8006c0efa000504c481dd40ebe0977047b823d40eaa075903b082294016e007f011f8139c098e04db02748138c13b60a1303b78223c0c5e082b023482eb4024e012503b982e5c044e011b008c81d9c04d20c13011c8234c14220c31031d80444044601450117820440eca01eb031c8231c162202a5016680b6410be084305b48144c0f0200e100e2401fe0036077d002b802dc000a0775047b823d412ea096f003f8276c111e014304e28130c16060b57056181cc4033e0449016680b6c004a082f041582d32028708f5047b801fc13b6088f000d81df400ae00b70452800141902076b03ba81d6c0eae0501027e813dc15a60a09045a805cc07e6014301348242c123a0533029b8250c04aa0c3f0113824b40f020247023d81d9c07c6040b030e405ce11ea08f7003f8276c00ae0c8103b58006c0b9e043103b1820a40eea04fd0504822d4085e04ff03bf82b4c09ee0501044781df4016e08a50002826240eb6075704b8825bc0ede0ae5057f8129c0b2e059102c482424122202710134830fc044e0781012381d9c090203e501f18102c0c46061d04b682f5a028708f5047b801fc13b60057064081dac003605cf021881d8c10520775027f82b4c111e077f0281822940efa042f010d813f4141208b501f6802dc000a098900d280fcc04d20c3f01368089c0f02024703188299c0ece053f0509812040a32011701218050c05ca02db0173803ec004e002500978033c00260ac3059c4050e11ea08f704ed8050c0ef9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ef03be809c40162076304af823e4014e07690059832040ed60445000d81de415560893045d813cc038e028100f480ca409da076f0270812ec097208a504a5803dc12a603a103b280e0c05fe04fb02848116c0c7a097d024e40bfe003607790002823dc11ea0a1305e6822ec0efe022b013480c2c061a02bd014380a3411ca0185045f8306a04e3) (ReplayFast.packedGroup 1 0x36784f38100c080203ef020a824b4131a0622817fc1d8c11f20769064081dac088a0383017f81d9406cb03a704f380d760826040281adc2d1c0ed1032b8002802740eea))))
def a8 : List (Nat × Nat) := [(13,0x1c20c304001c40d0054), (43,0x19808604201c40da02d), (63,0x3e41ba0c306081c40da054), (72,0x2800c005a82000ea04101c00d4060020), (78,0x6e836018608003881a00a8041), (161,0x3e01b00c305e82d0130054), (185,0x3c41b80c306082f40e206d), (276,0x3c41a00c304601f40e206d), (287,0x2900f1064030c15e06802c015c0a0008), (310,0xa405001f20d8061830017008003c01a00b005702a014009204101c00d4060020), (312,0xdd06182641000710340150082038), (315,0x7c83c41d00dd06c03541820b704c82200f0018), (316,0xff07e83ec1b40c305c02d013809903b80fc06c032), (317,0x3601860b704c81fc0f2077), (319,0x8003f41f40f407882f015a07c), (321,0x10007f83f41e80ec06d030c1780b805a027013207c03b80fc06c032), (341,0x3e41c00dd06c030c1300800388150082038), (377,0x3b01a00ca062030c11804c), (383,0x5f02e015607e03d01ac0c304c825c12808003c81c40d005c02c015009203c01c80d0060028), (405,0xdd061830413208003881a00a8041), (424,0x2300d505a826012a08902c00e0040019), (428,0x2e00ff07883bc10007103601a00a0030), (429,0xf406182e015209403e810407a034), (430,0xf405c02dc16a0a7052025c128034), (431,0x5201e20c806182a014e06802c015c0a0008), (432,0x5201e20c8061829c13208903401600ae050), (433,0x8003fc1ec0ee06782f813e07e), (434,0x3d01700b705a82b415209704a0220068028), (435,0x10007f83d01dc0dd05f02e016e0b505682a414809e04e025012408a04401f8068028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89300608078403aa02ef0286c03ec09d300250273c0234059900c183bc823d411ee09db00d18001406ee0893064081dac0eea01c700e482f340eee04dd03b78049c0182028980128009c071204e28060c1ddc117a077d03b581d540eb20107016d803ec01fa02cf0166821e401820881019b823840b7a0289015bc21b4056e02b28268c006c0ef208f5047b801ec13b6049700d1802741126000501bb822ec093e046903be81dd409a20b11016680b6c004a0027036f8280c09c70005064081dd40ebe097703aa81d64179a0777026e81dbc024e0125040c8208410fe04db840880074002d04d1800281c4c12c2001b03bc822ec1126009d003d8125c093e077d047a823dc13b601a301bb832040ed6077504ca8265c12ea096f03b0812fc15860ad1001282494124e092f049980b6c059a028f0508818f4093a0613023a812860e7205f4824fc1de411ea08f704ed8068c000a037703ba825d412de04c9026f812fc14260ac305e682914004904978002823d411ee007b04ed80ddc013a001b03bc8224c0eea097504b78069c098a04c3056a82b0c125e030103be82c0c033e0495816680c0e05b600248180c001411ea08f704ed80ddc112608a5064081dac0eea01b502d3806740efe002500638041c01f6010304b0810ec0c86071d024e401ee013a001b03bc8224c1176077504ba825bc04e209c5003d81da204e30779000281dd411ee08f504ba825bc09de037d0279813840efa04bf050982c44179a0229850180b3200f7009d000d81de4112608bb0002832040ed60c67003d81df41606019b016680bbc03920bcd00d4c3234133e01bf03c0401ee0eea0975004e825bc0986037500028319c098a09c5000d81de4112608a5045d832040ed6075f03ac832a40b4e05ab00c681dfc17520c13006380784065201df0140809a414e60311007d8040c01320c3f00d481ce4115208e50384823cc00f603030180402760036077904498229411760005064081dac0eea08f7047a81d841556009d025c808a413b601a300e38078c050203770138802d4016600a5005781df40ed2076302758137c1696054900938284c022e0bcd03b982e5c0ece048103c0830fc01c2026904d682bbc0b6e0a11031b82a320903062d0227c16cc0bd502718002823d411ee022904ed80ddc0eea001b03bc82aac112608bb004e8068c038e01d901778075403c204bb0452832040ed600250013809c4072e07690218810bc0ec603f3007d8014c08930817043b8207c162903978195803ec011a008901f981104059a077c8195c10ec086e077d01668024c07e50271800d81de4112608f5047b808a413b6009d00d181dd4155608bb00e380754000a037700138009403c601d9017780784097608a5013881df4059e032b01cb803ec10ee03ef03b78137414260013058a8205c07e6040b847e82d3207e7005103b140fbe000a037703ba80f0c0eee04dd00938049410420b3881e1c001406ee017d000982ce4025d0397819581da404e2077d000d81de4013a08f5047b808a413b601a303ba82aac112608bb00e380bbc059e01d5000280ddc004e002501408078c09760c8103b581d6c0eae076104b081cd40dbe039703b781374142602a9053281e04084e063301f480f0c09f6050905cd40f0e0f020633045282654132e077f03c6809a404aa0c51031140e5e000a06df047a823dc13b6037703bc8068c11760c8103af825dc0eaa07590391813d4024e012503948208410320811058a8007410ce00168195c09c40efa001b03bc8027411ea08f701148276c0346077505558224c117601c7017780b3403aa000501bb8009403c208a5019580dee011a00fa81bbc20bc1056082905a681d8a065708f5047b81dd40ec2027103be8006c0ef2009d01148276c03460aab0449822ec038e02ef016680a3c1422050505048142409f602cf0140812e4114a0005064081dac12c20735031e825f40656076f026e8284c0552078101b88188c0b0e056f030a82ddc04d10371827d81d6c0eae05ff02f88294c1855032b84c881df400360779004e823d411ee022904ed8068c0eea0aab0449822ec038e02ef016680a440ffe02cf00f18075403c208a500028264c1056072300128009c024e008d0470820840206080303c3821f41625027183ba8006c0ef20aab0449822ec013a08f5047b808a413b601a300e380a0403c601d300ea80784097608a50002813ac09be076f0509820ac004a002705d68049400260b97040c81d9c04e20b2d058a8217c10ee00fb0081801fc00e300710134409c6165e0993004e81dd409d6076f047b823d409be0a13000d81de415560893045d808a413b601a300e38078c10560127008c8200c100e000505d681dcc12fe01250140822941322097304b8809c409f60509028282824021e07ff040081ff40ff207f503f881fb40fd207e503f081f740c8a0961003f809a404aa0c3f025981e04121609030635409c60ef20893045d8071c050208a503bf82bbc04d20a7301498001a04530775004e812ec0972001b03bc82aac112608a5045d800141902076b047b823d40eb607570277813cc0efa01c700f08076c050202710222802cc016200a703b181da411f2095f0195808a409f60509028280d5c141207650117820e404d20069023380da6080a03e9049680bfe1282024781bf80e8200d3076503b1803fc00be006101d5801a414c203c28114c0cac000a009d03ba813bc0efa0271005881d8c12be08f9005381da401660c8103b58111400360779047b823d409c20a1305e682aac112608bb02798071c050201e900ed80ca403c204ed03b7812ec097208a503bf80d6c01fe02ff052b80e841216091f04a28250404520269012a830fc0f02048901238165c077e03bd01d980e9c0756076703b280d9e00d20a748123c1e040ed2076303b581d6c0eae036701238101407d2092d04c68262c0c3d024783c081dac12e609710236824ac07d2096902158187c0766052b03b38091c0965036783c081da40ec6075b03ab80e9c06cd) (ReplayFast.packedGroup 2 0x8f5047b801ec13b60377004e8006c0ef208930452822ec1902076b03ba825d412de049700d18127c0efa0469006081344086e048d02478145c004a0027056181b7c09c604bf00e482c440a3f02ef01664145e0ec6077d000281dd411ee08f503b08016405b60c7501668268c0eca0b110505828420183077d03bc823d411ee09db00d18001406ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2a1015c8183c118e02b302b0808ec04d1048f800281cd40ef208bb0449807240e5a0bcd064081dd40e3a033703c080acc0c66061d015c8161c0b1e0b37014a41236000a) (ReplayFast.packedGroup 0 0x8ee11c208d502478040c0e2e0309050880a540c7a))))
def a9 : List (Nat × Nat) := [(52,0x5002580c306002e016e0b505802b011008003781b008203c01800a004000c), (56,0x2e008003881b00d005001f80c005e00f), (61,0x6182641000710340150082038), (78,0x37418608003881a00a8041), (96,0x5201f00e006c830c18009804001a00a805002080e006a030), (212,0x3601860b704c81840be056), (276,0x7c038010007903a01a00c205e02c0140070020), (285,0x2e01600a003d81e80f107003701860c1051021810808003b81d40e407103401740b005602a014008e045021010407003601a00c0044020), (291,0x5c02dc14009f04c8250110018), (312,0x3801b80d9061826410006802a0140070020), (324,0x14808c03641ae0c305b82600d006102f81600a805001c0080032008), (347,0xf603f01dc0e406602d015807403600f007002400a), (383,0x2e016e09f04c8250110018), (384,0x3e41ea0d806182f014009804001c40c205402080e006a014), (385,0xbc82600b00380100064028008), (405,0x2f012806183041720b704001a00b003801a80c002a008), (435,0x12c05601bc0d803f01e00bc05a024), (436,0x1e80da05e02e016e0b504e02641280920450220068018), (440,0xff07e83ec1ba0d506183041700b0), (443,0x78830c032009), (445,0x2800c004001d408203801a80c0040015), (459,0xbc05002500c305c82dc10006802c0104070035018008002a008), (481,0x52018609403b81a00b005702a014009203400e006402e015), (503,0x5201b20c304a01dc0d005802a014009203400e006402e015), (505,0x94030c15006801c00c0048008), (517,0xf1064830c152048), (548,0xc304a015007a034013809402e015), (551,0x8003fc1f20f407402e016e078), (576,0x7f83e41e80f107402e016e078), (582,0x6182000e206802a0104070035), (586,0x7c026010007903a01a00b00380100064028008), (591,0x3e41c00dc06c830c13008002a0140070020), (592,0x1fc0fb07903c41d40da06082e80e2041), (621,0x2580ac04201b008803c017009002800c004), (625,0x14806c830c12c068030817c0b0054028005c02a008), (627,0x2f00f804001e40d005801e80e006a015), (628,0x2f011807c0260100079034016007a03801a8080032008), (646,0x1780a004601f00c004c02000f206802c01040700350180080032008), (651,0x23210007c03701860bc05402000d005802a00e006a008), (655,0xb083e010007903a01a00b0038)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12104638005c0226011f009c821ec0446015b013481d0c10a20b3a819bc23d411ee09db005e810bc086e002503b481d8c1146032a819ac32040ed6007b03b681e0408ea00050319801fc0efa0775000d81de4155608f5047b8027c13b60891045d802d4034601c701778075406ee096103ad81d5c12ea0971051f81264066e0027016780cd40b76077701c48134c084e098b01c2c259414a503378002801ec0eda07810319832040ed6047504b08126400fe077d03ba8006c0ef20aab047a823dc013e09db0448822ec016a01a300e380a04097604b9005c802b40ec6076903258254c170a045b03b2826341316077f011580d640c3d033583b581e0408ea077d047a823dc13b6075b03ab8009c059e001501578109c12ca025582098294a00ff0775000d81de4155608f5047b8027c13b60891045d802d4034601c701408078c000a0377003d81db412c20c8103b5825cc12e2043b003f813ac09be076f00938284c022e077305cb825fc0ece089b013480954187e04b303c08242c02e100b58002823d411ee009f04ed80ddc00360779044881dd41556007b03b6822ec1902076b03ad81d5c12ea097104b7802d40efa05cf00cf8192c085e01c700ea80bbc0502033703bb80cd405aa05bd0637813541316038901c282e0c14da04c1026581dfc088a0781061f806fc04d20aef0293411160eda0961031982d0a066b033703bb802d40efa08f5047b8027c13b6001b03bc82244033e07750555822ec038e01d50177800f40172028101a7832040ed6007b03b68173c085e064b000280ddc12c2097504b881d84161e02bd049a82e0c066a0389061f8283c09ae026904c5806fc12fa034105c280c140c7a0a10819bc1dd4003607790555823d411ee009f04ed82244117600b503be8067c038e02ef064081dac00f6076d02e7810bc000a096103b080cdc05aa02a90157829940f020a3f03198251c171a041384c68262c0c410337805a81df411ea08f7004f8276c0036077904488067c0eea0aab045d8071c03aa02ef001e802e40ec6028100f180d3c1902076b003d81db40b9e042f03258001406ee0961058780af4126a0335061f809a408260633023a80cdc0926091705a64104e000a0bcd064081dac0eda042f04b081dd411ee08f503b0826940682047701828284409f6063d05c240cde1902076b03b6810bc000a096103ad81d5c12e207410319811d4175a0b8d051f81dcc1256090b02b582a9a066b093503b1832040ed6076d02178001412c207810319811d4171a0a3f024c826341316091701fd8187c0b1203bc801ec1df4000a08f5047b8276c06ee003d03ba402d611ea08f7004f8276c0eea001b03bc82aac000a007b03b68258411760c8103b581d6c0eae097504b7810ec0c86007f001d821d406520281005a81304177e09350325809a4187e025503c0816cc171a0475049582a92016b077f003d81db400fe00050321832040ed6043b03ba8006c0ef20aab04b0822ec11ee08f504b8816a40b560769018582fbc01aa090b048f8251c0932097d023a811c409f2098b03c081d9c141209f7044d82b3a013f0775000d81de415560005003d81db412c208bb064081dac11ee08f5021c8252c013a00b503be8066c0f020c3f018480c4409c204ed050981dbc179a0c5f015480d3c05de028104d280d0405aa0477004f8124c0ed2063d032581dfc060a02688188c0c240efa0779004e800141902076b03ba8319c04f6023b017780b54161e009f0564408ee047607788184c1df40ef2000503ba823dc11ea03090270813b41426076f062f80bbc1551030983be81de4013a0005064081dac18ce027b016780bbc04770c15019a828ba0337094b021c8063608ea0a3e805ac01ec0eda094b064081dac08720775000d81de41556000504b0822ec09de0643003f8289402e20c670654811c40f020c5f03b3830fc0502089b013440276000a0c8103b581dd409e60c6700cd806341952077c803dc006c0ef208bb0002832040ed60775047b823d412ea096f04498027400f6023b04ed80ddc016a00b30052802bc0efa076903b1816a4138a054905a5812fc034604eb026f812041426078105e682a7c187e034f00ea8078c17060bad009382e5c02fa02b983b3808f601c20338811dc01ec013a001b03bc8224c114a08bb0002832040ed60775047b823d412ea096f0222808ec09de037d02798138409da077d025f8284c016600b1005382c44179a076303b48072411f2095f02d680784065202ef00e98076c03c6028103bf80b54182602a50156809a404aa02b9011e82134061200cd006881d94074e09e7020480ef408260591052b80f720613077f000281d8c12be0893064081dac06160c5d0034408f604aa076f03af825dc0eaa075904b9825c412de0bad0093804940ee60b97008d825fc0966076704218241c047a085f040a8204403d608c7008782b7a057302a903c080abc0efe08f7047a81d8401ee0a65031980ace06220295839c8188a04770c8103b5811140ef208bb000281dd4132208f7047a825d412de09c502628319c0ed200a7005181df40ec60ca902d3816ac11f2095f02a4806340efe03bd06098295418ba0a72803dc0274003607790449822941176000503ba823dc11ea097504b7801ec13b60377024681da4138a01a3024f81df408d2023b031480a160ef208f5047b8276c0346000501bb8224c1902076b03ba8071c03920bcd03bb813740ede0127009280a240eee077d064081dac0eea0107016d803ec01fa02cf016680c24066e05bd047082c44050a08d5014a80ae40565023b800d81de411ea08f7003d8276c12de0775004e825d4091a076904e28068c1126000501bb822ec093e046903be808ec004a0027056181b7c097e04e302d7808a20477001b03bc823d411ee007b04ed825bc0eea009d04ba812340ed209c500d18224c000a0377045d8127c08d203cd03be822941902075f04bb81d84020e01d5016d8071c039202cf016682f340e6a0b11014281ddc09ba076f0093808ec0249) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22b0117828440a0a0770800bc00141902076b003d81db4013e001b03bc823d411ee09db044880ddc016a01a303ba82aac117601c700ea80bbc03b2007f03be80cdc066a0c3f01408078c03ce01e503af825dc0eaa075904b8825bc004e02cf016680094055202a7015181ddc09ba038903b78049c024a04e30410823541032081100f580074022a) (ReplayFast.packedGroup 0 0x178140801fc0efa0337019a830fc002e00b9005681d8c0ed2064b04a9809a40eca))))
def a10 : List (Nat × Nat) := [(11,0x2f016109404601e80f106e83541860c105b8288130094043021010007103401600a80500200080032008), (30,0xbc04601f00d8061826010006802c0150070020), (61,0x18608003881a00a8041), (78,0xc304c81840b2054), (79,0x37418609904001c40d0054), (90,0x3741b00c304001c40d0054), (198,0x3fc1e20c105c02dc140040), (205,0x1fe0f106082dc132040), (285,0xb003801b00c305b826410007f02e01600a0049), (286,0x17e07f02000fe076037017808202f), (298,0x4001fe0f606e830417c0ba050824811407e), (322,0xb005201f00e006c830c18009804001a00a805002080e0068030), (330,0x4001fe0f607883b81820be03f01ec0e2041), (345,0x17c08003fc1f80f607883b81820be04001f80fa07403881b008203c), (348,0x2fc0fe06182b810007f03b01b80bc041), (388,0x3e01c00c304c82000fe06802e01500a0038), (392,0x3e01c00d8061826410007f03401700a8050), (411,0x5e025011806183041720b704c02000f20710340160040008), (450,0x3681820bd059828412408a), (521,0x4001fe0f606e836c17c07e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f904f9820dc1411015583b68001412be0499047a823dc13b603770013800940026013f03b482cb412a603ab022e83072027f076d024c823d411ee09db03af825dc0eaa075903b08002c07fe0a7d05e08284201eb0c8103b580014002e021d03b78083c09020781010981d8c04be025b007a804840b6e05eb031b81dfc027200ff019780c32027300c701ad40486000a0017010981d8c12be078100ff8081c11ee08f505098096404ba0c8103b581d7c12ee075904ba80ce4068200e1007281d9c172e03b3008b8277c031209090478822fc02d203e300fb815c4118e011f84738057201eb0c8103b580014002e021d03b78083c09020781047b823d4142609db01bb8096404ba075f04bb81d540eb209750321817ac0b6e033901a0803d401c20027001281d9c00260b9703938045c0256015d00c482064118208f10575402f611ea08f7000d8276c000a0017010e8096c04ba0c8103b581dd4175e0be103b18257c017a076d043a8190c0efe05e303d0816a40b560769006a8038c0ef20aab0520800ea01c7076d00028253c035a0ac4805ec005c000a01b500ff8081c17c208f5047b8006c13b6001d010e8096c04b2025d064081dac0eea075f04bb8223c017a0779015582aac014a003b03b480ca4069e05a9064c812040bce063703c0816dc0b6a077f050982f34135a0341007880bd405ee09fb04d7402f6017a08f5047b8006c13b6088f000b82f84000a025f010e8096c0eea0503027f819040bc605a9056c802940ed100bd847a823dc003609db04478005c175e07630002806d403fe020705f080ddc003a021d012d8096404ba0c8103b581dd40ebe097703aa81d640c86072b02f1817940b5204cb02db816cc0b6a076903bf81e440f020a1300528063c129e0731064480c5406aa033901a08009401c6007b8005829f200370005000b8097c043a025b064081dac0eea0b950221813bc0ed20baf05f081d8c12be08f904ef801ec0eda00bd0281813fc0c82001b02f18223c014a0ad8805ec1dd41902076b00028005c043a04ef05f082ebc0ec6095f047c8110c13be007b03b680ecc0ece0b9503b4832a4003a025b012c809740ef20aab044982f3400fe048102f381e040b6e009f8070826b200ff077905558132c0b560a7303bf4006e1902076b02218001400360774803dc13bc0886064304a5809dc0de20cba800ec1dd4003a077d012282f12003b0005010e832040ed60775047b823d4059204f100da82ebc0ec60441000e8276c033a0195008e81de2003b0c8103b581dd409e20baf03b181104000a01b5004e832a40ef20195000dc1904129a0c08800bc00141902076b03ba823dc11ea001b03bc822ec00f6076d000b800740efa007f00d08027c13b6089101bb8047c017a043701e6802d40ec609a1045182f340eee04dd009c830fc04d202390090404e600fe0775000d81de4000a08bb047a823dc013e09db000e81df4002e01a104488047c017a00b504d082f340eee04dd03b780ddc08d20127064081dac00f6076d021b81d8c114603cd021681e040c6605b9058d814840c3a015502c3809a40243013f06184047e00360779047a823dc013e09db0448800740efa007f00d08005c00f6076d045d800141902076b03ba81d84023e0c3f009080a04016a00ad03b48192c04d20c13011c805cc1422063d02d68183a02430005008f830fc11ea08f7004f8276c06ee001b03bc82244003a077d003f80684002e007b03b6825841176077504b9825c40ec209a100df806ec0ee60b9704bf812d4163a076704858210c0b0e058d044d8124418620b3700b98284404d2045f0135828a40ec9011f800d81de411ea08f7004f8276c1122001d03be801fc034200170002801ec0eda0961045d832040ed6075b03ab81e040c660475024c828fc02e6011f03bb816e402720281005a802b40ed2064b0225804820273000503c082c6c1902076b02dc8247c00f6076d023a818cc00360779047a823dc013e09db0448800740efa007f00d0822ec0eea075b03ab825cc0ec209a100de818740c42058704b482cdc14a60b0505084047e0f02007b03b6800141902076b023a828fc122e001704b0818cc09320173000d81de411ea08f7004f8276c1122001d03be801fc034208bb03ad81d5c179a09a1017780a04016a00ad005c81da40896011f03258048606b20aa4808fc1d8c0efa077900d0800141902076b03ba825d412de04cf02dd813d405aa054d058880ef407f604be805ac0bbc03aa0005047a823dc13b6037703be81dd412ea096f00fe4027e003a077d000d81de400fe01a1000b8001400f6076d04b0822ec1902076b03ba823dc11ea097504b7810e41296019b01be813840f0204bf0509830fc162202a9016a80d4c05de02f104d282a7c08ee0859024d805cc04d1007f800e81df4002e001b03bc800140eea08f7047a825d412de09c5026182c0c0ed2007f04ed8224406ee0ac300cf802b40929007f8002801ec0eda0017000e82b1c0c7a096f03ba825d4138a076905818258400360779045d832040ed6043904a58027403360491034481e0402e6045f0178830fc0eca089f013440076002e0005003d81db412c2001b03bc822ec1902076b03ba823dc11ea097504b7810ec0c86001d0277813c4099204eb026f8276c097e076f05098224406ee0ac305e680724069e01d500f180a04005a012705d6805f4172e0767044d800e40f020c3f019c809a408ee0173024c400e6000a077304bf832040ed6076d021d8258412e6097100b8815ac121604b2800ec001400f6076d0321832040ed6043b000b825840eea08f7047a825d412de09c502618007413b601a70568824bc0921001d800b81dd412ea096f02628169c0efe0c1302d58130c000a007b03b68190c1902076b021d8258400360779045d8252c013a019b065481244144607810660806bc187e0038800bc01ec0eda001b03bc822ec000a0c8103b581dd411ee08f503b082aac013e09db044880ddc016a04b9025d8068c038e01d5017780764002d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e1019480d3c03aa01e700ed8078c03d2078104af803d40eda064302f5816dc06720341023b812640926091704ef80ef407660767007380554027e0769005f8117408b6029d04d781dfa027f076d02498126411ea08f704ed81de411220017000e8001404ba077505558071c0652025b04c881d6c0eae03ff009f829541782044d02308294c183e) (ReplayFast.packedGroup 1 0x2fe097204bb02758137c0ef2076f050982aac11220bcd01078084c040e01ff00e3812040ec6))))
def a11 : List (Nat × Nat) := [(11,0xc304001c40d0054), (13,0x3e41ba0c304c82000e2054), (14,0x1ba0c303881a40b2054), (28,0x1fe0f9061815009c040), (61,0x7f03e81ec0cc06402100d404401e00c805402400a), (63,0x7c83d41c00dd06a830c10006c02c0140082035), (79,0xfe07002000fe07603701840bc05c02c010405e020), (90,0x5841f00dc061826010006802c0150070020), (94,0x7c83741b00c305c02000e2054), (95,0x7c83c41d00e006e83641aa0c305c02dc13008604202000e206e03601a40b005402800d8060019), (113,0x3841ba0c305c02c00a8040), (143,0x14e06701ec0dc06b02f014009e046), (144,0xbf055829c0fe07c83581860b804001d80e205e02c0150092041), (156,0x7a030c1700a904a01f408203d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92d00708006c14e2010d018f80d2418ea005104e681d940086081104ad807ac0202033b01868318418d9010183af825dc134d001b83ba813f4000a096100d6801940939001985ca81dd4000a077904a6800d401ea0669033881b2c1902076b0654826240a7e004b035781da418e6077f006381a3411ea08f7027e828240d3a0503035681b4c09ee050103588198c0d0a06b5035581a2c002e06c1036c81a1c0d4a0973034d825d40d460971034b825bc0d2a001b034980064046a0233035d819dc0eca095b06368166c18c60547048881a640732039b025e80dd40706038101bf81b140bd2065b032f81a9c0b6e05b3020b81074083e06c7036b81e040a4a06810348819b418420c6102b8812c40d7a067d034f8194a0033001b0002806d40eea077904a6800d40ec6082d05ca81da401460c7303bf8031c029a0781000c8255412b6076703b28038418ea00858086829c20033014d03c08006c172a076903ba800140ef2094d001a81d8c014608a10365832040ed60ca904c4814fc00960c7303bf8031c09ee04fd02808140c0d6201b503ad81d5c003205e9025e816ac073e030b01c080dfc063e092d00808038401ca0084800cc1dfc0f020c21036b81ae40d260b95007a819a40ed207630051822840ce206af006381a3411ea08f7050481a740d5a06d304a680014131206630342806d40d56068b000b832040ed6077504ca826440eb6075704ba825bc0b6e05b5036381a9c00320c6102cf816740ace054702e281a640d8a04c101ba8196c02c2092d02928042c0ece047900424042e0efe00c704b9825c404a200e10127812cc14e209090421804240216031f01cd8321c070609d3060f40586000a0c61035f8005c0d8206d9064081dac0d0e06a504b981a6c12ea06a304b881a5c12de069501bf81454127e093d033081a840ee606910128819ec0ece03e501f180f2407ae041501da819cc0cee068103358196200330c8103b5816d40b6e078105ca81da40ec600a3045081dfc018e094d000282624195201b503ba81d6c0eae015b007080394010a092d000c80dfc06ea039e8042c1d9c125205250482815c40109015b855d829c20033075b03ab824b4127e001880aac1e040efe099504cb80bf40bf1001983b1822841902076b03ad81d5c125a086f01bf814540031014d800d82e540ed20775000281de4129a003503b18028c11420c8103b5832a41312053f0025813dc09fa05010281831cc036a075b03ab816cc0a26051902f4824b4097a05ab056c811ec1386084904848246400dd00f583b181da4132208f503b080116008a03ae8037c1dcc0ec6082d00518228411ea08f70504822c40efe00c7018580c7c0632032500808014c02b2006f02b781d9c010b0c4101f24012e0ef20c89028d81e02006b054905fb4006e172a076903ba8001418e6077f006381de41312094d029f823d411ee04fd0504813dc0a020503064081dac195201b5000b81d6c0eae096100d683134093a001b03b18028c105a00650235824b41886086f01bf814540a22051d049e81e04073e039b03b9812f406ea05e902db80214003208fb011881dcc0ec6082d03b48028c116200c7007a8321c0096034b01a6800d20267014100ae4012e0ee6078103b181da40ebe097703aa8264c0eb20341019c822a4060a02f9053e8285410da0041001982044107a004b00ac804a603f601f8807ac22c402c20133001ac057402820128800cc1e040ec6082d047a823dc141207690640800d4003100858630809440b3e07670026c0f5407c9003583b481d8c0146077f006381dac132e075b03b080d54068a034701858321c00a2005300428307c009a03eb0215400660ee6078103b18028c11ea08f70504822c40efe00c70640826540eaa075904cb80d04067208a9017a80bdc05f207d10407820240fee09ab04068202c100a00f5018b80c64064a032706438273402b2086d05f9820f4006a0018807ac1dcc0ec6082d0051823d411ee0a09045881dfc018e0a830540829fc0ebe099104bb81d540eb2030b014981ffc100207fd03fd81fcc0fde07eb03f381f8c0fbe07db03ea81f2c0f8a07bf03dc81ecc0f5a07a703cf81e6c0f2e079303c7803d402b2016100b18321c1772005304e6804fe10da0121802582a1201eb0763047a823dc141208b10422820f40f0e078b03c281e0c139a00e78088802f6029a01488032c258415f2044d0032830ea00370549047c809da002f0005064081dac0eea08f7047a8005c04ba001d03be8006c017a04470221810ec088209db03b681d8c111e0baf02728127a017b0005000b800740efa001b010e8096404ba0c8103b581dd411ee08f504ba825bc017a04e50277813c4099204eb026f81de413b604bf024081dbc14260bcd044881e04042601c903b180d3c12be00e703b68190c0bd605b7019c811dc0932049304998245c15a203fb01de4039e11ee08f500028005c003a077d03ba802f409be0a1302778276c12ea001b04b781324097e0ac301bb813940ef20891027880974179a01c900ea800b4002201e900eb8079c069e0329024f813ac0ede01ff0103832040ed6021d024081e0404b6025903af825dc0eaa07590090816dc0bd6063702ca81dfc186201ab05dc803c4019e0c3c805ec0014002e001d03be8006c043a0c8103b582ebc0ec6095f005e81db40c8607a100d3823e412960cbb04ef402f612de077500028005c003a077d000d825d4138a076902618131411ee08f5005e8276c034e0ad1056180294125e030103bc82624017f0641029e402f6000a0017000e81df40eea097504b78006c098a05a703bf827140ed200c705d781d8c12be05ab010e8096c04ba0c8103b58264411ee08f50654823e4077a0a55062d802f4013a0bcd0449806ac148201ce805ec1de40c820c7c800ec087412e2096f0107808440ede076304c3823f40949001b800b832040ed60775000d81104173a0762800dc23d411ee001b04ed8005c003a0005012f8087404b60259012e832040ed60775005e8131c017d) (ReplayFast.packedGroup 2 0x76b06548064c018e08f5047b81de409fa0a0904a68140c1312001702a4823e4188e03990196812f405ae02b502f6400661902076b065481de4129a000504c4814fc00960b9503b481dd418e6077f0063813dc0a02050300da8005c0ebe097703aa81d640eb60757001a81d8c114200a3041680064022e011b008c81dcc172e0513028a81d9c0f02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc75002980b5c0eca027b04ad81e0418860513028c82df414e20773049681d9c0912006d008b80dbc00dd010b85ca81da40eea0005063981dfc0032028f0053806d41902) (ReplayFast.packedGroup 0 0x37c0c84065a))))
def a12 : List (Nat × Nat) := [(11,0x6182000e2054), (12,0x2000f906e83601860b804c82000f00680300150082018), (13,0x4001f80f907083741860c105d82e01500a003801a00a803c01c00d4060008), (14,0xf106181e40e2069), (26,0x8003e41e20dd06c03541700a905002640f0018), (34,0x7202d01500a5051021006a029), (37,0x80037c1b00c305001800be057), (38,0xee07682f817a0b005782b411c02e), (50,0x8003f01f20f107083301860c105e82ec1700a805001c00d003c01c00d4060008), (55,0x2fa14009404001f80f907883841be0da06c03401980c305c02dc1500a004e026412408a04302000f207403801b00d005e02e01600ae050024810407803801a80c0052008), (66,0x4a418008002080f8078038), (94,0x9483300d805c028013408800c), (95,0x7c83c41c20dc06c0340140060), (115,0x12906601b00b80500268124018005), (122,0x6182d01500a5), (128,0x58818607f03e81ec0cc064), (133,0x2000f906e83601860b805482641000680300150082018), (144,0x11b03381080520270110048014004), (148,0xa783980ec06e034019c08c026), (153,0x29c0ce03701b40bc050027813408c045), (159,0x33816808403a014809c04401e00e0048014004), (170,0xfe07e03ec1b40c3), (173,0x3f818008003f81d80dc05e02080f8078038)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x377000b81dd412ea096f007d8041c026e031f001280994158601eb0260816ac15b20c470187828dc15e6023102a381d94175a012704ad81dcc0232059f008082e7a006f08f5047b8006413b6000500da806540eea0779027f813dc09fa0501028180ddc12c20aad04a7806b40096049d001b81d8c11420005047a823dc13b6037700da8065412c2094f024e800dc0efe00c70052828241162098904478005c0eb607570032824b40a2a0519049e81dcc0f020117009a80944108200e100ac8059602ca0102809ac1d8c000a0961024e823d411ee09db00da806540efe00c700528282411620377000b832040ed6077503b3804d40a8e070d06228166c08d60c4701ea80c640355013583b381d8c11ee08f503ab80dac175a0923009a820ec06da03d300d5c014c020b03b501f3400de000a096103bf8031c036a08f5047b8282411620989000b81dd4132a099103ad81d5c0a920bbd054c83114046a05670623811340642092d05d6800da0037077503bc813fc0efe00c7047a823dc003209db005280014036a04fd0504822c409ee050102818223c06ee0017064081dac132a099303ad81d5c12ea097103bb82f8c023a05b5026c81e040a9205e902998143c0a22076302d481dcc125a08a1007a8006c01f60ad900828043415e60233002981d9412b60a970636820ec120e0c6102be828c4076a0145823c8024e078e03e6800cc0014036a0c8103b581dd4172a076900d1800640c82062d0321815740c6e077903c081dfc17220aab004e8224c047600c700f0832aa003301a305ca81da41902076b065480014036a001703ba8006406ee088f00ca8029401260b91055582f34039e01e101948078c028a06f3037c803f4037e0bad03b281dcc172e095b00e4825fc0ece059f007082e7a028b001904478024c0eea0aab064081dac1952000500da8065417220bcd00e78078c03b201e105ca81da4014a037700d1823dc11ea076101368252c0dd206eb05d681dcc12fe01fd02a481d8c18ea076500d5825bc000a001903ba8024c1722088f0555832040ed60ca900da80654179a01cf00f082e540ed201e300528068c04da06eb01bb81ba4175a077304bf807f40a92076300ec80fcc0086012504e6825dc0ebe075903aa8049c02360811008a8044c00a60b9703b38074c033e006d003f8051410bd01fd8002825841902076b0654806d4032a0b9503b48005c0eea059b02f181bb400fd009385ca81da4003200a5064081dac1952000500da80654111e01a3000b81dd411ee08f504ba825bc0ef20c7304c48140c09fa077f05048031c11620093037980a3c043600fb011880894020e0137017280c7c19260c4705618175c098100938002806d411ea08f703ba81de409fa0a090458832040ed60ca904a6826240a7e004b05ca81da418e6077f00638140c003200a500ca8223c06ee01a3000b81d7c12ee075503ac807ec0ec601fd007d80434026e034901f9831d4139a004303b28256c01260af306368166c0a8e012705d6805840236011903b982e5c0f02081102b981d9c03d601098070804040675009380d182e540ed2077f006380294111e00fb018f804dc021201070002806d411620c8103b5832a4032a037703ba82b64061605e302f48024c0a8e05b300188049c0f020011008c82ee203fb0763047a823dc0eea04fd0504822c4172a076903bf8031c129a04f7028080294032a000501bb8068c1902076b04cb81d6c0eae07610374806b40036092d01bf814540ee60bad009a8014c0dc6042b037380faa03f707750002831cc0efe077904a68140c13120b9503b480294111e01a3000b832040ed6095f02a4823e4153205e302f282bcc097a0ad901d181b94083e09de80d1c00141902076b044c822840ece076301d9801f611f209de800cc2e540ed20c8103b5832a4002e000503ba8006417220aab004e82f34112601cf00f080ca4034600a7003e8244c123a091f04a5806fc0eca01c902cd815240ec600f50450807e607ba01d78064803ea0393055f00de406fe113a00c3007d406f60efe00c70147806ee15e6030a803ec2e540ed201a30053800641126077505558027417220c8103b5832a4000a0bcd00e7807a403b202ef00f0806d411ee08f503b0806ec0ec608a10416831d400a2005303b28256c037a0a1102d3813ec0a12055f055e803ec01fa00c90045801f40c2a02d7013c809ec0f0101bd845081da4014e089303b58265c0eb60761006380a3c147a00fb016b803b4093a0701015a811340852070b01f5406ee013a0b9503b4832040ed60ca90002806d4002e077504c8823dc11ea076104af8152411f209bd04da80e64070604bd02f6816dc083e02d705d880f14188a0773052a8284412fe09ec80d1c00641126077505558027417220c8103b5832a4000a0bcd00e78078c03b201e105ca81da4036a08f7047a81d840216076304508028c105a0c75013681d94129601a300d5c040c018e0a11027d81424157901a384a58001412c20c8103b5832a40eea075b03ab803b4093a093902268067c097a09c301cf8246c121208fb01bf82eb4125a01a184c582da2033f0005064081dac0bc605e902a38063e0b660bad03c080536172e01628085c02740eea0b9105ca81da4002e000504af81524006a05e3048f814ec0996059b003f801be15e6077e800cc2e540ed20c8103b5832a4000a01b5000b81dd411ee08f503bc831cc131205030280813f409ee094d03bf828240a7e00c704588012c0032019300538042c0ec600f50450820b400de0235011981d9412b60c6d02cd8151c0b96014d0631824440736038101bf805840f020525013d815c414d20163807081d9a02c3051302b7815b40ee60767008b82edc1759014d83b182284172a0769005381dfc018e094d03ba813dc0a020c8103b581d6c0eae01ad000d824b41756037f03858109a00df000500da81d8c105a08a105ca81da40efe028f0053832040ed60ca900c9823d411ee0a0904588031c129a0989000b81d6c0eae030b018f80c6400dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7630509802bc1142019500128041c0262019f007e8040c12c2094f00d6806ae01b6049c800dc0014036a08f5047b81dd40ef204fd0504822c409fe077f028182624003209db01bb8005c018e001b00ca800dc026a0899045081d9c0ec60b9702a482ef4188a013785d680c84188d0135847a823dc13b6000500da806540efe00c70052822c4111e) (ReplayFast.packedGroup 1 0x1b8504822c4003209db044780ddc1902076b04ba825bc0036076902d4813040bc605e901bc815240b6a))))
def a13 : List (Nat × Nat) := [(12,0x1f20dd06c030c17009904001a00a8041), (13,0x4001f20f107083741b00d5066030c17008604202000f00680300150092041), (27,0x2000f906e83601860c105c02000d006002b8150082035), (55,0xfc07883b418606d), (62,0x3e41e20b80548298132028), (73,0x5f02ec1600af056829811c02e), (130,0x5f02dc1600af055023805c027), (132,0x17e0b103f818608003f81f40dc066032017808202f), (133,0x2000f906e83601860b805482641000780308150082018), (154,0x10007e03e41b00d0061830013008003401700ae054026810406a030), (155,0x8003f01e20e8068032018608003a01c00d005c02c015c0a004f0268104078008), (162,0x5d82dc1600af056829811c02e), (166,0x1e20c303f813808203f), (176,0x1fe0f107783841be0c806181a00bc05802b8140092008), (177,0xc305701fc08203f), (178,0xa7820008203e01e00e0060020), (199,0x2900f907b83c41900c305b81a00b0057028010407e008), (208,0x1ba0db068030c11c04e), (209,0x3e41860b804c8150082031), (213,0x80030417c0b8058028008203d), (221,0x2f80fc07883b418608003e81d00b803c), (222,0x2f80fc07883b418608003c8170082035), (223,0xa0030010004101c00d405a020), (228,0x2f80f1076830c15a08003c8170082035), (235,0x14006002f410004101c00d4060020), (252,0x2800ec06002c015a0a4046020008203801a80c0058020), (253,0x2000f906e83601860b805482641000780300150082019), (254,0x10007c83a01c00dd06c03401860c105c026410007802a0140082019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db001d8078c03b201d501a780ca4036a019d044880ddc10ea064304ba825bc04460781004181da40b520a2702608178c0b6e093501bc82e0c0a8e001100098049c024a0bad008c81dcc172e097f03b3801dc04b6045d024c8124412fa090b00d0401de067a007701a04096e0efe077903af825dc0eaa0759011c80c2c11a60101012cc29f403d6024f84f9820c410210239817a82354052e02a100804020e000a08f5047b8276c06ee022303c081dfc0eda064304b08005c1902076b03ba8265413260083005481d8c026a0549062281e8401aa030b0579831640b3604b7011ac31840af9008383c081dfc000a08f5047b8276c06ee064304b0832040ed6077504ba825bc004e0025013280044002a0ac30005800cc098205ab0041817940b6e02250117c0c4c0682022b863083162044b075503ac80bec05f2086c8041c1dd40b520005064081dac132e075b03b08151c0a9205c505d681d8c172e076701db8225c0846042501f9811bc010603ea8111c00140eda0643064081dac0b660039063f81792006b0775000c800140eda0961007181de415560b910321806d41902076b03af825dc11ee08f503aa81d640eb6075705ca832a40336094b0512802740ed20bcd062f81e0409220a230238811dc08e6032901a78078c127207670496813e409f6098b050481dfc17de001b04d280cec067205b70158817a40bca04bd02d58151c06160231001a8040406ee01eb009380494023601110408400d61902076b065480014036a0775001a81d8c105a09c305d68246c041f090905b44006e12e6097106308094417cd00198002806d41902076b03ba823dc11ea097504b78006413b6037704478006c0c82077905c882aac033a003b00ea8083c0ba600b305834087606f200248107c32040ed608f5047b8006413b60005000d819040eea0779055582e44007601d500da806740aba088f01bb825d412e2020f03bb816d40bce04d502d480e240ed200a500134083e1902076b047a823dc003209db00028006c0c82077503bc82aac1722003b00f180754065201e100da806740c6e077f031681e040aba0643044780ddc002e097304ba825c412de0bcd008481da40b5204c102f3824d406f205b70012802bc0ec6095f009a81d9c113200e1007f826b4019a0c61012881d94164a077302858262c1639013583b1800141902076b05cb80ecc175a08fd04ef404260efe08f5047b8276c111e000501bb81dd40eaa075904ba825bc014a00c701328009c004a0a710019800441586000b006e8130410da05ab001bc0be4061d001b847a823dc003209db04478001406ee01b5064081dac0eea097504b8825bc00360b91055580674021200b3001b800ec065201d501778078c004e00250561813040b5204cb02d58171c0ed2079103bf80b5c018e030f0471823bc026a015180a881dda026b08f5047b8276c004e075f04bb80994055a017d00f58231c11a6012e801bc23d411ee09db005980014036a0c8103b5814d40e7a0c91047a823dc0eea04fd05048001413b603770447806d4033a0037027f8262415560b9106258078403aa01e3001380094024a020f000982b0c10320135007d8069610ee0b148084c0014036a08f5047b8006413b6001b00ce81dd415560b91044780ddc002e0c8103b580424043a003b00f080ca403aa01e700f1806940ed20bbf0052806fc099605ab003f8009c004a076503bf800340016095b0063803ec14e2030f044c8228410fa0af503b381d8c0f02056d02a483162043b001b064081dac0a6a0c91047a823dc0eea04fd0504813fc000a09890084806d4003209db000d8067415560b91044780ddc189601d500f180694041e013503b440426000a01b5047a823dc003209db000d806740eea0aab05c88223c06ee0c8103b5825d412e20037001d80754034a076900528042404270ab900134081e0b6a04d480d2c23d411ee09db04478001406ee077504ba825bc0b5204c102f180de40a92002500c7c02bc0ec50109864081dac11ea08f7000c8276c0eea001b05c882aac000a03770447806d4033a0037001d8078c03ce01d5019482584002e097504b780294004e00250008800541586000d000581304099605ab003f81dfc018e030f057a81e040b66047502f28108c0a8e054901af400de0eea0b910002806d41902076b029a832440eea04ff03bf823d411ee04fd050481c840a6a000503af825dc0eaa075904b9825c4179a0c4b01a78078c05020127009282eb4023601190087804440ee60b9705c582044163a076703c0807ac0e5e0108800dc23d411ee001904ed8223c000a037700da832040ed6077503ad81d5c12ea097104b781de40a0204fd027b813fc1412077f04588006c034a00b3001b81da40b5204c101bc80094020e0343002c804c405b60207058081d94031e077702da813640bda051102a4824b40ec6045101f48228400a203ad054d4063e1602076503ba81da40b52000503bc82624002e0c8103b581d6c0eae020f007d803f401a2018f01f980eb4153603e904968250c0a7e004b028a814640ee6078105d680aa40a8e02d7056680846060e034080c7c00141902076b02a482ef4031e05ec8107c22641142076703b182e5c177a0bac8103c0014036a08f5047b81dd40ef204fd0504822c409ee075b03ab82584155a072504a7806b4024e049d0536814540a2201ff83b9804de022e0a12801bc23d411ee001904ed8006c0166000500da806940eea0779027f81dfc09fa0a0902818223c06ee0c8103b5825d412e200c70147800dc026e077705f1816d40f0204d501c48009c020e0315016d829c4061e019f819780b5a026f077f006380014036a08b104c4823d411ee09db01bb8005c026a0899045081d9c0ec60b9702a482ef4026d0037800d81dd40ef204ff027b813f40a02000504c4823d411ee001904ed8005c132a099103ad81d5c12c20aad04a7806b4006e0715024e81ddc177e051102eb824b40b36044d03998159a0037000500da823d411ee077503bc813f40035) (ReplayFast.packedGroup 2 0x77f000281db412c20017064081dac0b3a059b063082bcc134a030b023b8096e08ba04988111c001411ea08f704ed80ddc0eda064304b0806d40eea097504b8825bc0ec200ad01478009c004a02d705618299402fa04c102498049c0bae01a1848b8247c09510083800c800140eda0961007181de4179a0c8103b581dd417220aab047a823dc006a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d501a780ca410ea077f00da80674112203770321825d412de0083011181da40b5204c101bc80094017202c703b1815240bda05b3012e8097e130e097f05ea409760f02) (ReplayFast.packedGroup 0 0x20e05de))))
def a14 : List (Nat × Nat) := [(12,0xf906e83601860b804001a00a8041), (13,0x1e20de06181fc0de02f), (26,0xf906e83601860b804c82000d0054), (27,0x17c07e02000fe07d03a01700b603c), (59,0xbf03f810007f03d01d80bc02f), (65,0x1610a403e41e20dd06c03541860c105c02dc13008003401840b805702a0140080019), (132,0x17c0a004601f80f906c030c18009804001fc0b805802b8150082035), (154,0xa403e41860b805781a00b005702a0140050008), (155,0x1ac086042013c092047), (168,0x7b03601a40c606182dc0ac017), (199,0xc30540104072019), (207,0x2f008003f81ec0f2074034016007e038), (208,0x1d00d806483181880a1), (210,0x6182500a803d01a005400c004), (255,0x35819c0c30430210092047), (259,0x7c83601ae0d206302dc12c056), (263,0xde068030c11204e), (264,0x2fc0fe04001fc0fa07603a81b80bc03d), (265,0x2300f906c034818c0c305b82600b005601c0080032008), (270,0x2300d505a826012a05801c0080032008), (274,0x46818607f03e81ec03c01c), (277,0x10007883a01860b003f81f40de06d), (279,0x17e0be04001fc0fc07883a01860b004001fc0fa07a03b01d00bc05c), (282,0xfe07883bc1d40e6067030c15c07f), (284,0x3d018607f03e81ec0f0075033015008a034), (295,0x81038010006102e01600a004201e008804001d00a0048014006), (300,0x16307002000fe07d03d81980c806102e01600a004201e008804001e00a0048014006), (301,0x80030417c0b805a82c008003d), (302,0x2fc17c08003f81f80e8068030c1700b504001e40e806102e015c0a8040), (303,0x148078834418606802c015c0a0008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78103b480424039e00a903b181e8401aa030b05798166c123e091b065d8278a039f08f5047b8276c004e0025013280044001600330112404260f02022f03bf401fe0eea0001000281db412c200e303bc82aac17220643000c8152c036a0c8103b581d6c0eae0ca900cd8252c144a0bcd062f81e0409220a230238811dc08e6034f049c81d9c125a098b000d826940672003582db81792000300190002806d41902076b03ba823dc11ea097504b7800d413b603770447801fc17220aab00ce800040596011d05e68073c03aa00250561813040b5205d3008481da2023b08f5047b8276c12ea097103bb816d409b204d5057e80e24143d01098002806d400320001010b81d8c12be0201010480b2c058a08f5047b800d413b6007f00ce81dd415560b91044780ddc0a96001703af825dc12ea096f03b082f34039e032900ea8077c004a02650561807ac098205a9026582afc0f22077f00de8031c0b36030f048d8238c077a08c7052e8026e11e6009a8000c0014036a08f5047b800d413b6007f00ce81dd415560b91044780ddc0cca001902a581aac002e0c8103b581d7c12ee075503ac825d412de011d0320818b40c86063700e381b5c0f02069303bf807840652034f00ea807440212076902d4813040bce037905c1816dc0b6a0025036381a9c142600af05e6800440026001503b181abc0cc2095f0127826b4067a0c61046b807ec019e00cd0112829f40eca0033046782334164a08110504820d4000101fb83bf80bd4000a076304af8196c0d8a0769034183084038e0329036981acc0d9606ad000b81a3403f6021302d08088c0375024f83b181dac01ca00e103b380ecc13dd0223846580a5a0427075f04bb81d540eb2029b014c807f6049e022480fdc00140ec6095f033781adc0d160017036081b641902076b034381a9412e6069b04ba81a8c12e2069704b781a5411ea091b04c38260c12fe058b02c98278c077a0699034e81a840d7e06bb04ec80ecc0836041501d380eac0cd6067d034881a040cf2015183338194a021308f5047b8276c111e000501bb832040ed6097504b88029402120212808ec0014036a08f5047b800d413b6007f00ce81dd415560b91044780ddc0032054b064081dac0eaa075902f28178c0b6605b502d48132c0b560781050981da40efe0bcd00528031c039e032900ea80c3c004e0025013280bec05f200110005800cc10d9007f847a823dc006a09db04478001406ee001902a5806d4002e0c8103b581dd4132a099104ba825bc0ef2098902818140409fa04ff032081dfc00fe02c101658085c05920209010081d8c12be09bb054c82bcc0ace011d03b4816a4156603a70260817b40766041501bc81d9c15360025044c8034408b20b72808ec1dfc000a07790320823d411ee09db044780ddc1902076b03ba825d412e2096f00de80c5406aa0027001282b0c001a000b026081e0c0f3a05c703c2805441506099103ff82cbc132608030403820040ffa07f903fa81fc40fda07e903f281f840fba07d703e781f240f8607bd03db81ec40ef209890540829fc0ebe0977047b81d540eb20011000981e1c0f16078f03c981e5c0f3607a303d581e941286053f0025814640f020c610051c29f40681007f8002806d411ea08f703ba81de409fa0a090458813fc0efe0641028182624006a09db044780ddc0032054b000b832040ed6075503ac804740bca05e30659806540b6e05a902d581e040ed200a500638311c063e0315019180d54004e0025013280044001600330112801fc01f60a7104288218c113200dd02cd81d9c10da0af3063882e5a00ff078103bc82584155a0a7b04a78012c18c20340801ac00140032054b00da832040ed60775047b823d40ec20b9506548068c0ed2003505c882aac1126009d05e68073c03c2010b00518029400fe06f3010b803ec0ec600c7047c82844194605a703c08020e0b6605ec803fc2e540ed200a30052800140032054b001a8224c0eea0aab004e82e441902076b065482f34039e01e100858020c03d2032900d1806d40bca05e302db816cc0b6a04cb025e816ac00fe078103bf82324018e030f007d80bdc05ea02f904a5807f41836091b01c180e8a01470005000c8152c006a089303ba82aac013a0b91064081dac19520bcd00e780784021601e9019482e540ed201b5000b8264411ee08f5005180b04042e076304af823e4077a0a5500e48166c123e097f04de826d40ee6038305d84042e172a076900d1800141902076b03168190c0c6e078106558031c0efd00a38041800d41126077505558027417220c8103b5832a4000a0bcd00e780784172a076900d1800640a96001700858178c0ec604cb003f8028c0efe0af30063803ec12c20af7013b4020e006a089303ba82aac013a0b91064081dac1952000505e68073c06520b9503b4800640a960017047b823d4131204fd027f819041412077f06228031c188d003585ca81da403460c8103b5832a4000a001902a5806d4002e077503af825dc11ee08f503aa81d640eb6075703bc831cc131205030280813f409ee064104a681dfc1412053f06228031c00960c47018f80c5c06360355001a8223c014a00fb04b0806b414f6049d0379830ec0dde044d00fd817941966092d03b1816dc0f02086f01028083406820a7d00058321a006b077904a6800140c82001902a5806d41902076b03ba800d4042e0763047c8277413c60399020f812f40bd900358002823d411ee077503bc813f41412001902a58005c172a07690320831cc0efe0c4504c48140c018e0c4701aa832040ed60ca904a6814fc009604f702f28178c196605b702da812f40f0209c301cf8246406fe059d0292831840ae202b8800cc0014036a0c8103b581dd411ee08f504ba825c412de001903b68258401c6077905c882aac006a09db01bb82244033a003b00ea8020c0eee05b5026a80e24004e002d000782b0c159607688041c32040ed60775000c800140eda0961007181de417220aab047a823dc006a09db001d8078c0105) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1703ba825d412de0bcd00e880b14058202cb010b80824040200250561813040b5207690132807ac03f6078100808042203f70763000281db40c860961064081dac132208f7047a805c408ea0917048f81264077a059b01ed8295203a3077f0002823d411ee09db01bb81db40c86096102a58005c1902076b03ba817940bc605b702d9816a40b56) (ReplayFast.packedGroup 0 0x74606ee076d0321825840a96))))
def a15 : List (Nat × Nat) := [(0,0x7c83741b00c305c02000a8041), (12,0x7c83741b00c305c02000d0054), (26,0x8003e41d00d805c02dc0f0077), (63,0x7c83741b00c305c0264100054), (65,0x8003fc1f20f407403601700b7), (77,0x13405a01ec0e807301e00e006a024), (81,0xbf03f810007f03e81d80dc066032017808402200f007002400a), (132,0x5f82f810007f03f01e20e806182c010007a03b01d00bc05c), (133,0x5002020f9074030c1700990400150082020), (142,0x3e41ba0d806182dc13008003081700b005602800e0040008), (168,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60cc0658328024), (231,0x8c030c13007f03e81ec0b005701c00d4040008), (232,0x2fc17c08c03f01f20f106c030c17009804001f40d206102e01600ae0540248100040019), (253,0x1fe0f9074030c1700b40380150080028), (254,0x11a081038018608003f81f40f606102e01600a004201e008804001e00a0048014006), (265,0xba838018608003f81f40f606102e01600a003c0100078028006), (273,0xba03d00f007503901a40a8034), (295,0x74030c1700b5058025812a07f02080fc06c028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e105e6813bc13b6089101bb813c4097604b9064081dac12e6096f0006817640bba062d0321818dc0b92078103bf80064015e00a503b181da412be035b001981d9c026a03b301e08278c074e091b0484824440eca0277044e81dc401fe04ad00728161407c50033844c8038401fd001983bf8001411ea08f704ed80ddc1426076f00138009400260015001982cb4003200cf01ad82c540ec60819040b8228402560055042f803f4022e006d05d0400661902076b000c803ec14e2048304508108c076607628019c23dc11ea0a1304ed8001406ee0027000a80044004a077f03c08005c04ca000b00e78031c03d6003300b58087c061e0019007d80a4c172e08a105d68037411b202188006c00140eea0001026381de417220aab027581dbc11ee08f5026f8284c18be01e300f28075403c204ef04ed8224406ee04f1025d812e4002e0c8103b5803c40bc200b30013800940026000d03b482cb4033a02c5010b81d8c12be01d1027d814240a0a03570135828240eca089d007d8032c162a0819009580524022e05610148c2b9c0ee501d1800281d8c12be077903b78317c06520bcd000b823dc11ea077f01ad80c2c15e60c5901348166c0ada056b04c181d9c0ee60a09044c8045c10820a2080cec1dbc002e0005009282eb41032077305cb82c5412fe0767043b8226401f6010304b080384173e059c8006c23dc11ea0775026f8284c09de09db000280ddc098e077905c882aac09d6076f062f8075409e2089100598009c002607870008800940bc201e900f180bbc06520bcd059782a0c15020a7f04c88264c04ca000d0005805ac0f06078503c581e3c0f26079703cd80674058a02c1010b808240402076303ff8200c12be0807040081ff40ff207f503f881fb40fd207e503f081f740fae07cf03e481f0c0f7a07b703d88074409f6050903ce81e8c0f5207ab03d781e940f6a092903dd81f040f8e07cd03e981f640fb607d103ef809e610d6021383f181fdc0fce07fb03f581fcc0fdd01d1847b823d414260017000281dfc037a00c701878166c045e097f05aa80622033b08f7000981e1c0022076f04c88264c024e011900be8200c05ae0167814882c4c0ffd00f1800281dd4000204c703bc82e44155604eb03b7823dc11ea04df05098317c03c601db00ec8074c03ce01d501a780784179a04ef04ed8224406ee04f1025d812e4002e0c8103b5806740a9605eb0240816dc0f02016703b480744015e076304af8084c09f60509028280d5c14120765044e828a41086026b013b803c408ce09ad020283184082a059d048d8278a04ef0765041c82274000a076304af81dbc1902076b007f8039401c2076705cb80ecc022e03e301e0804ac18c2057101d58057404db0141002f409ae0ed2075b03ab8116c12fa0405024e80fa414a50213805781d8c0f02000503bc823dc11ea0a13062f807a406520bcd04488005c0efe035b013480c2c061a08cb047580bdc05f209af060d8007c002200130109409a6000a076304af81e041902076b04ca8264c15e60c5902cd831841236097f057480ecc0af901d1864081dac000a07750000812e4097604ef0278813ac11ee08f5026f8284c098e077905c88276c11220bcd055581dbc18be01e101a78075403b201e300ce8152c0902078100e88083610c6096104aa8058c01f901d1847a823dc0eea0001025c812ec09e204eb026f8131c0ef20b9105558001409de09db01bb8224414260bcd03b78317c03c2032901a78079403c601e900ea80764033a016700128009c00220013000a807440a0a0a090284813ec165a0769064081dac0a96048102f58005c0eb607570134821dc08ce0b15020282064082203e900a4824b40ac2020d02cd409a60eea0001025c812ec09e204eb026f8131c0ef20b9105558001411ea08f702778276c06ee0891050982f340ede0c5f00f080ca4069e01e500f1807a403aa01d900ce8059c004a002700088004c002a01d1064081dac0a96048103c0817ac0b6e001703af825dc0eaa075904ba80064172e0117009580624119a0819058a8204410d2016b010f805a4045e08c3019e80d04043200e5063082b34114205a3048f803ec0c16049c8106c247c121e097f029680e9203a30b2d064081dac000a054b024081e040bd605b703b78005c0ebe097703aa81d640efe01d1043b8033406b60b1503b281d8c103202050106829f40682095b00fac3184166901d183bf823dc11ea0a1303b7800140ebe097703aa81d6412ea001905cb8045c02560189040c82c541022086900b5805a4045e08ed01874059e1902076b000281dd4000204b9025d813bc09e204eb047b823d409be0a13026381de4172209db044882f341556076f062f80784069e01d500ec8078c033a054b024081e040bd605b700f480ca406ee00a501328009c004a01eb0019805ac0022001500058074409f60509006e82e5c0ece0019044c80384018600c7007e81d940abe01f4806ec1e0411ee08f5050981dbc0ebe097703aa81d64022e012b00c482334045e033d01a08037411ae024d04368059c118d022f84bb81d6412ea08f1045f805a203a308f5047b8276c000a037700528009c002a0c8103b5812040f0205eb02db81dfc018e01cf000c80c3406820955011540676000a08f5047b8276c06ee076f000b832040ed60127009282eb40236077305cb825fc0ece019d00e8802bc0ec6095f02a4817ac0902059d02db81e0418c2023c80e8c001411ea08f704ed80ddc004e0025000a82064034a001880cec1d9c11320005047a823dc13b60377000b81d84014a0027001280054003200c70061802241422076501f9804760abe095b003fc15240b35001983b382264000a0c8103b5803ec020600ed007081e040b660481021181524076d00018002832040ed60775047b823d4036a001902a5800040eda096103218038c0ef20b910555801fc13b6087501bb822440076019d019480d3c03aa01d103bb804740b6a02cb02f2407460efe000500da823d411ee09db00ce8224403a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5eb0240816dc0f0201cf01a08042418c208d7004683164183d00a58002823d411ee09db01bb8009c0ede012705d6805f4172e003903b381e04039e0076800cc00140eda0961064081dac0eea04fb0284825f416cd000d800281dd4000204c703bc82e44155604eb03b7823dc11ea04df05098317c03d201e300ed8076403a601e700ea80d3c0652) (ReplayFast.packedGroup 1 0x15f03f101de4002e000a054b047a823dc13b6037700128002c004e001103bf832040ed6))))
def a16 : List (Nat × Nat) := [(0,0x3e41ba0d806182e0100054), (5,0x2fc17c08c04001f80f907a030c1700b004c02000f006902f01700b005702a00e006a020), (6,0x3e41ba0c305c02000a8041), (12,0x10007e83d01ba0c305c02600a8040), (25,0xa0030010007f02080f005e020), (63,0x8003e41e20ec06802c0152070), (82,0x5f829011807c832018609804001f40d005e02c015c0a805002000e006a020), (87,0xe805e82e016a0b305802a4110028), (142,0x8003f41f20f106802b4152070), (179,0x133881c1c80dd06a830c0f207501a8078032015), (232,0x10007e03d01d00e0064030c17009404001d00b805802b81500a004101a00a0040008), (250,0x14c08003c41d00c305801fc0e006f02e014008800c), (262,0x140078830c16208003f8104070020), (265,0x37719d41b405a), (279,0x15206181ec0a8053), (308,0x2000fe074030c17007d03801b40a8028), (309,0x8003f41e80da06183041700b70580270128034), (310,0x2580ac026812c08a03c01800b404800c), (316,0x37719d41b403b), (328,0x8003c41d80e806182c00e004e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7004b80b34059e0311006982c3c16220bed03c0820bc10aa0373049a80dd4142204fb00404025e0002077d0053800140eba0c6703ba800ec002e0c8103b58264411ee08f503ad81d5c12ea096f010b82c340ec6095f047c8278c077a03b303b382264012e04cb027d814240982037301ba82954015201c900df803ec0b3600c700648247c122a03df01cd80dfc14090097864081dac000a075d0633800040efa021703b1823e413c603b303b38226411ee08f503b08257c161a03bd052e8029c0eea003b000b81dfc037a0bed00638166c01f6091f04ea80e6406ea00968069c00040efa00a70002802640ef20775001d81d7418ce0c5f00f18074c05de032900f08224c03260017047b823d40ec202cd016780c44161e0bed03c080dcc126a03750508813ec01a6010900df81d940392095b05918166c0ad6098705ea404ae10c6089905c082c8a0213000504b0802a412360c788069c1dd411ea0761047b8284409f6000103be82c44014e075d001d8001419020c65006580206015201bf007d803f40eca00c9004080724050500a98002832040ed6096100544032e113208a103b381d8c172e054d05d6402a60eba08f504a5825f4093a09e501bf82d120133000103be800140eba0c6700c981dd400760017064081dac132a0991047b823d40eb6075704c48140409fa04f7027f825341412077f05f6802641616088704e180e7c105e0919047c8319406fe059b03b1824b415e608a1010b80fa40ace02cd022880cb405be01bd00dc80fca0133077f000081df40326075d03ba800ec002e0005064081dac0ebe0977047a81d6c0eae037301ba81da4014e00c7005480b34065a02e3017680c3c188e030b004c8238c18ca02310479822ac13ca038301c080dfc125a0caf00f8805bc118e022f0156802be023201828054c1dfc0ed200c703be8029c11ee08f503b08085c161a076306238257c11f2031d01de8013e14ba00968007c1dcc0efe00c703be8029c059a032d017380bac146e01bd0185804bc0eca014104ad80574001b056f02cf400060eea003b00008013c0112000f00068137c0eed0089847a823dc1902076b02218276c086a05d102ed82efa009f000503ba823dc11ea0b9103bc8131c09fa01b504588282200770503055581de2001b08f5047b832040ed6000102218276c0016043b03b6811040ec608a104478001406ee043503b48111c0eea075f00078131c09d6000d03bc8071c0ede078100f08075405de01d9007d803f4004e002501328022401c2001301cb8013c00aa0767010282a4a001f0c8103b5800040876076d022081d8c114208f5047b8110c13b6088f021a81da4088e0017000281dd4177e04cb02d5817540efe00c7007d80784063e003b04c4813f4188e0a088006c32040ed60001021d81db4088207630450823d411ee044304ed8223c000a0377021a81da401ea0447000b81dd40ec204c702ef81de4038e01e100e9806fc01f6076500638032412b60a11063c8157c1785000b800281dd409e2019500da40006000a0775047b823d4000204c70277813c409d604df03bc8276c0ede0a1305c882aac06ee0891062f8074c03c6000d03b68190c0016000f03b4802bc05960bad001c802a2015f000f03b48002c0eea0001025c813bc001a000503b68190c0032077f04b08131c0ef20b910555813ac0ede08f7047a8137c14260c5f00f48078c03a6032905e68276c112203770278812ec1902076b005081e0401520bad008b8152c0bd605b705d8803c40312001f00088004c025600ca8054c00140eda096103bc823dc11ea0a1305e681dd41556097304b881dcc172e097f03b38029409220939022c82e240eca04f904c582824096a0843053b402960ee6097304b88029201430005064081dac0072048102a582eb2001f000b03ba80004097204ef0006800140eda0643000c81dfc12c204c703bc82e44155604eb03b7823dc11ea04df05098317c03d201d501a780ca4179a09db044880ddc09e20c8103b5802a4001e00ad03b1800b40a9200110009817ac090205b703c0803c4015e011700c48032c014200d300848089402da022e8065c1dfc0ef2075f04bb81d540eb2030d0117805b402d601fc8057c1e04000a076d04b081de411ee08f5050982f340eea0aab000b832040ed6097304b881dcc12fe059d0630826b408ee04930052c242c170e098b025a4002e0eea0001025c813bc001a000503b68190c0032077f04b08131c0ef20b910555813ac0ede08f7047a8137c14260c5f00f180754069e032905e68276c112203770278812ec002e075f04bb81d540eb20027000880054001607690052817840b9a00cb016280b04042e0209010081d8c015e095303c08042401e20765053e8067601ae030a8065c029400020775025c8131c0ef20b910555823d411ee04ef04ed82244000a04df050982f3409d6076f062f80ca4069e01d500f1800340eda0643000c8002c06ee04f100138004c0022002503bf8079405de012705d68046402fa0b97001c80b5c0ece0781014380a34163200768052c00040eea04b9026381de417220aab047a823dc09de09db04488001409be0a1305e6813ac0ede0c5f019480d3c03aa01e3000681db40c860019000581da406ee04f100138004c0022002503bf8258403d201e5025d832040ed600a502a5817ac090205b703c0803c40196012b822e8126401ff04110202403c60f02000503b6825840ef20017064081dac15e60c5902cd83184123e09ad006ec11dc092500cb83bf823dc11ea0a13018580c34119608eb04d782c64053e08db011780622014b077f03b7800140ebe097703aa81d64024e012505d68046402fa081905cb800e4162a081103b381e0410ee01eb003b808e4020208d301854002e11ee08f503ba8137c142604ef04ed8001406ee04f10013800540efe076d03218258409d6076f000b802940a96000b016280b04042e05cd005781e04039e01088057c1d8c000a076d0321825841902076b00b8807ec08ea0917024c802bc084d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1690189821cc11a6050b00a38044a02df097104b7815340951016d848f8242c0213097304b881dcc01a7056b0259403260eba077501b982c3c000a0c6703be80b34042e0b0d03b18257c11f203bd04dc80e9c12960097858081d9201030005004c81de40eea003b03ae8319c18be01df017780ca403c20893000081df403260c81047b823d40ec2) (ReplayFast.packedGroup 1 0x11386338317c03d201e3017780ca4179a000103be8064c0ebe097703aa81d6412ea096f018880b540f0202a500b68045c030e0aa3009682eb4104e081100b580454045e))))
def a17 : List (Nat × Nat) := [(0,0xf906e830c100054), (5,0x1f20c302c815c0a8019), (6,0x8003fc1e20ec06802c00e006f), (7,0x2000ff07e03e01e20d0067030c10007403801a00bc05c02c014009a049023010406a008), (29,0x6e835418605d), (39,0x9a02d01520a5051021810807401e00e006a014), (64,0x8003741b00c305c02000ae054028010406a018), (68,0x10107c830c172054), (75,0x140061830015808003e8104070020), (76,0x4001c20dd06c030c17008002b8150082018), (80,0x2900ff07c83d01900c305c01e00b005702a0140080008), (82,0x1fc0e006e83581a00c306082840bc04e), (84,0x8003f41b40c306082e016809c0440150030014), (87,0x15606b01d80ce05802b8148092016), (100,0x5e02800f806c030c1700b504001f40b005402080e0040018), (101,0x5201e20e906181a00b00570280104062008), (105,0x7f83c41a00cf065031811c04e), (110,0x8003041700b7058028008003f), (120,0x8003f81d00e006182e010007d03b01b40bc05c02c0150080020), (127,0xf707a02fc1780b805b82d4128034), (132,0x1fe0f1068030c11c04e), (137,0xfc07883801ba0d806b03201860a104e026410007d03a01a00c205c02b81500a0016), (149,0xff07e83c41d00c305681c0082031), (182,0xff078830c14204e), (183,0x3c41b00d0064830c152088), (206,0x17c07e02000fa074036017005a01d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95f00a781de4179a01c700f080ca403aa02ef00f28078c004e0025000980054158604c105878132c05a2077f015780aa4054a0781013281d94160200cd051b808e40616077104898247c04ef0af30256409960ef2000503b18257c002e03a701de8246c11fa059b02ce8158c0ad60b3d03b9408e608ea049d00efc0fd4084d014f8002804b40002077d058682bfc042e076304af8037c0b9e008100598223c032e0775001d8005c1902076b04ca8264413120501027e813dc09fe023905598166c0b3a077f01d982bcc0ece0567044c80e9c043603bd048b82424029e00fd0068803840a7e0b6903c082f341792011704208094c0ad609e880a7c1dfc11ea08f70504800040efa00b304478065c000a037703ba800ec020e014f018f8009c004a0013056182c3c165a027701854034611320c8103b581dd40eb60757007d803f401a200e1054d81e0407d20bd68096c037c0002077d0040802cc111e019703ba800ec000a01fd009680626173207788096c00040efa008100cb8223c016600df00988001406ee097104b7826240312012d04858245c0a660b69025482eb2025b001700008037c0b9e0189011c81dd40102088f000281df4032e00b300fe82f24025a04ff03bf813dc0a02013101bb8099403be0899045081d9c0ec60b97047e82eb203bf000503ba813fc0efe0989000b8062400020081006f8173c0a0204f700968223c0efa01970059807f4179202390132824640b360af3057f823d411ee04fd050480ddc007601df001e8009c004a02e501748004c158600fb0596809de019e0149008882c5204cb0aff0002826240efa01970447802cc0262037704b8825bc09520bad05cb81d9c113201df00f8408e60eea04ff03bf813f4000a098904ca8264412c201ad04a78166c093a0af3010cc11640acd018983ba80204111e0005000081df4032e00b3006f807f41792012d027f81dfc09ee050104c4804c40b9e0377000b825c412de00cb00c481dbc15ca04a7047e8245c0a7e0205010c808c605ca02db016f803ec004e002501f98033c00260ac3010fc205c1629021983be832040ed6077503ad81d5c059a02cf001e82c4405520107002c81e04160200fb01f9814640eca00d101d6824b407d204068102c1d8c0eea04ff03bf823d411ee04fd0504813dc000a098903be8065c06ee0c8103b5826541322099304cb81d6c0eae01ad024e8116414da0765049d814440a320515011981e040ace02a902cf82d3c0b7e0c61016f8108c0322057c80fec075405de003c80c4c00140002077d00408065c111e00b3006f804c406ee00cb03ba813dc0a02098902e78062403fa09170251814fc03be0bad001e81dcc172e02e5028981d9c01fa00e103c0407f603120005000081df4010201970447802cc01be013101bb8032c025a0775027f81dfc09ee050104c48173c03fa01f1048e8077a026301310173800f203fb0189009681dd409fe077f027b81404000a098900008037c0b9e077d0040802cc111e019701bb832040ed6075b03ab8032c03e20107016d82c0401f600fd016782aa40eca00d1015781e04091201df0489814cc12860621030e824b412da01fb82c180f7a03bf000504c48077c0a7d01f183be802cc111e0197000280ddc0eea003d00138009405ca02df000982b0c01f600cf058a82064102e012500b780fca03bf077d0002832040ed6075b03ab8041c05b600fd016782aa4055e07810533814640912024300dcc24b4032b03e902134062611ea08f703ba813f4141204f702808001413120001006f8173c0efa008100598065c06ee075b03ab82584035a094f05568127408b20a6d03b2814640a2a093d041c81e040ee6036d05548045c124602e702518049a025b0775027f81dfc11ea08f7027e8282409ee050100028262401be000103be802040166088f00cb80ddc00760017064081dac051e00c7016680b94065a02db0173828dc188e002503b28032c158600fb05a88253c0aa100df80408223c0002077d00cb8001406ee0775001d8005c1902076b04ba825bc18ce00df010b82c340ec6095f047c8278c077a03b303b382264025a0779062f80ca403b6014702cd8061c0ed2037301d381304161e0765026581dfc15e60a3480c3c00040efa0775001d8001411ee08f503b082974037a01c90282815840eca0a0900c1c030c16b1014783bc823dc11ea098704c1825fc1412077304208291a025b000504af800040efa0775001d8005c1902076b04ca8264413120501027e813dc09fe094d02cd81dfc15e6056701d380f6c0ed20551010d4037e000a0c67000081df4010200b304478065c06ee0775001d825c412de00df03bc8317c03c202ef00ec8078c059a02cf058782c4406e6039505d181da402fa012704c381ba40952016f006580fcc021f008b007d4037e000a0c67000081df4010200b304478065c06ee0775001d8005c1902076b03af825dc11ee08f503aa81d6413120501027e813dc09fe094d050481dfc17da02cd017280cb406a602e70177828dc17960765029f8256c0096012d00a3805a40b36059d062382bcc019e031300b582eb4024a012700b081dcc172e010f008c81e040ae60767053e80aa401be033880b5c25c412de0cac80b4c1dd40ed2037303be82fb4059a02e7016f80b94000a0c8103b581d6c0eae0c65006580e8c01f6037f0068824b407d2040901d680e9c07e5014783bf802cc111e019701bb806f4018e059b0065803ea025b094d03ad81d5c0dd2055105d68113416ba07728040c00040efa0775001d800141902076b03ae8319c0326008103b68066c12c2094b03c08038c09220493011d81de412720471023b825f4069e011583b380266134a098b000d402060002077d000281d7418ce019303ba800ec1902076b04ba825bc01320779062f8224c179a01e10177807a40102076901b981304161e04cb03bf803240162088703b18242c122e091f04e880e740706016f008980afc17620b6900b68262c192d011384a281dfc000a077903ba800ec0225) (ReplayFast.packedGroup 2 0x97d05c240266000a076d04b08038c0ef2000103be832040ed604910249824e408ea047704be802640f0100df800281db412c200e303bc800040efa0c8103b58066c1296078102488124c12720471023b8045412f900cd800081df401020197000280ddc0eea003b064081dac12e6097504b78223c016600df02e7804b4161a0aff010b808040ec6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x99065b40a0e03c6077d00cb8001406ee01fd005c81d8c175a098700a7c23f402dd012d800281db412c20c8103b581dcc172e097f03b3802641216094705b48262c022b) (ReplayFast.packedGroup 0 0x2660eda0961064081dac0926))))
def a18 : List (Nat × Nat) := [(64,0x2000dd06c030c17008002b81500a0018), (76,0x5f82000f106e830c1700a0040015c0a8040), (102,0x2000dd06c030c17008002b81500a0041), (104,0x2800e106f83681860c005c02d414809c04001f40a804101c00d005e020), (111,0x2fc10006e830c170099040015c0a8040), (135,0x2800c004001d408203801a80c004a020), (137,0x7e03801ba0d806b03201860a104c82000e806802b81500a0016), (138,0x2000da06183041700b705a82c0138040), (150,0x5f82000dd06182e016a08002b815009c040), (152,0x5241f00d8061826010006802c0150070020), (163,0xf1070034418608002c015c0a004901800bc040008), (167,0x1e20d806803241860a9), (180,0x3e01d20da06c030c1800b8056828013809904001f40d005802b81500a004101c00d0040008), (181,0x1d00d80680324186099), (193,0x12c05601b009a04101a80c005a024), (195,0xbe04b01da0dd06182a414a08002a010406a030), (196,0x2c00f1070030c0b805802b8140082020), (202,0x7b02f81760b805b82d412c036), (220,0x7b036817c0b805b82d413c09c04b0248114036), (239,0xf607a82f817a0b805b82d412c036), (248,0xa404601f00d8068030c18009804402000fa06802b81500a004902080d0060019), (253,0xf107783a41780b005682a811802c), (254,0x5841f00d8061826010006802c0150070020), (258,0x4001f00e106f83741860c105c02d41600a805001c00d005702a00e0060019), (268,0xfc07683a81c80cc06082f416a06c), (271,0x6182500a8034012807002a006), (280,0x5e41aa0c306002a013008003e81a00b005702a01040700340180080032008), (284,0x8003fc1ec0f506082e016e0b5058028012c036), (306,0xbe05e029814808003fc1f80f807403801860b805a82b412808003901980bc05802a00e005002000b8054010006), (315,0x1e20d006683281880c304601f40da04c), (321,0x16107c036018609804001a00ae054028013c040019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x893000081df4048a003b000282f34145e01e300ed80784097604b9064081dac011a029904858245c123e017d04c6813ec1316077f05b482eb410aa082d03b1804e401f600a703b4808cc13ce03a701d98100c0ece040d020a800cc01ed017d83ba80204098e04b9025d800040efa0245027680334011a029904a082514071e091d03b7813840ef20893001d80014179a0a2f00ec8079c05de032900f08005c1902076b04c98265c0eb607570496805f40ed202a101f4802c40806040503b18114c08a209630213810ac055e05bf01d980ee402da076705938045c04a6084102b58056202fb07790449800040efa0775001d8001411ee08f503b08029c037e0309016681d940f02028f00e4807441421008d83b781de411260775001d80014179a0a2f00f18076405de01d500f0800040efa097304b880ddc01660bad009380c24059a02cf03b982e5c02fa078104bf81d9c0062056b044c812cc163a00fb04818262c011a02a0814cc1ad4019a077500408131c0002077d0122800ec0ef2000505e6828bc03b604bb025c832040ed60663014d81da4053200b1033781d8c11f203a101c180dfc06ca023304af80a0204670765044e81da411ee08f504958249c09f204fb050481dfc0272046d0119820e4080202b181d58017a0503076903ba80204097604b9064081dac11ee08f503ad81d5c0ec20281050881424125a02ab822980a9e07d204048140c1dd4010204c7000081df4048a003b03bc80014179a0a2f00ed812ec0972075b03ab80a7c1272092d04b1818340501029f809c81da41902076b03ba823dc11ea075b03ab81014080203e901d380eac125a0765028382274053d0281836981dd4010204bb025c804e40d1a08f903b481a0c019a0693027681dbc0d3204e1026381de41126000103be809140076000505e6828bc03b601e1000b832040ed608f703ad81d5c1272092d028580fa408a2096904b38260c0806067903b281b3c0cea03ab044e8199c050203b301dc81d9c0b360b27001982bcc09560781002f8248c0ad6084501b740a060d020691032f81a9c0eea00810263800040efa0245001d81de4000a0bcd051780a0403d206af0354812ec0cba04b9036281acc0d1606cd03568005c0d8206d9064081dac0d0e06a504b981a6c12ea06a304b881a5c12de069504c98265c0cda04290157816fc0d8e0bb1034f81dcc172e0b8b02b5819f40c3606bf02cf81b5415e602a3835c8195a0533029b0066802040eea04ed03b78131c0ef20893000081df4048a003b000282f34145e028100f18076405de01e1025d812e41902076b018480b3c0f0202af014c80a84131a04fb04c581dfc0c420b8b024482eb410aa0b78814cc00141902029903b540a860ed20c8103b581dd40eb60757004b81014080203e90496814240efe0b0103b280e9c075a07630450820b400a1009783ad81d5c1272092d022981144012e077e814dc03340102077502768131c0ef20893000081df4048a003b000282f34145e01e3017780ca403c204bb025c832040ed608f7047a81d6c0eae07610053806fc061202cd016781d940f02028f015780724142204fb028480744125a029981bf81214053501d182f8803e608ae06148066c02040eea04ed03b78131c0ef20893000081df4048a003b000282f34145e01db019480784097604b9000b832040ed6096104a580334161a021703b1823e413c603bd01d981d9c113200f901d080ddc028e059b00c381da403a2048b00eec1034080901d183ba80204097604b9027681dbc0002077d00668085c0ec6000504b082c3411f203bd064081dac13c603b303b382264098e0245001d81de4179a0a2f01948076c002e089304a58078401f203a101bb8051c0b36018703b48254c0eca059d037781bb40dc204e101408079c13260997024e8036c0c1603f1002f81dfc03a20427042280aec0b7e061902b58293c171500f9864081dac07660767044c8252c000a0961000081df40eea08f7047a81d6c0eae037f020f81064093a00db007c8116408b603ab053680a840ec900f9806d824e411320991047b823d40eb6075703b482954014e044d0081824b401c2098d04c5803de0c4207808066c252c000a0961004081dd409da04c7000081df4048a003b03bc82f34145e01e30177832040ed60995047b823d4132e0761006680ddc0166039105d680c24059e077303c080abc14ca056b024e8109c0c46096504c681bd406e205f68066c252c000a096103ba80204098e000103be809140076077905e6828bc03b604bb025c832040ed608f7047a81d6c0eae0299006681da403ba00b1007b803e40ec608f904a980e84077a076501bf80a5c0756045b053680a860efe04f9014fc2824053b023305ac407761296008103ba813b4098e000103be8091400760779000282f34145e01e30177812ec1902076b047b823d40ec202cf00ee80abc14ca037f014d403361296000504b0802040eea04ed0263800040efa0245001d81de4179a0a2f00f180bbc09760c8103b58029c019a02cf01bf811cc055e029b81d080d840845029984a58001412c2008103ba813b40ede04e10263800040efa0245001d81de4179a0a2f00f48076c05de0329025d812e41902076b04c8823dc11ea099303ad81d5c18ca055501d080e0c06fe00cd03b48254c0eca089d00ee803dc052e045b053681dfc10e604f90504828dc04660839015e80a1c051a030d0030823a418350297824e80a4e081e040480eec252c000a096103ba80204098e000103be809140076077905e6828bc05de08f7047a81d6c0eae0761018480b3c0f0202af05328127408260a6c8066c1df411ee08f503b08029c059a02cf01478299414220bbb024e402060002077d03ba800ec002e0005064081dac11ea008101bb8065c019a076d04b08038c0ef2089100e380d3c03a601dd006f8173c025a0283058682bfc042e0763004c8245c123e09e301de8167413ae03b301d381d9c0eca084101298225414f2007303b8811dc09f20b84804cc02640009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b7064081dac0cc603a101c180dfc0501017d864081dac01020775027681dbc0002077d00468085c0ec6000504af82c3411f203bf01d981d9c113203bd00668131c0ef208930122800ec179a0a2f00ed8079c065201e1000b8029c030e0ca302cd8168c0f02012384bf8051c0ade077304238048c02b1008d8066802040eea04ed03b78131c0ef2) (ReplayFast.packedGroup 0 0x1878066813b40ede008d010b81d8c02fa095f0586823e4077a076901d3808cc0cde))))
def a19 : List (Nat × Nat) := [(64,0x10006e83601860b8040015c0a8050), (70,0x4001ba0c305c026410006802b81500a0041), (75,0xa003741b40c306002f416a09e0400104070020), (76,0x2fc10006e830c1700a0040015c0a8040), (102,0x4001ba0c306082e013208002b81500a0041), (123,0x4001f40f606f030c17c07e), (124,0x8003f41f40f407602ec15a07c), (145,0x14e07f83c41de0e0068830c10006902f01600ae05002480c005e020), (190,0x4001ba0c305c026410005702a0140082035), (195,0x9604001f00f407883741b20d506182e014009904a02000f205702a0140082018), (232,0x8003fc1fa0f407602ec15a07c), (238,0xf405f82f01700b705a829c128034), (281,0x12c07a03741b60d506183001700ac0548250082034), (329,0xf405f82f01700b705a825c128034), (331,0x8003d01820bc05c02dc16a0b0050025c128034), (334,0x9602b00fa04d01e00c005a024), (335,0x2580f406e83681860bc05c02a413c09403e8150082034), (336,0x28012807a03741b40c306002e013c09404001a00a804902080e0068020), (337,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea074839c1ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc065832806c), (339,0x7a02f01760b805b82d4128034), (341,0x7e83d01760b805b82d4128034), (344,0x2580b505602a414a06c01e00c005a00c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf03bc8224c038e004180f080bbc03b200fb01668022c07e5000f83ba832040ed6005102198000416160375021f81d8c000a0c670416822840102077d005b802340076001703af825dc11ee08f503aa81d64131204fd027f828240efe0bed00638268c14920a15017280cb405ba00430020803ec037a030f0643822141126059f029f8012c001e078101128048414f9000f83be802340ad60773008b8003a011b019300cb8066418ce075c8040c00040efa00b703ba800ec000a0c8103b5823dc11ea04390217810dc13b605cf03b180ddc032e088f0263822840ef201c700ea80bbc03b2032b0012401460002077d03ba800ec002e0005064081dac132a0991047b823d4010204c7025c812ec048a077905e6828bc0652034f0177801440eda00df004c82584128e09db000c8245c123e077f004682c340b36010305798085c0ec600a503b48018412a604f902b3402960efe076d03be823dc11ea0761005680a3c05a2030b0532803540931008d83ba80204097200510263800040efa0245001d81de4000a0bcd051780d3c01be001903bf823d411ee09db01bb80264123e076d04a38258403c602ef025d8005c1902076b03b0806dc0ed2012d05d680184131a04f904c5802340ec600b9016780abc05520a65007b402360ed2077f04b0826541322054d04a98166c15e605668030c04540ed9005183ba80204098e000103be8091400760779000282f34145e01d300ea8078409760017064081dac11ee08f504498023413b6037700598009c004a0013002882c3400c2090b048b82474123e00ed03b482cb40206021703b180ef415d203a701d981d940ece089d01298217c1082016d00528133416d1010384b8825bc094a076e8076c005c000a059b03ba8131c0ef20893000081df4048a003b05e6828bc03b601d3017780ca411ee08f500de807240a0a0c7902b081d9414120781044e820e405520067851680b4200c30001002882c3411ea08f700468276c000a037703ba81df401020245026381de41126003b05e6828bc03aa00b30013800540026002500ec8074c03c204bb000b832040ed6099304cb8018400ce0b2d007681d8c11420217007e803ec10be076f052f821dc09ba0987058a81674102e0055003681d9c076a048302b6828cc084500ed847a823dc011a09db000280ddc0eea000103be80204048a04c703bc8224c00760bcd0517807540166002700098009409760061003382cb40ed20051058680054002201db00e98079403c204b9000b832040ed6075b03ab81d8412be00db03b2808cc113a0b01007e803ec10be0a11043b8119c10860509028282c54080a0a09040c80fa4166a0149049681584090e059b030a80e9412fe06170266814b201b7076901ab80e9c0efe0139007d822641142008785b281d9a00cf0001002882c340efa08f5047b8023413b600b303ba80204098e07790449809140076000505e6828bc065201e1000b806fc0eca095b00e48166c1236098703b78085c0ec603bd01d38021a00c30001002882c3411ea08f700468276c000a037703ba81df401020245026381de41126003b05e6828bc03aa00b300138004c0022002500ed8074c03ca032900f0812ec0972001704c881d8412c2025503b482cb40502076304508085c0406020b042f81dbc130e059b007681d9400c2048b0200800fe007e03b08030c1d940ed2000504b0800040efa00b303ba800ec1902075f04bb81d540eb2049d006d8116c0206077f057980c2c061a005f003080a1c11520b19040b8019c01d300e90077c03bc102100ed859681da4000a0961047b823d408b2056302b28127414120149007682064034a0a3c8140c23d411ee008d04ed8001406ee0775000081df401020245026381de41126003b05e6828bc03aa00b300138004c004a04bb012a82cb40ed2001500e9812e41902076b04a981d94113a085f042180a04123608fd027a8133c099a0b6904208092c0ecd029981d98108a0503077500408131c0ef20893047a823dc011a09db000280ddc0002077d0122800ec179a0a2f00ea802cc004e00130012812ec04aa0b2d00e9812e40ed2095303b28227410be084304b080144161a0017064081dac0eae0b4d010b82ba40766076700a38166c12460937025580db204ab000504b08000400a20b0d004681dd4010204c703be809140076077905e6828bc0652001700c38166c12360987027a81c3c0ede0087056e4061e000a0961000081df40eea003b064081dac037a050903058127402cf04fb04be4021e0002005105868001411ea08f700468276c06ee077500408131c0ef2089303be8091400760bcd051780ca4002e0c8103b582644169a021701de82ba414aa03b300e481d9c0b36089900a34014611ee08f500468276c000a037703ba800040efa008101228131c0ef20893001d82f34145e01d500598009c00260787000a80044004a01e300ec8074c05de01e1025d8005c1902076b04c981d6c0eae0761016680b3c055e02a90156806040f020803027a802540ed2005105328021c084e03e9012a401460026000501bb8059c0ec608a10028803ec02fb081700d24059e000a0987000b8257c11fa054d05a6816740786056d043b81d9c019b0899007d40256132201668043c0014130e02a903c080abc1902076b047b823d40ec20961053281274084e042304b28021c0ed20b2d022c81d94113a085f002981d9c076e084102a682f4200a703b301da8014c0ec5008784cb81d6c0ec20095004380faa011b077500408131c0ef20893000081df4048a003b000282f34145e01db00e980ca403c204bb025c8005c1902076b03ad81d5c09da076f006680234161a021703b18257c11f203bf01de80ecc0ece017d03b480e9c0eca023301298061c123e094504a08166c125a03e902028025c08a604550161806ec0efd0253844c81de4112608f7047a81d8406ee00b300a382c0401fa0a110070831e40f01018783ba80204097204bb0263800040efa0245001d81de4000a0bcd05178076c030d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb70002802341902076b03ba810fc0866004105858010c0726076504ad8003a0087076300028319c105a08a103be81dd411ee08f503b0831d40186010d016f803ec13460893063d401060ec608a103be800ec098e04ed03bc81dbc112601c7041680102001f0c8103b580144087e07630450802040002077d005b80014011a0775001d8319c105a) (ReplayFast.packedGroup 1 0x45c078405de01e300df806dc059e00c103b282844055200cb009581e020087077504ba825bc0b9e03f701fc81302001f00510040800040efa))))
def a20 : List (Nat × Nat) := [(7,0x4001ba0c304c82000d005702a0140082035), (31,0x7202b01500a5051021005a029), (32,0x3e01ba0d906a830c1800a804c82000d00580280104070035), (33,0x7c03741b00c305c82600a8035), (40,0x8003741860b8040015c0a8050), (41,0x12806182dc15e0a703400e0060008), (48,0x10006d030c1700b705a82c0138040), (51,0x5e02580f805602000f2076036016007003501800b402a00c), (64,0x3741860c105c82000d005702a0140082035), (67,0xe806182e016e0b0054829005c028), (69,0x16107c03c41c00d90618300144098043021010007903801a00b005702a014008203801a8080032008), (70,0xf106181e40b2057), (74,0x99c40e0dd06a830c0f207501a8078032015), (102,0xa0030010004101e00e005e020), (109,0xa003d01d00c306002e016e0b005682a412808002080e0068020), (116,0xbe03f010807e03a01b00b804401e009002800c004), (118,0x4001d00dd06c83401860b0040015c0a804101c00d402a008), (119,0x4fc084022009002800c004), (129,0xe8068030c110048), (179,0x7e83741aa0c306082fc16e09c), (190,0x6182500a803d01a009402a006), (195,0xbe04001da0dd06183041700a00400150082035), (332,0x7b02f81700b705782a412c036)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d503b1825fc0ece0b0f014380a3400ee037905c180c1c0022001300678053c0ede00ed808c8049a019f02f703bc81d7c12ee075503ac80964118d00b18002823d411ee003104ed80ddc001e000103be802340eea003b0447802cc03fa013100c4813fc0c92063103bf81e0405520b4f017280cb405b602df00138009400260ac30587802640162076f057f81534019603f3007d8205c019d00b183ba800ec000a000103be80234006208f5047b8276c06ee00b30447807f4031204ff0007818c40f02077f015482d3c065a02db001282b0c161e009900138004c05d602e5027e828240a62064904c4804c40162011700e0804bc02220b15043b829c40616030f007d805040662084b00af402c611ea08f704ed8223c000a077d0046802cc02620b9705b481d9c1212089900f8402660efe08f5047b8276c111e00c700e780c3a0063000f000081dd400760005064081dac0062076d00cd81924062207808018c00140002077d004681dd400760c8103b5825d412de009903b4810cc06e604c105878132c006200b7017780b34016600b1044381d8c122e091f00b780e7413a203830089400c60eea097504b7802640ed2037302608132c0efe00010587832040ed6043300368003c000a077d0046800ec11ee08f504c48140409fa04f70324825340c62053105048221c0f0202cd015480b94065a02db0173828dc0eca095b007680e6407460377044780e0c02d2003100b582d84024a0127045080444023600fb0067c033c162900ed84178242401bf08fb05d682da20133000f0002800040efa008d03ba800ec014e00990184802dc0f0202ef031380b3417da077e804cc00040efa00a700368003c000a008d03ba800ec11ee08f504c4813f409fe06490318814c41412077f03c082fb4018e0aa9017280cb405ce02eb053880c2c061e00e1019880ccc0ece0b9705b78045c02ba015900a08211c025d000f8002800040efa008d03ba800ec002e08f7047a8003c10ca0857042d801440ede006d04ed802640a9e0aff052f8040c098e04b902ce823f40ef200b703b182f34115e08b301a78075405de00b901018082c0ee607710013800940ad605730282800440026078103bf80aa4068202d100e7823ac014b0b1700804026611ea08f703ba8003c00a2006d04ed800140002077d0046800ec1902076b005281db4013204c703bc802dc115e08b301a780bbc0ee2050503bf806dc0ed2042f009640266000a076d04b081dd4001e0051003681dbc10ca000103be8023400760c8103b5825c412de05cf0253810bc122e00e3004c80d3c016d00a5847a823dc0eea000f0028801b413b6085d042d8215c10ca0005000081df4011a003b0597826441326097304b880294016600df0263812ec0ef200b70457822cc03aa02ef00ec81dcc0ee20027001280b34059e0505027c80044002602a9015681dfc0f0208030146815ac100e07ff0259820041212090303fe82d340f4a03f3040b82cca01bf000103be823d411ee077500078014400da09db005981dbc10b608650002802340076097304b8825bc03fa04a7005b8245c121204fd027f828240efe08b30456814fc0ee60b9700258144c0966076703c0815cc055200e1005d82d3a014b08f5047b81dd4001e005100368276c000a000103be802340076076100528131c0ef200b7045980bbc0ee201b7028282842014b000103be8029c11ea08f703ba8003c00a2006d04ed81dbc10ba085b043280014011a003b000b825c412de01fd02e78010c15fe0ae5025381534122e0763005b813fc014a077f00638268c01ab02e5007d402de0ef20bcd0517402960efa00a70388808140a7d006d83b7800140eea04ed063340146116e08b105e781de2001f0005000081df4011a0775001d8005c1902076b047b823d413260051000781db412c20439021e810bc086e09db03b48173c0ec60377026381de4112201c700ea80bbc03ce002700128004400260787000a82c34042e020303b78200c130e009502ce80b440552078102b5815b40ade0773002cc1d9c00ab08410550400560efa0993016680b3c012a02ad04014003e00a20005000081df4011a0775001d8005c1902076b047b823d413260997005b8003c0ed204330217810c407da09db03b180ddc111e08a1002c82c34042e076f057f8297c09ba09870263812ec0b3a018900f08075403a601d9007d803f4004e0025000980054165a0877042f82c54102e0055003681d9c076a048302b6828cc084100598028832040ed6000f03b4810c40ec608a1047a823dc086609db04478001406ee042f000081df4016e008d03ba800ec00b204c7025d8062403c201d500ec803ec004e002501f98004c02f900598028832040ed6000f03b4810c40ec608a1047a823dc086609db04478001406ee042f000081df4016e008d03ba800ec0eb6075704b8825bc03fa013100c4826240a0204f7027f802940efe090b04898245c0a66094305b4824b4175a04a90253807c4020e0059016d803f41602009701f980b3c1552047d03b280eb4055e0781030e8160c0187091d01ee402960002077d0028802dc000a008d047a823dc1902076b000781da4086609db0447807f408620763045080ddc07da042f03ba8262409fe0bc903bf814fc046207630450823d411ee09db04478001406ee077d0046832040ed602cf001e80abc05520107002c81e0401fa0a67024481464048604210045c014c076d000f800081df400a200b70002802340eea003b04c8823dc11ea0993000782c34010209db002180ddc111e04c703bc8071c03c201d501778009c004a0011000981e1c011601bf03b28256c01da098703b7813d40412020100c081ffc10060b1301684022e000a08f5047b800040efa0b0d00408276c06ee0043005b832040ed60961021b803b40ec60987010b81dba01030c8103b581dd4087e0763010b81dbc09da0afe8007c00040efa0051005b80014011a0775001d8005c11ee08f503b080204001e09db01bb8223c008604c703bc8022c038d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5000081df4011a0775001d823dc11ea097104b7800c410ca085b002881dbc18ce04a700a78276c12120763005c807f4016e04fd029882824115a0b688018c003c000a000103be802340eea003b047b823d4006209db02e780ddc0162076d0324818cc0c7a0779005b81e040efe0bcd044880d3c03aa02ef00f1807f4050602a9005c81dcc172e) (ReplayFast.packedGroup 1 0x2e6017200b30053826e40ed100b983b382264000a0b63017280b8401630a4b007e400c6001e))))
def a21 : List (Nat × Nat) := [(7,0x2000dd06182000ae054), (10,0x81c2f00f806e835418608003401600ae03801a8078032015), (24,0x3741b00c304001a00ae054), (40,0xdd06a830c0a2049), (42,0x14e06701dc0dc057028013c05e017), (44,0x29c0ce06182b80ee06e02b814009e017), (54,0x6182640a8048), (64,0x3a01860b904c81e40d2054), (69,0x12806182dc1500a703400e0060008), (76,0x5f02300fc061826010007f03a01700b005702080e006a008), (82,0x3d018607f03e81ec0ea07203301900a803400f006402a006), (88,0xa004b81800ae04001b808203e01c00c005e026), (91,0xb003c41c00c304001700b0057), (92,0x3e01b40d806a830c1800ae054828013809904402000fa07903b01b80c005802a010407c026), (97,0x3b01780ad052028411802c), (103,0xe006182000fe07d03d81c80cc06402e01600a003c0100078028006), (106,0xbc830010004101e00e0060020), (111,0xa403781a00c304c823811206802c015c0a0008), (118,0x14806401a00ce05802b8140092008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ff04018031c0ed20b2d02188036c0eca0b01044e8284401f600fd042f814140c4e0467043b8210c14120781020282c5401c200e501f4820640ece014901d98017401d703cf01f34031e0132076d047b823d4006209db000281dd40076000103be80234004204c7005b807540ef2089101bb8009c0026078700088009405de032900f08005c037e0b1303b280b44039202a900c081e0409ea00a584c38273a00bf077500288026411ee08f500188276c000a003b000081df4011a00210263802dc03aa0779044880ddc004e001303c380044004a01e3017780784097604b90007832040ed6005f000a810c40ed10099847a823dc006209db000281dd40076000103be80234004204c7005b807540ef2089101bb8009c00260011001280bbc069e032905e6812e4001e0633031e81e040efe02a9016780b44161a08cb014380a3c01320763010b8080c0ede09870052802ce0efe0781000282584002e0c8103b581d7c12ee0077019e80d040ece047702ba82e5c0b42024d05798231c061a01f300798229c01d50099800280264015b040b03b7402661902076b000081df4000a000f031e81dfc0eea003b004680084098e00b70177818cc0f0202a9016880a3c0ed2042f014380b3c11960961047a823dc006209db00ea81de41122037700138004c0022002500f280d3c179a04b900288085c04020b19003b80cf406820767023b815d4076609e30020c242407c50031800281dd40076000103be80234004204c7005b8078c03b202ef00f081de4097604b90007832040ed6097304b8813b400da0051001881db41126009903b1820b4042e0bad0554801040ee6078103b4825fc0ad604b3058e810cc1206098b0150402660eda0893003681df4002e0005064081dac12be08f9021f8017c161a021704f180ef4076600c703b34017e000a095f03b681df4011a0c8103b582aa4059a0781031381dfc16020139014781d9401f600db042a8032a00630775003680144004204e10002800ec0002077d00468131c016e01e900ed80bbc069e077905e6812ec0972000f064081dac0ebe097703aa81d6412c2043904a5818cc0c7a078103bf80aa4061202d105868085c04120201014780a1c0ec60769047c8254c13c603bd03b280ecc07560767003b82254060e0305017b80be40202005f060d807ac106603830408800b6002603a08010c003c000a000103be802340eea003b064081dac11ee08f504b9825d412e2096f001882c3415fe021701048080400a2076304af8008413b605cf0218802640ef20bcd0448803dc057e00b3005681db40c66063d03c081dfc01ae0917048d824241222010702608046c0ece001f01fe8126c08ee047304d68006c04a20c6104c5812cc0a4d001f800281db40c660781031e81dfc016e034f03bc82f3400ee02f500f48074c03aa08f5047b8276c11220763064081dac0862095f03ba81d7c12ee075503ac80f04005a001f00088004c14fa00cf04fc82a6c022f040d024d400b6000a063303c0818f40efe010100fb808bc12e6097100c5800b4022e089503b981d940966045902c280f7202370431023880ecc0936011981fe80f02020f0775001d800140002077d0046800c4161a0aff010b808240402005100108173c013200f7015f823d411ee09db00568003c0166076d0319818f40efe00d7048b81e04016e01d501a781de411220bcd03b1832040ed6043101bb8257c0ebe097703aa81d6406f20b8300088004c02260767003b80bd4020e0a7d006781d9413f2013b054d8126c022b040d01e04044e0862047101d98126c07f603c0806bc1e04000a00b700f48074c03aa034f047a823dc13b60779044882f340ec60c8103b5810c406ee095f03ba81d7c12ee075503ac8278c077a03b301d381d9c0eca0077044a80bd4020e002d000f8035a005b010100fb808bc03d60005047a823dc13b6037703af825dc0eaa075900168062c02360b2d04088217c001300090086c20fc14f90107817a81de41122075f04bb81d540eb2037905c18035e00220013053e8035c019d00f7800281dd40076000103be80234013200b700f280bbc03aa032900f0823d411ee002104ed81de411220031058682bfc042e0763064081dac0b9e043101bb8257c00a2020100078005c12e6097504b8825bc004e0025000982b0c09820b0f026580b440efe02a9015281e040c66058103b682ca4164a03a701de8246c121209cf00de82bcc165a0b3b05da402660062000103be82c3415fe021703b1832040ed6002102e7810c4000a08f5047b8276c06ee095f03ba80144001e008d001d8262409fe06490318814c401c6077f03c0802cc111e02a9003c8009c004a0013056182c3c05a202e5019680b641602009903b282cb4074e03bd01e08242407660b6903b3821041132085e803cc1d8c0ed60431047a8041c00f20b0103b280e9c077a03c1048480ecc13ae0b69005cc1d9c014f08410039c0944113200238070801ca004300050018800040efa0b0d057f8085c0ec6095f010080824001e008d03ba800ec1902076b0040823e4077e03bd01d981d9c01720779005b82f3403c2034f00ea80bbc03d200f7015f8029c0eda019b04a5818f40f02077f003b80bdc05f202f50080807dc045e010d01bb8008c015a002103b482e0c030a011181c080e8a021b094b064081dac1392039b01c18306a014f0031000081df4001e0b0d057f8085c0ec6000504af8020411f203bd064081dac077e03b303b3802e40ef20775001d80234016e01e10177803dc057e01e904ba825bc016600a703b480dcc137204c101ce82744129604cb01c1819341762016c807bc005c000a00f70063c1db412be08990449803ec01fa00e103c08189c0b02077f05948031c178d00f7800281df4011a0633031e81e040efe02a905f680b4201730c8103b5800c40002077d058682bfc042e076300028257c11f2008101df80ecc0ece08f504eb8003c011a07750280813dc09fe064904a6814e40c620531007181dfc0f02001b007080aa40171) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9900f081db400ba07630450803ec10ee0027000981e1c002201e30177812ec00a2021701678005407dd005d8002802b4000a095f004c81db411ea08f700188276c0eea003b000081df4011a00210263802dc03aa0779044880ddc004e001300128074c03ca01e1025d812e4001e0c8103b5826541322099303ab81d8400a2005f0586808240402) (ReplayFast.packedGroup 0 0x258263802dc03aa08f5047b800c413b6037703bc82244004a))))
def a22 : List (Nat × Nat) := [(4,0xfe07d03d81980c80420178088032015009003c014005), (15,0x4041d00e0068030c16a0a4050026012808e04602000ec06603201700b005702a014009204001c80d005e028), (16,0x1ba0d806182000ae054), (17,0x12e05701fc0dc04101800bc04c00e), (18,0x1f00f106e83641aa0c304001e40b805802b8150092038), (22,0xb8050026412c094044015c02e007), (24,0x374186099040015c0a8038), (32,0x3b817c0b0057829811202e), (46,0x3741860a9040015c0a8038), (57,0x9702b80fe04f02080bc04c00e), (60,0x8c83a01bc0d0061830016a0b004001fc0fa04101c00d8050020), (76,0x3741860c1040015c0a8038), (82,0x3fc1e20ec0740324160070), (83,0x4b815c07f027810405e026), (86,0x78830c152048), (89,0x2fc17c07f03f01d00d0061830410007a03b01c80cc06402f01700a801e), (92,0x4b81860ae03f813c082026), (99,0x99c4ca0e806e830c16008002b8150070035), (107,0x1fc0e8070030c16a09804402000fa07603481980c805c02c015c0a805002480e4068028), (117,0x7502f81740b005782b014c0a2047022805c02a), (134,0x3f81f40f6066032010805e02200e004801e00a), (136,0x6c035c1700b70500264128088), (137,0x3a01820b705a82c015e0a90500254080028), (138,0xe805f82e016e0b305802a4148028), (139,0xc105e02e016e0b3058029c140040), (140,0xf507402f41700b505802a414c028)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x8c004c0f0e001100ec80bbc09760015010f80fca004b000503ba800ec0002077d0046800940041
def a23 : List (Nat × Nat) := [(8,0xb083e01ba0d906a830c15008604001a00b005702a00e006001c00c805c02a008), (18,0x37418608002b8150092038)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1635 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1635 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1635 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1635 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1635 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1635 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1635 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1635 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1635 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1635 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1635 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1635 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1635 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1635 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1635 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1635 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1635 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1635 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1635 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1635 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1635 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1635 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1635 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1635 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1635 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1635 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1635 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1635 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1635 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1635 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1635 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1635 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1635 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1635 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1635 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1635 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1635 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1635 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1635 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1635 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1635 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1635 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1635 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1635 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1635 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1635 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1635 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1635 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1635 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1635 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1635 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1635 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1635 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1635 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1635 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1635 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1635 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1635 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1635 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1635 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1635 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1635 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1635 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1635 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1635 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1635 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1635 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1635 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1635 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1635 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1635 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1635 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1635 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1635 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1635 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1635 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1635 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1635 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1635 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1635 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1635 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1635 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1635 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1635 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1635 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1635 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1635 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1635 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1635 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1635 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1635 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1635 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1635 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1635 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1635 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1635 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1635 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1635 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1635 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1635 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1635 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1635 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1635 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1635 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1635 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1635 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1635 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1635 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1635 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1635 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1635 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1635 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1635 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1635 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1635 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1635 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1635 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1635 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1635 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1635 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1635 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1635 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1635 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1635 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1635 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1635 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1635 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1635 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1635 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1635 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1635 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1635 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1635 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1635 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1635 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1635 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1635 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1635 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1635 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1635 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1635 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1635 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1635 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 23, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1635 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9175) : outRef i%2≠0 → outRef i/2<1635 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9175 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9175 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9175 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9175 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9175 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9175 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9175 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9175 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9175 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9175 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9175 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9175 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9175 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9175 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9175 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9175 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9175 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9175 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9175 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9175 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9175 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9175 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9175 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9175 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9175 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 35, newAt (1600+i.val)<9175 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1635) : newAt i<9175 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
