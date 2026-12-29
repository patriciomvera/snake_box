import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x195868f19a46eb1ba86ef3e3c6e93e36e69b8e4554155c58815a45e73b78edd179926713cd260b8e03a40f203b245d0f893e1827a09dcf7809d8f76055c1553ae41543adcb750c103060ce43211f807df24c88f509788f0095c2551ff47f604d413020088001fe07ee04a01271f94126 else (if page < 2 then 0x6c40de937b1a4e3795b046929ba86e80cbd6e90ce956a55a8337997165bd5766a995956585b166c3cc934fa13e4322983860dd3c2695da502dd0b6f45c91712a658276098b1b449d95c656cb4145357feba62e6cb8f088d22b88972438fad2430fa4b8ed8231e2483b2024806b9aae3a else 0x88722138856214bc56f04bb96e9cb9c2e401aa86d21aeeee4ba385bd169ae7eb8b44f913e9fa0bb8ee9aba36e6eb8f9f461050416105c4291085f157665dfe77fc2a20a7de190a742960a55df8765817105b9d9705b5d90bb02eb5ba66e8cb9b6e3d34c8d37593cd503520d3e37c1a55)) else (if page < 5 then (if page < 4 then 0xb9cee433690dc936fa1908664ca1825209332920a232822c5824a40e8fb9e5a26949a7307cbc02efcc1b305df452ef5f442fe4bb97ca0bf88ae1f263028c092eedf358dd8c078dd5f342fda2a87c922a7bcb2f06bb9eec5b9cae4277808d023148c2bb9a2bb8ad47b61ee07bc217e2bc else 0x8b598839dc58a88b822dcbd12f33bc82f19bc22ee9ba82e74b9116805ac56845a996985a36695979220097815f257b961557bd61886ed5f19a5161c86e25b99876001831d42e515145b830542d51660bd515e61979b91b77d891b648491b4483520c46d520f483af32bc7ef07bba2ec6) else (if page < 6 then 0xbc8ef1cbbb2ecaba8ee96b9dee4791a1b856e01b7c6dbe6a0bd6af54bd1af1bbbaee769081ae96b99ae26cddb259119b276cd644d6ac241a988a74fbd4ef45bcd2f2fbc86f09bbaaea1ba52e75b915a1868f1a376869a2d69923e28fae6048f863e78f7d9ba8e9d9d79dd577e6215884 else 0xb1cac8aab5991964fd91a64759e7abcec775f0d7ec5f1d8b76306ac9a9fd50f58eec294e2d35eafde9da418106227bca2228289feab8eaaeab848d9ab9eae2ab7aaddaad6abc21c2ab6aacaab1171444e7459d28742dd35743dd207449d2474c1d147499d3274daf5cbd6ef55bd1ef36))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xb3a5e43b3b9dcd7732b71750dd467501d487505d447515d476e55bcf6f4dbd6b0edbd8b0f6c8cb0e6c8db0eac3cb22daf9ace2b3ab096c7ab092c27b1e6c23b099a3e690da416901a7d6a06b12ac62bf6ac46b1569fabf3ac3ec76ac52bf26a1ab17afd6b10b226b16afd2c73ac4ebf1 else 0xb62a3c88f263f8ac863feac9e3f7ac82d25ac92b1eb48ab23b622d21ac9a3f6ac7ed24b48ed85b482d9bb6523af8ee2af8b45aafbb5f2d12b656d8989da28589e627cab562f1ab3acfdb5721d4aa5a1ce8736a92b442d0a8106058a9e60dba9d6cf7b3c9fd6b49a9dc7ab1ead7addeb2) else (if page < 10 then 0xb7c263998c6c2cb0cad51974e5cf9742611affebfeb012d2b94b653c94ce531ae3ad66960258b9612587ae2eda49626b8db6ded65b68adc091d647a91e647891da4abad76b5fb562d5ab666b61ad72d5bad7ad9ab55edafb566d98b6e2427919ab44917eb3fb52e462ad06d8cb51ed49 else 0xa24a891a242cbab6e6dbaa112cb4a0468049ffe803a00681fb27a822a0a6ca4a09eca2a0aede5a096828b28eda7a0b2da9b812e089e4e78eb24ac91b25eda09d9277c9e02c7f9dee77fb1fac84b64a7159c4e7109cfac54b786c599cf6de2b15edefb78267e99de6789aa2c42b122d61)) else (if page < 13 then (if page < 12 then 0xb64ed83884618581fad307ba5df0760acd2b315b01b265a4965257f9b176c34b072c0aafaebcdaebca31237c7d6bdf2f7fa41a910b34e911b352cd7b722cd5b362dc9b72edfab35acd9b72acdbb732dfbb736dfcb82e8e6a3968f3a3e2cc8b326dc1b32adc2b712ccbb70edc5a26a894 else 0xbf82fc0bee2fb59f36ba375ad386aa7874aa96051f95be56d959a564956de307445d107435d0c7401cd1731598a6605973611562e56fd5be56f13ff4ff53fb46f919c465d17e454512b43bd0ce2e80b9d2e64a9124d48442052909b83ee0ea04e796b80edf99a06deeb77edbf90c2da1) else (if page < 14 then 0x78d65b43c6e5a33c6659f9675fc27eda41087d9f187c5a08b8225ef686261877c1207f4a3daa86a916ca443d3b65580def2920c7f33648036ad0ca988296f33820df618585e21c306e611585d41c3c6f5092c24818845f517785dc045448b0a002610974247091415f04bc1140448e6e else 0xb512d55b552d42b2aac52afc2c22b086becb0e2c37afb6c1dae86ba0ae72b9bae1ab09ac22b35ad4ab04ad6aa86aba6abeaaf6a66a86ecafad82b58ad0eb3bacc69b0b14eb89adfe9faa7ce9eba9eaa73a9aea97aa3ea87a786a65aa3aa72a7ca9eaa79e992a56623988de74a987cfd0)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x28be6da28966618fb141d1c2aa10994eab082ee0bf82095034ba537f59e268f9a326479e1905f35a9f19adf950b4bd25c7ab6e5e85c32ab9284d50a486d3890d1ead94f9e5f860d87f36c55b9f6c2909b4242b485f89ba22fae1e47b2ebacaeaebaaaea6db0b4f2d7eb6b2d68b47ed1e else 0xa25cd49897e0225e8e85294ea44a9bf69c94cfce296e9a878a8d2a359fc8e3714e8d6894389f4596c6a17ae67db284453f646d76940ec9d6640de872840dbf54f08a48fa916a4e0d09eb01a0c223ed3845e1670f54daba49c481625411ba14d54580ad1935454e09fb79ac284949d7de) else (if page < 18 then 0x5168a93a9098fc6b417a18f69795992197048617ba5f197dbae7a4455f91ce545e1f6697c60374d213f5ae898f379b11698f057dd54e97e8b01d09d9f84620a42a7ca67843ff67a2ba5ae9d8f99ae8c5d5f9a7f364c02c164eea2a64ca501a872316539a6c4846a4d0a1a6c1b65ea7d5 else 0x9bd1a263d10d159bc9ee087e43e9351ea263bc83076dde555653244368284370a95a9e36657eb9b6687e0e0280c9f00d5e5a188e306844b612aa71639e984a9b719f893cea3c6e09ebc6c3280e9e986d09b4d21f8ed16b028a4dc4782a6499de2aa48af84340b909995575ebb30667ef)) else (if page < 21 then (if page < 20 then 0xb4020208100c403480c8018872b9d1a5ad9668cd431e9d557551d536a7e40b902afdebf76fdcbf6efdabf62fd6bf52fcdbf32fc7bf1afbebee43820b1c2c60b2663764f8d2334904b55835b1434499f767da7e706f04ad9f921030f728a0774dae01ae88ccac70898220cd44227c892 else 0x4f2d43a9ee54e2069a4729540b162aad1405029ac86b2aa490a1aa479cc55fdaca88a87ac0a1e7ad27c8a1e8d3116d0362944ea4093be8da0f8437a0e043eb424c8e2a1568b7256e774ae9a6137b0267338d4e3438c4e2f38a007313384c93a71f940acc2cd0b082c30b302c50b382c0) else (if page < 22 then 0x9f30a6a232e8db07d1a086dac63a18ee5e622e0e05376110ba6a5eb3854ca1f93f567b866e5190dfe71c15eea909c60c8d0a3013d04fa9ba0a154486dcd43d6d71a8a09a1a8b7af9e6394758121a4c0fa0a088a959564cd5fbd407321426c0d51acb0d242fb572a552a8b65451ab0368 else 0x44219000e429cd7419038a482652371d76a9a5e244363eae5a46c65a11316cd5b464d2a8255119b0efbf9fc492e0926883772e86c89a5f67551521c9b78d0b7991ea60e1c2dc24b4f380d34e745938d8ba744d2f28fa53945b516e17203190b742e05931652936aa2047a82909bb4226))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x17a9ea54d014e59680ceb97c135654ed00758a9a524d6440f93f061942525efa151a245e0df61427157f485061c1ffa53f364840da01c623635191c680a3ed45bd8f8186d358931c622a3ca43c97f57e54385b131a20d085a7116b56cdb129b48f4c6c453bf598579d63e964b347137e else 0x64dd08f69597a20b88472aeb834652bdf64148501a33a966d0cc438b104aaaf30796af480a3736245d050f8c442530a4b34175cbc6945763260e1e572bd2e65aad03c72c166787d56ae5ab167c484c9ad1b902be611ab7d426105e2dc03e56b0d9331809902426a4b69a9a2a99419911) else (if page < 26 then 0xc2370fac363072c2530d4c35f04ec1b153910561b947e17970ee9a94608981926a02ef54d47a5520147f94223ef4e007536b8ea7d95057dcaeb4e8915bc57099760a998181aa64e562509bd3e144ec17c9a84f7a9a894c59a11b816b184369a1678a26bc8d39e6d1f92bd8d0011893e6 else 0xc7b7149c53718bc5ff156c97f22dc8bb1e2c42b194c43f1d3c66b1acc82f192c6af20ac83323fca03239c81b228c79b202c00f096c2cf042c0a301dc133000bff3049c33b00ac0470b4c32303cc3930bfc187099c01708bc3af02fbfef02cc1ef0e3c2df091c21efe8c3d70f2c37f07d)) else (if page < 29 then (if page < 28 then 0xc447136c9b719fc647159c7a3157c9031c1ca0f158c5db10bc50f15ac9071bdc53f1eac72f14cc4eb139c43b14bc9b3148c52b27ec74b166c87f21ec877201c77f1b3c7eb183c543193c42323ac5af1e3c517151c6ff1b7c4a7170c9f312dc453113c757169c48b199c4f7137c48f203 else 0xc8971a2c8831b2c6d3103c94f272c54f138c79f101c73b281c9f71d8c65f1a7c84f207c953255c7f322cc6b720fc7771e9c76b1d7c7431d6c73f161c4431d9c513230c417282c9ff1c3c51f146c7ff140c6fb1c0c73313fc7bf238c94725cc9431f3c72b141c90b1b6c7e31f6c65b1a4) else (if page < 30 then 0xc787232c96725bc96b279c97724fc8f7258c71f1bbc893179c68318fc4cf1fec8631a3c4731a8c4cb19ec60b188c62718cc68725ec4bb198c93b15bc63b20dc98326ac607178c7d7244c603152c9931dec8ab22bc98b1c5c53b134c44b172c8871ebc7b3128c697208c6d71fdc727204 else 0x3285c7c7248)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa404c020c02500500b102d000800e4057029005802b404b01f007b008408a00c001d027c065016409201040c0030402c023400400cc0b6002805f001405e01200a300dc06e013c07200f808502a80c40220073004c06c02a403100680af00f40ba02ec03602c00a503140ab02a00c6 else (if page < 2 then 0xb80c903240c903240a603240c903240c903240c900040c90190016015003a024002d02e409e032407d006c09502f80a2032405a032408003240870090052032401903240bf03200a700e0028000008e02cc01200c804d0100097018405001d0093018808b01d40b5027406b0038091 else 0x80c903240c9031c09a03240b8032401c016c0c903240c903240c903240c903240c90324017032406d015401801e00c9011c0c903240b2018001f0324020014c06a03240c902640c9001c0c903240c901c400303240c900ec0c903240c903240c903240c903240c903240c9009c010)) else (if page < 5 then (if page < 4 then 0x3240c903240c903240c90324042032408403240c903240c903240bd03240c903240c903240c903240c903240c903240c903240c9032407e032405103240c903240c903240c902dc0c901100c903240c9032404e0324046001807f03240c903240c903240c903240c9032406603240c9 else 0x23c0c903240c903240c903240c902b80c903240c903240c9003c0c903240c903240c9032408c03240c903240c9018c0c903080c901d80c903240c903240c903240c903240c9032406f005407903240c900980c903240c903240c903240c903240c903240c903240c900ac0c903240ac) else (if page < 6 then 0x3240c903240c903240c903240c903240c903240c900d403403240c903240c903240c903240c903240c902700c901740c903240c903240c903240c9010c0c90114069019c06803240c902f00c9032408203240c901e80c903240c903240c903240c903240c903240c901dc0c901280c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c900f009b032405603240c903240c903240c903240c903240c903240c903240c903240c903240c903240c902840c903240c902040c902580c903240c903240c903240c903240c903240c9))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x3240c903240c903240c903240c903240c903240c903240c903240c901700c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c303240c903240c90124011032400c00340c9025000903240c9032409803240c903240a003240c902180c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9002c0c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9) else (if page < 10 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x32402a03240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c900780c903240c903240c903240c901c00c902240c903240c903240c9)) else (if page < 13 then (if page < 12 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c900880c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9008c0c903240c903240c903240c903240c903240c903240c9) else (if page < 14 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9) else (if page < 18 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9)) else (if page < 21 then (if page < 20 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9) else (if page < 22 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9) else (if page < 26 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9)) else (if page < 29 then (if page < 28 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9) else (if page < 30 then 0x3240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c903240c9 else 0xfc0c900bc0c903240c9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x4b815c03e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f017809c01ff80bc04e00fde02f015803f780bc056027bc056027007fe02f015809e5a129968466580ac01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120033680b404a00dad01e80b404bb407a02d012fa02d0128037680f405a02b9502a80d403a01700ac04400aec05e02d015ca42332805400e006002901300900112805401a007003001480980112805401a007003001480900115206901c80a6a40d2029013d480e4052027dc05e027003ee029013801f380bc052027bc052027003ee02f014809f280a404a005d4052025002e501680a404b680a404a005d405a029012f902c80e40331802c00e004001900b00500111804c00e004001900b00500111804c016007002000c80580111804c016007002000c80500113201900b8056c806402e015b704b80dc02f640ae01900bd701b805c00f5c06e01900bd700c805c00fb806402e0079904a806402b640aa01900aca80d402a005aa03500a8016540aa01d00ad501a807402b2a05500c8056a80d4032015aa01900a8017500c805400ba8074032015e806402a005,0xe5b0df70d930d2f0d010cd40ca60c780c4b0c1e0c080bf20b8e0b2a0ac60a620a340a0509d709aa097c091808eb08d50871080d07a9077a074b071c06ef06c206940667063a060c05df05b105840557052904c5046103fd0399036a033c030d02df02b102830255022801f901cb019c016e013f011100e200b400860059002c0000) else (if page < 2 then (0x60820408203d8102080f40438204101f80870408203f01cc101f80e40438204101f80f6080fc07a039c105f810407f0207f02080fe7c0be03f00fc074036017007afc0fe04101fff02080fc03f7e04101f80bff810407e02f8203f017807efc08203f01bff02080fc06f0407e037017ff02080fc0770407e03b017c101f80ec06f820bd02080f6f40fa04101efd02080f403b7a04101e80b7e810407a02d8203d0168076f408203d01afd02080f406b0407a035016e082e40820398103c81040737204101c8067c8104072019b902080e4053e4082039014c101c80a40337204101c80d7c81040720358203901a8066080e406a029b902080e406fe408203901bc101c80dc03304072037014c101c80dc06b37097cdc2533708ccd80ec03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601f00e006e02600b5b80dc04e017b701f80dc04ff80dc04e017b701b80cc04f3508cc101e80e406b3405a01d007003501900900296a07501a8057d01a809402ba80cc04a0159784a65e119,0xc130be40bb50b860b570b290afa0acc0a9d0a6e0a0a09db09ad097e0950092208f308c508970869083b080d07de07af07810752072406f606c70699066b063c060d05de05b005810553052504f604c8049a046c043d040f03e103b30385036f0359034302df027b021701e801b9018c015d0147011900b500860059002c00160000) else (0x7502e81540a7640ae055029f302b81540a76c0ae055029d3c29b4f0a4d3c2834f097d3c2534f08cd3819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460075342834d096d3019806c02e014009a04a00653019806c02e014009a04400652c2574b08bd2819406a027013009604200552819406a02d01300960420055b0278134097490a0d2425f49096d242534908cf903481640934803401600a004902301100114806401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b0050024811001192059028812748164092045c9028812408f640ae049023e3815c08e007c7027811c00f8e057027811eb813c08e007ae049023801e7812408e007ae04f024811ec8154092045aa04d0228016a812408a005ca05502481166812408a005aa04d024811682137a084d68212fa084b682129a084668008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407c0380180082800c00400104078038018008304102041010e08204082039,0xd5b0d2d0cff0cd10ca30c8d0c770c610c4b0c350c1f0bbb0b570af30add0ac70a6309ff09e909d3096f090b08dd08c708b1089b0885086f084107dd0779071506b1064d061e05f005c1059305640535050604d804aa047c044e042003f203c403960368033a0324030e02f802e202cc02b6025201ee018a012600c2005e002f0000))) else (if page < 5 then (if page < 4 then (0x5842536108cd8010006102f01700b00500105801c008003081780b80500105801c008003081780b00500107f02f815c09ffc0be05b027fd02e815403bba05d02a8137e81740aa04dfa06102e8077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81840ba05bf906c81e40b35806c01e00c005902b01500915806c01800b205602a01200315806c01e00c005902a0120031b207902c8067640b204900cf902c8124033b206102c8067c81840b2019d90308164093840b204900cf90308164093e40b205500cd902a8124033e40b2055024e102c8154033e40c205902ae102c8154093b205902b8067c81640ae019b20570248067c81640ae049d903081640af840b205700cf903081640af840b2057024d902b8154033e40b205702ad902b8154093840b205702ad5c2ab570a4d5c2835709bd5c2535708cd581ac07602f01600ae0520235581ac07602f01600ae05200b5581ac07602f01600ae04600b5581ac07602f015c0a404600b554283e40ea05902ae102e81640ab5406a01700b005502901100295406a01d00b805502901100295406a01d00b805802a8110029d40ba05500aea81d40b2055,0xd6f0d590d430cdf0c7b0c170be90bbb0b8d0b5e0b300b020ad40aa60a780a4a0a1c09ed0989092508c1089208630835080607d807a9077b074d071f06f106c3069506670639060a05dc05ae05800551052304f504c70499046b043d040f03f903e303cd03b703a1038b032702c3025f01fb01e501b70189012500c1005d002f0000) else (0x1f40ea06502af903a815406bea07d03c81d7e81e40ea035fa07903a8157e81d40e6055b88586e2157b8853ee214db88526e2141b884bee2129b88466e008003881b80d806802800c2e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c4102071037f881c40de069e206f0348147881bc0da069fe06f02780bf7819c09e02ffe06f03380bf781ac09e02ffe06f03580bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813ff81c40de067fe07103781aed80ec03e01c00da06a0320133b40fa06d026fd036813405bf40da065016f681c40da02ded03881b409bc40da04d016fd03881b405bf40e206d026fd03681ac05bf40e206d035da01d007803801a40cc064024790348124053d20710348127881a4092029f207103480a748194092029f206903280a7881a40ca029d206702480a7c81a40ce029e206903380a6c2157b0853ec2149b08506c2137,0xbe90bbb0b8d0b5e0b300b020ad40abe0aa80a920a7c0a660a500a3a0a240a0e09aa094608e2087e081a07b607870758072a06fc06ce06a006720644061605e705b9058a055c052e050004d2046e043f041103e303b403850357032902fb02cd029f023b020d01de01b001820154012600f800ca009c006e00580042002c00160000)) else (if page < 6 then (0x2fe14fbf8536fe141bf84defe12fbf84b6fe129bf8466fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbfc10207f037df42f37d0b8df42c37d0a6df42837d094df01f808003e81e80e806c02e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7e81f40ea03dfa07502e80f7e81d40da05dfa07b02e80f7e81ec0ea03dfa07b03a8177f81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2157bc8556f214fbc8526f2141bc84bef212dbc84a6f2119bc02000f207603a01a00b0038bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038f903c8164073f20790348167e410207902cfc82040f20698103c81a40b3f207903a8167c81d40d2059f703b815c06fee07f03b815ff81e40ee037f907a81e40eb7407a01e00ea0720320150069ea07502a80d7e81d40aa035,0xc5e0c480c320c1c0c060bf00bda0bc40bae0b4a0ae60a820a1e09ba098b0975095f09490933091d090708a3083f07db07770748071a06ec06be069006620634060605d805aa0594057e05680552053c0526051004fa04e404ce04b8045403f0038c032802c4029502660237020801d901aa017c014d011e00f000c1005d002e0000) else (0xc105c82dc16bf20f705c82dfd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c814c036f605c02dc1640a604b00dbd817c0b7059029812c036f705b825c06fee0bf05b825fe41ea0b905ade02e016a0b20520250069e80bc05c02d41640a401a7a02f016a0b20520250069ea0b504a80d7d417a0b501afa82f416a095ee05f02c015e0aa053023af81600af055029811c02eef057823c05ffa0ed05e82b7b01780b005682a814802cec05802b41540a404600b3e41d20b9054f402e01600a90530290111700b005482981480880147402c01520a60520220051b00a004c825812808800c6c02e014009904b0250031b00b8050026412c08800c6c02e014009904a0220031b20b904c825f6413209704adc82dc132097d605b027812e092043005b5c16e09f04beb82dc132097d704f826412f6e09f04c825ee416a09904aea82d413a095b504c825402baa0b504c82575413a09904ada8274132095cc056027011a08a04200332015009804482181080088082040c20418082040e20418103881840830104081e4083020790308106040f2071020c081f40c20418103e81c40830207d03c8106040fe061020c081fc0e20418103f81e40830207f03e8106fe17dbf85e6fe171bf8586fe157,0xea00e710e420dec0d960d400cea0c940c650c360c070bb10b5b0b050ad60aa70a780a2209cc099d096e091808c20893083d07e70791073b06e5068f0639060a05db05ac0556052704f804c9049a046b043c040d03de03af0380032a02d402a402740245021501e601b701880159012a00fb00cc009d006e00580042002c00160000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1d20c906383173c1920c7023ec83541920c5d5064831408b9a0c90628116000c105f02f01700b00504041820b1020c041820b9020e082e416204180830417a041c105e82c4083820bd05c81070417e0b9020e082fc17a041fe06002fc1740b604f00fbfc17e09f01fff82fc15e03fff05f82dc07ffe0bf05b82bffc17e0bb01fff82fc1760afff05f82ec16f7e0bb05b82bffc1820bf05be082fc16e0afc105f82ec15f820bf05d82dff01800bd05a02b013803cfd05e82b413bfa0bd05a8277f417a0b5056fe830417a0b5c105e82d415bfa0bd05d82b7f417a0bb05ade82ec16a0adc105e82ec15b800b905b02d015009801c7c03001720b605a02a0071f00c005c82d815009801c7c03001720b40540260071f20b904c80e7e41720a901cfc82e4152099f906082e4133f20c105c82a7041720a904cfc82e416a099b905a82a4073f20b905a82a6e416a0a904cfc83041720b5c105c82d4133820b905a82a7e41720b701cfc82e416e099f905c82dc153720b70548267e41820b905be082e416e099c105c82dc153f20b905b82d6e416e0b504cdc82dc16a0a9,0xcd50ca60c770c480c190bea0b930b630b330b040ad40aa50a760a470a1809c2099309640935090608d708a80879084a081b07ec07bd078e0738070906da06ab067c064d061e05ef05c00591053b04e5048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7083741b60d5e006c83581a80c804c0163e01b20d606a0320130058f906c83240b3f20d90648267e41c20d902cfc83841b2099e106c83240b3c20d90648267e41c20d9064fc83641aa099d906a8324133f20d906a8327841b20d504cfc83841b20d5e106c8354193f20d906b8267641ae0c902cec835c192099f906c835c193c20d906b8327e41b20d706aec835c1aa0c9ff07b837c1afc20df06c835f5c18e09702bfb835c18e057df06b831c12fee0df06b831f7c1ae0d304bfb837c1ae0d3df06b834c18fee0df06c835fe41ea0d906aee03601aa0d206202500a9e80dc06c03541a409402a7a03701aa0d206202500a9e80dc06c035418809402a7a83741aa095dd06a83140abba0d50628257d41ba0d5062ff83bc1be0cfef06f833c09fde0df067823fbc19e0c7027ef833c18e04fdf067831c11fde0df067831f7c19e0cb063ee034019a0ca0620230099d80dc068033419408c02676837419a08ddd066831409bba0cd0628237b41ba0cd062ee83341960c5cf066832c097f20e906c8327a01b00d00648318188088d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048,0xdbb0d8c0d360ce00cb10c820c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f06d90683062d05d705a80579054a051b04ec04bd048e045f0430040103d203a3034d02f702c80299026a023b020c01dd01ae0158010200ac00560000)) else (if page < 10 then (0x8083f41e20edfc07803b41d40e406601b3f01da0ea072033015806cf1076833415bfa0f107682b7f41e20ed066fc03c01d20e607202a00d1e00e907303901900a80347c03a41cc0e406402a00d1f20e906481a7e41d20c9054f883a41920a9f907883a4153f20f10748327841bc0dc06c03401400608003841bc0dc06c02800c10007083781b00d00500182000e106e03601a00a00304041c20dd050c041c20dd068f0837c1420618083841be061e106f83440c3c20df06c8187841be0d9050c041c20df06cf0837c1ba061e106f837414301070837c1bbc20df06e8347841be0dd06cc041fe0e106ff0037c1b40d606702780bdfc0e006f83681ac09e02f7f03801be0da06702780bdfc0e006f835819c09e02f7f037c1b40d606702780bdfe0df067817ffc1be0cf04fff837c1ae09fff06f835c19ffe0df06d833ffc1be0db06bff83841be09fe106f833c13ffe0e106f833f841be0d704fff83841be0d7e106f835c19ffe0e106f836f841be0db067f0837c1b60d78083f41c20ddfc06e83681a80cc04e0173f41c20dd02efe83841ba09de106e83340bbc20dd0668277f41c20dd066f083741aa05de106e835413bfa0e106e8357841ba0d5066f083741b60cd,0xe140de40d8e0d380d090cda0cab0c550bff0ba90b7a0b4b0b1c0aed0abe0a680a1109ba09630933090308d408a408750846081707e707b807890759072a06fb06cb0675061f05c90573051d04ee04bf049004610432040303d403a503760347031802e902ba028b025c022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x2000fd07d03d01b80bc03e4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0ed06e82f7f41ea0ed06efe83ec1da0ddfd07d82ec0f7fe0fd07d82ee000f907b03d01d00d803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907482e40f3f20e906c82e6020f905c81e6020f907481e6020f907482e7e41ea0e903cfc83d41d20b98083e41ea0798083e41ea0e9f907b83640f3f20f707481e7e41ee0e905cfc83dc1d20d98083e41ee079f907b83d41b30107c83dc1eb0107f83e41effc0f807b83c81cc0d603b7f03dc1e40e606b02d80edfe0f706b82dfe41ee0d705bff83e41ee0b7ff07c83dc1aff80f807a83c81c80d403a7e83d416a075fd07a83540ebfa0f506a82d7e41ea0b503afc83d41aa075f907a835416bfa0f907a82d7f41f20f506ac001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c2020f107481c7c41da0e9058c041e20ed074c041e20ef058f883bc1d20718083c41de0e9f107783b41630107883bc1dbe20ef07683a7f81e00ef075039819c06ef007783a81cc0ce05701bbf81de0ea073033815c06eef06782bc0dfe20ef06782bffc1e20ef057ff83c41de0cf,0xe6e0e170dc00d690d3a0d0b0cdc0cad0c7e0c270bd00b7a0b230acc0a9d0a6e0a3e0a0e09de09af09800950092008f108c2089308640834080507d507a5074f06f906ca069b066c063d05e705b80589055a052b04fc04cd049e046f041803c1036a033a030b02db02ab027c024c021d01ed01be0168011200bc008d005e002f0000))) else (if page < 13 then (if page < 12 then (0x75c1add506a74c0a5cf027734099cb065724091c7023714089c10606fc17dbd01e6e4171b901c6dc06db501a6cc165af0576b4159ab0556a4151a70536941499900c65c02d9500a4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d306903301960ca4041fc0fc07c03c01800808083c41c20818083c41c20c18083e41c20818083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20e18083f41f20f18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0e18083fc1fa0f18083fc1fa0f98003fc1f40f607702f80fd0007f83e81ec0de05f01fbfc1be0bf03fff83bc1be07fff077837c17ffe0f706f82fffc1ee0ef06fff83ec1be0bfff07d83bc1bffe0fb07b837e020ff06f82fe020ff077837e020ff07b837e000fd07d03d01d80dc03e4001fa0fa07a03b017807c,0xda70d910d7b0d650d4f0d390d230d0d0cf70ce10ccb0cb50c9f0c890c730c5d0c470c310c1b0c050bef0bd90bc30bad0b970b810b6b0973077b072406f406c4069406640634060405d405a405740544051404e404b404840454042403f403c403940364030d02b602870258022901fa01cb019c016d013e010e00de00ae00570000) else (0xe046efbf45e7ba05bdb4c593f805181e30c14746043ac05180b28c12746013a3045d1802ff41f20e103e81e40c3f60f907081ec0f2061fd07883840fa071030fd83c41c207b0388187e41da0e103c81b40c3e20e106381c40c2047fb07083040f6061020fc83841820790308107d41c20c103a8184083e20e106081c40c2041f906e83040f205d020f083341820610268107841960c1030812c083fe0c105b81fc082037e106082dc0c204101bf082fc16e06101f80df241820b5024810406bf20f105781e40e202ff906082bc0f2041017f8830415e07102080bf841820af030810405ff20c105681e408202df106082b40e2041016f0830415a06102080b7c41920a90388124053fa0c105481f4082029f106082a40e2041014f882f415207101e80a70416e0a902080dc053820b5054810406a029c105782a408202f014e082b415204101680a7e418209903c8104033e20c104c81c4082019e106082640c204100cd782a413202f014806724182097024810402fc20c104a8184082015c1054825408202900ac02080ff83fbfa0fcfc81e3ee076fa83d3e20f0f781bbda0ecf483a3be0deee8173b20d8,0xd600d480d300d180d000cde0cc90cb40c920c7d0c680c530c3e0bf50bac0b630b1a0ad10a880a3f09f609ad0964091b08d20889084007f707ae0765071c06d3068a064105f805af0566051d04d4048b044203f903b00367031e02d5028c024301fa01b10168011f010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 14 then (0x37819c08fbc0d2067ea065012f503681974819404bd40d2065da069032fb02d812ed814c097ec0ba05be2061028f1028812708144093c40a204dc2051026d102681278814409f840a204fa204f024d10278137d80ec057ec07e03bf603d01df102080c6080c40530406202d82031017e10208086080840330404201d8202100fdd00e8056ec0773a01dd1028d880c684043440434401b080368803e1007f8027c01b1e00f9e02f007cf007801ef007801e3401b3405a00d9a01d006da01d006da00d002c480263809c00f1c02e0079c02e0079c01e007b803c00f1404a0059402a0059401a005a803400b46023,0x76607450724070306e206c106a0067f065e063d061c05fb05da05b90598057705560535051404f304d204b10490046f044e042d040c03eb03ca03a90388036703460331031c030702f202dd02c902b502a2028e027b026a025902440223020201e201cd01ac018b016b014b0136011500f400d400b4009500740054003400150000) else (0x70834419be20d1067f0834419fa20cf066df82f4177e20c1058f882c4153e20b1056e082c415b620ad054f882c415f820b1057d882bc153620af056d9828eac1474e0a3a5051f08304143c20a104ce08284133c20a104ef0828413f4209f04cef82fc13fbe09f047ef827c12fba09d04ade827412b3a095046ed02e813c09c049022b6c177b609fbb04fed8276ec13b3e09dd0058028011c08c0446882c744143620a1d1044d8822684113a208db1046d082374411f6208fa1047c782263c11b9e0af047e682b411b920a9044e4826411352099044d1821e8c10bec0e6053ea073029fb03a81cfd81bc0d7bc0ce027,0x77707550733071106ef06cd06ab0689066706450623060105df05bd059b05860571055c05470525050304e104bf049d047b04590437041503f303d103af03660351033c0327031202fd02e8029f028a02750260024b02360221020c01f701e201cd01b801a3018e017901570135011300f100cf00ba00a500840063004200210000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0xd806b82dc1520a004c8063e41e20ee07083401600a90386c035416e0b5050026412c018f1076828c0dbe20d105181e40b34c066028c0d805c028012805bdc0b0051813c01ffa0da05e82b413c09c049022b841ba0d505181c40dba80b90518270132095a303f81c40de06d026d8028c11807103681368c0e206f036813c09bdc0a304680bbb819a0a303680b8059d80a304780b2e00f004001fc0e206802780c2a414607f03881bec014608e03f81c40df460a103e81c40db0107f03dc1ac0a303c81dba01700a304400a3f81c008003f81d80dc06102f01700b003e0106f836c146051024ed02fc17a0a3050f702c014608e0177e828c08203f01b80b3a41c20d1054028c0d1fe0e106f828c1300978003c41dc0e8058028c0f2070034cc814607b01a00cf501680a304e0257601700a30500258110018be058028c11c02e8003c41d80d005801e40d2029fd07883041600a3016460146098030812407002000b00235814609e04c025fe41700b5051810407a02db805802a4146071034d8028c0da04101e80d7d01780b505180f4032015bd05a828c08203dfe07802c014606e02080fe8c11207d02080f7e41e20b805180a2e01600a304c80a3841ba0d505d028c13df80f807903901780b805a828c069dc0b005181fc08203fb0038010007903081780a0019b803c014608003e81e40dc050d8068032418c0c404c8123cc147d60a3e7051f2828fec1be0dbdf06d832f7c1b60d3df06e836fc41c20d1f10688327841a20c9,0x113810e2107f101c0fed0fb10f4d0f110eae0e650e1c0dd30d8a0d410d120cc90c9a0c360bfa0bb10b750b1e0ae20a4b0a0f09d30997094e090508bc084b080e07d2077c074006dc0693062205e60590054704fe04a8046c041603da039e0362031902a9026001fc01980142012d0118010300ee00cc00aa00880066004400220000) else (0x10007e83e81e80f106a83340f961060020008203e01c00c0041a808604201533010c0840265a0218108034fd07c03d01e00ec07003701800bc04001f3f41e20e106c0354140060fd06a834019a0c904601b40bbfa0f907883b01a00c905801c3341920b0056828011c088ac04302100593303901a80cc064021008a000fd06082e016a0b0050010407f0007f83f41d80dc05d82d40f9fe0da06082fc1380920457d837c17e09c049022bf41f20f407883601920b803c5d40e406a0330190084022a082700b803c010007402800cf807002000f207603401840bc05802800e0041fa0e106c03541a00c105001838419209904b0250110018fe07802000fe07603881b80d005e02800f8061fc0ce04001fc0ec06e02f014009e04601f003ba01b00d506683241100488003f41f20e806c02e016a078f907082e01320960440062e209c02e00f004001d00a0033fc1700b7059029812c036bc05d01f00f404001f00f207603901a00c803801a5402181080289804302100316c08604200db2010c08402470832417009904b02200317107002000c205e02c0140041fe0f1060828c05dfc0b604001fc0ec05e02780e006e02f014805a820a304001e40b33606b02d81600a304b81d807c038014d8028c13a095016788324146028fa05f02f01760b20557882c014608c03e81b409b4609700c805ed41600a304e80b3f41b00d706a828c13c09402a00d3fc1e20ec0740340160070ff078828c14202ed40660314147fa0f107703a01a00b00384a015006801c00d4060029002ff83c414608d01758028c11c07f02080ffb01600a304600b2580ac03600f006a03001680a4019c20dd06a82fc16e0af051827af01600a304600b3f81dc0c005e82d81600a30176c02dc14009904a0220031f20f107083601ae0d0064826412e0600244a015006801c00c005e029003fe83c41c20d806a8340140060f906a828c132034,0x15d1156d150914da14ab147c13f2139c133912d61280125111fa1189112510cf108610230fcc0f680ed10e6e0e180d810cea0c940c300bda0b760b200a7b0a4c0a1d09ee09bf0969090508c9083207f50777073b070c06c3066d063e06020592053c050004d1047b041703db0392035602e50282024601e3018d0103009f003c0000)) else (if page < 18 then (0x3f41aa0d0064828c11807103680b63006102c015c0aa03701a80a4033fa0da06082f413c0920457f82e01640a604b0218108036be03f010007d03c81b00c205501e7e03e01e40e405e02e014608604200d2e01460a004c82580f206102cea830414609903e81e40ea034b005181f40e206df1051810407e0378003f41e20d005681e40d2029fd05c028c128034fd05c02d41640a404a00d2f01700b5059029013a09901a7883241700a9051fe83740c205df405e02e0146034b803c014608003701a00a0041a001e40c204101f00f0053700a303c81a4093700a303c81c40d3d80dc068031014608c0265e028c11202cbe03f010007d03a017009a041016ff83e81780bb05b828fe01ac0b805182580f20368003bc1d00e106c034019e0c906202800c0048a0030014608003080f0070029b0038010006102f01700b1e80d5060828c132034f106782c014602efd07c8304146034ff07e82f81780bb05902abe41e20c105180a2000f907b03601aa0c105a81e3401600a0047022001be20d1060828c1030007f83e41d00d705c02640f1ac0b6051827813209701bca01500a303c812407003701800bc011fc0f706b02d8146037fd07083741a80c5051eb033818e0a3f1060828c102036fd07c83c41a00c905e82e016009903c01c2df164c13c09c00f0073f41f20bc05c028c0690007c83d81e20d806482e00f17c0b805182781300369481400600200070030011fe0f9060828c06db40c105f82dc1380920457b03581700a304c00da000d806802f41740a305002780c1be0dd05d02781380920456b0218108056ae043021005de008604201c33810c0840277002181080608003f41f40f407803a81c80bc05601f3c01da0ea07203301597807c02000f206802c015c0820378003e41d00d506482e016a078,0x149e142e13bd136713041293121611b31150111410d8107410380fe20f7f0f430f140ed80e740e1d0de10da50d4f0d200caf0c660c100b780b140abd0a740a3809fc09a6096a090608bd0881081d07c70749070006b70688064c05c20576052d04c90480042903ed0397034e02dd02870258022901fa01cb019c011e00d500640000) else (0x1fe0f107403841600af0385e01f007d03c81d80d005801c4b815c07102780f805e026a0030010007d02080e005a0208003c41d80cf05802bc0e1d00d80648318188048cc04302100c20519402a00d003801b80bc0520088c830010004101f00e0060020da06082fc15e09c049022af80fc05a82000fa06c02e00d404b4104c00e004001900b00500114107f02000fe076037017807d0007083781b80d803050018008003f810407803801bee83540c205dbc03e010007f03c81a00ae04901c52019006802c015409a04900452019006802c014009e049003e4a31082e80756007001fc0e206102c015c0a0020d505e02e016a0b205200d3e41e20ec07083401600a90384001fa0fa076037016a07c8c02600c205701c00dc032008ff07e83e41d00d706a81e2000f907b03a01aa0b804a81e28007f038810407c03c01c0082e00f003f81c40d806802800c3e41ae0b8050026411001800bd3019807b036017009a04902100e804402100f007002400a0037f03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400aff07883b81d00e105801c2580ac03600f005a02a0127e038010007d03a01b00c205c02c0140082035ff07c83c41dc0d005802a40e140060020008203e01e00e2000e106a834019a0a004c8183681820bd05a827812408abf03c41de0df05782000fe07602f00fba01b00d70678324110048cd058028c0fa04101eff83f41f20f607403601aa078f907b828c0fe077a703380dc05e02b814009e0490074001dc0e806802c0146070e905181a4053f20d9063828c132057b803c01820a303e81a00c2030f906482e01460a004b0062c00ff06f833c10006102c01400418e0a3024811f0414607d03881b7e41ea0a303e81d7e41920b8050026412c094e106c828c0b2055a403200d006102a814009a0490046603200d806802e01600a004d0248110018008d806b02e016c0a3050027813208801b8062e00f0068828c10006801800bfe41d00d506683241100488003fc1e20b805181840b20198003fc1f20e806b8324170078,0x17d1177b171716c0165c160515bc1580151c14b8146213f1138d132912df127b124c11db1177111310e11070101a0fb70f600efc0ea60e420dde0d7a0d170c4b0bc20b2c0ad60a7f09e80985092e08ca087407f607a0075706f406b8064705f005c10578051404be044d041e03e203a60350031402a3020c0182011e00c800640000))) else (if page < 21 then (if page < 20 then (0x5fc0a0030010003801800897821808c02600b00380100079b821808c02600b003801000796821008802400a0030010005bf821008802400a0030010005a0821008802400a0030010005b2809204502181080120050018009648ad209200974307901cba11c5c1d40e6035019b8b1bb41c8064b785a704f007ade164c13801ccec64d061010b3a192c184042ce4649061010b26188c17403addc6c506d016b761b0c1b405addc6c7dd86c5d8c69fd8869dd8469bd3c677d38675d34673c94623c90621c445fbc405f9bf05d1bcc5bf8c02600c205702080dc032008a4814006002000700300114102800c004000e00600229e050018008001c00c0047e03b41d40e4066030417a0bb0366b82f81700b7059029806d4006002000fe04101c00bc0414006002000fe04101e00bc0417e07f02000fe07d03b01b80cc06402f010804401e00e00480157e07f02000fe07a03b017805f0006082f81700b0050010407b40060020008203801a80b404129060020008203e01e00e3f818008003f81d80dc05e02080f8078038ff07c83d01e20e805c02dc0f11606b82dc0ac03600f005c024006be03f010007f03e81b00cc06402e010807802200f007002400aff07c83a01c20d805c02dc0f1a00cf065031811c07f03881bc09d2805401a007003501680a4011fb03f81f69009904481a00b0050024811ae20fc04001f40e806c02e00f2920ce03701780a004f023003aac0d603b01840b0057027812402df20f106c03401920c60620266820b603b00f8070037013005b801ac08003b01840bc05802b814008c02000b50018007d02080f80700300106b02d80ec05e02c015c08c03e01c00dc05e02900b6b02d80ec05e02c015c08c03e01c00dc04c016,0x13d71380131c12b8125411f0118c111910e710c21076104410120fe00fae0f7c0f4a0f180ee60eb40e9c0e840e6c0e540e3c0e240e0c0df40ddc0dc40dac0d940d7c0d640d000ca90c520bfb0b8b0b350ad10a6d09a1093d08d90875081e0794073106c005f40591052104bd049a043603d2036e02fd029a0236019f013b00970000) else (0x5f01f808003e81e40d805c01a80b6e00f004001f40e206802800b7e018408604201e3681840c1058027012408e045021810802ee406a033010805a029012808802400a0037f037c1b40d6067025c0bd0007e83841bc0d806a81823009802b815406e03500cde01f008003f81e40d00570148066f00f804001f40f207603400d40534c06e83300fa06c028013408802dbe03f01ba08003e81d00e204d01e5f01f808003f81f40d805b02a80f3841be0d706082f416a0920454a015006801c00dc060029003f083741aa0c105f82bc12408afe07803bc1d40e606701fc0e37007802000fe071034014005f6f0b2609e04e4d816c07f03b00e006e02f014805b601ae0cf0648310110048d806b830416e0990440063601aa0cd06483181100488003f41f20e806a82e01320788003f41f40f906e02ec16a07ca0030010004101e00dc060020a603f41c20dd036014009a04400646013005802a810406a02000c8022000f907083701920a00307e83841ba0ba04f02481150007083701a00c905002640c10007f83e81f20de06b82f80fd2805401a008203501680a40111804c01840aa04101a80640111804c01600ae04101b80640112805401a008203701780a4011820a304c80a25c10801800bfe021810807cfe04302100fd32097042005fd416a07903ae7032018e0a3f107481a664112048fd07681b6da07203501980c80420115a40e406a0330190084022ac81c80d406603201080454b03901a80cc064021008a5607203501980c804201146016809803a016007803801200680280095902d00e803c01c009002a7e05a01d00780380120055f41c807403601a00ca0440125fc1b407a02f01700b60520254e01700a003c018008003a01400700300117102800c004000e00600225a050018008001c00c0044bc0a00300100038018008b0814006002000700300113702800c004000e0060022f2050018008001c00c0044640a00300100038018008,0x165315e2157e154214b8142f13d91382132b12ba124911d8116710f61093102f0fcc0f690f050ed30e620e0c0db60d600cfc0c980c340bc30b520afb0aa50a4109dd0979091508b1084d081e07ef07c0079107620733070406e206c0069e064705f00599054204eb0461040a03b3034f02eb0261020a01b3015c010500ae00570000)) else (if page < 22 then (0x2000ff07c83a01ae0c104c81e35816c07602f01600ae04601f00e006e02600cca41ac07603081600ae04f024805a000ff07c83b81c20d705f01fad810c07602300f8070037013005801c008003de01f007f03c81c40d005702480e2fc0fe04001fc0ec06e02d80fbfc1e20e807082d81600ae03b013c07c03801b80c005e02600b003ad815c07603700f807003701800bc04c0160074001e20ee074034016006f034fc035810007903b01d00bc05802b8118070016b803c00fa07103701a00435c0a803f81b807003701780a4048021b803c00fe079038813c060029e106782c013208e0460223e41e20d80648310110048ee06d834019e0c6047013aa41120188003e41c20dc06802640c17007802000fe071036013c061d40da067032c18408a02d813e000e106c035419a0a003070026010006102b813c07003700c8022000f107703b01d0070f005602000fa071034014008202d0120032000c105f02f017008fff07883a019e0c103850010004101f00e006a03000ecd816c07602b80f8070037017801ea013006802b80d4060029010006400b1804c015c06a029010006400b9e0c905802bc14008c0444b815c06e01f00c005e029003f083601a00c104302100e206d03000b6fc0fe03f81f40ec06e02f00fa980e106e83301920c504302100e2050016df81fc08003f81c40ce05e02b80fb77188c18405a02100ea500a803400dc06002900c801f6217441840ba02100ebdc1d00df06c035c1a00c90440123e41c20d902b0122000e106c035c19e0a00305e010007903b01a00b005501c00d65c0ae03f81b807603001780b401d2805401a007003001680a4010005a703380dc05e028013c04e007bc82d80fe07601c00dc05e02900b7c03c010007903a01c40d806802b8140070030fe07c03c01c20de06c03401800a00400183f41e80bb05c02dc16a0a401a53019807102e014009a044016cb015807d03600c005a02400ed581ac07602f01600ae04f00c801e3009802c015407001d00c8022f80fc04001fc0fa07402d81540796c0a803f81d80d003801b80bc0520160045702a00fe06e03400e006e03001780a401c008a703380fe05e028013c08c02f8003f41c20db06c035c0c1c20df06782e81380920457e83841b00d006683040c14e06701fc0a004f025011801df009804001e40d005701b8080032008,0x1aca1a6619cf195e18fa186317f2178e16b6161f15bb152414cd145013ec1396134012ea12c81271120d11aa115310d6108c10020fb80f6f0f0b0e9a0e1d0db90d630cff0c820c1e0b930b220ad60a720a2609b6097a092308b2084107d0076c06fb066405da0577051304af043e03da036902df024801e4018d013700e1007d0000) else (0x4b81fe0f1077828c10c08401f00dc060029ff07c82f81700a3043021006d7106002a010007903b01a00b004101c00d405202000476834019a0c5058028011c088f907483241700b5051826410c08403c8180083f20c905c028c11008604200a3901a80c8062830810c084ed0568218108071036d801fe0df067821810808002c0140041f00f406002f016a0a8052026012803801a7f83781a00cf06302c014608e03881bf2418a08604201f40c205d02a5801c008003f81840b804f0107c83641920a304f025ed813c09804b824810c0849702b807603701800bc05a02600746016809804302100f206102a8023c0102041018f803000820318003fc1c20d006482e816009904902381140880306d02e8142099049022bfc1600af055029811c02efd07883a01a00cd05802040e1880ba3f20f407883841b00c905c01e38419209904a02200ae03700bcd816c07601f00e006e00f003c001fa0f4076037017607ce806c03401920c60440116000fd07a03c41b80bb05681f3341920c50430153f41e20ee06802c00f2069024f8833c17c0af05300bbf41e20ee06802c00f2069014fe83c41dc0c905481c3e01c007f03c81c40c205701c00a4041f00e807003581a00c906302601100580247883601920c405482200914807483200f205002481180320088003f813c09204101e00e006002f0100030011f20e105c026411008402b80dc02f9c0ae03701780a004f02300f806002f0136b03200ec06803081600ae04f02480580112803c812406e02f01480928007d030810407c03c01c00c2c00e004001840b00570278083841920b804c8258128088a003000fe07102080e006e03001050018007d02080dc06002f0100067fc1fa0e106f03601aa0a00305e01f007f03c81d80e205801c00a6f00f804001e40ec07102c00e0053980bd05602341140840064600f205701c00dc04001900a00228204f02480c005e02000600228207102780c005e0200060023e018007903401840ae04101f00dc0614006001e40c204101f00e00610007083781b00d506802e813c0920450183fc1fa0fb04f027012408abc03e010007f03e81e40b005702a80a7e019008003f81e40d005802b8140092038003fe83c41d00e105802b40e171043013c0920370148058010007,0x1a07197c191918671804176d170a16b4166b15ed156314e61483141f13d61380130f129e126f1240119b115210fc10991081101e0fbb0f570f000eaa0e460e0a0da70d5e0cfb0cb20c350bab0b550ae40a4d09dd095308c90872080e07aa075406e30672060f059e052d04d704660402039e032102bd023201dc015e00c700710000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x2500a803780e005e02d01580a401bf20e806a83341460880245882bc10c0840165882b410c08401778828c0f2069032f8828c08203f00fd8028c0f2071034fe82c014608c0167702f814602ef105182181080480147883bc14606f017f8828c0f204101cfe83c414608c01646014609803c815c0820370044001c20de06b8340132060b0038014608002f016001be20e80518264051b00d7067828c13207903881a6020f9070821810807cbc028c13208003f81f40f20760340160071f20a304c821810805401a7c83041460710348127e41d00c105180a2fc0fe05182000f205e02780dc05ff20d5066828c13207103480a6000d806a830414609e03000375414609500c8056000dc06c03401820a303058010007d03081780b00550280082300ff07e83a01820a304c01e00c203801b8022000f907b03a01ba0d806a83140f1fa0f1076830414600de806f83601ae0d006482f816e0b20530220090036df06b831c17c0b7059029812c036fe07c02000fe07903b01b80d005e02c00f8071c20d905181e40b37807c03841b20a304001fc0e805801c00a7f81f00d606082f814609e03f80db7c1ba0d806082f016e0a304f01fc0c000dc105e028c11802cfe06e83681b00d006683041780b705182780fe060e1068830414600dfe07e03ec14607fd404302100fa06102efc83a40e2069fc07c02f01700a301a7f830414608604201e40d202e014fc83041700a3046010407b2e057028c0fe07101b80a401d4007c83041600a3046020008203e01b80c0052020b803c01600a3043021010007f03881a00a0030bc03e010007903b0184092038014fc83c41dc0e8060828c0fc070027810405ff20c1058028c11804101ec001f20f107703241600a30384a02000f907883b81820a304081c00700300134001f20c105f02e01600a3043021008203df905c028c10c08402080f406802da003e41700a304c82181080790308164082030f405c028c12808604200d3e41ae0b8051825810c08401b5001f20c905c028c13208604201e40c204101a80c2800f906002f81700a3043021010004101c00c005e020bc058028c11e02c,0x186217f1179b175f172316e716ab166f1633160415bb157f1543150714a3144c13f513b91356130c1281122b11e211a6113510d2106e10320fdb0f6a0ed20e610e180d740d040c6d0c310ba60b360aac0a7009cc09900954090b08dc0893082307cd076906c4062c05bb053104db047703df035402e4024c01f6019300ee003c0000) else (0xff07c82e015e0a301b5b82c01460990146b82c014609902080e6e416e0a904302100694107f83b81a00cd06482c014607903801040600290120030011650146029004f03051c6014609803081240820290100058011600a3030814405d4609903c81a409341027812406002000c8038019fe0f906b834014606001467828c08203f00fdc01e00a304001fc0e206f034014009a0308c03f41f20a304c815c0aa04101480800320160044601c20d9064828c0f204100f8022300f106c028c14209e04a81f00c005101c00235014609c04c02575010c08403c81640337007e83601aa0c105182000c0030b803f41e00d8060828c10007f03c81a00c0029fd06c030414607903001640affa0f1070836014008604201e40ea06001aec035c1460a004081e40c00419402d015008604201a007002d0148022900cc064021810806802c0154092008cf058028c0e206f0176783241820a304c81c40de060e8058028c110028b803c01600a304001f40f2049020d8028c0f204101cdc82a410c08401b00d36016e0a004c822010c08402a00d00317007802c414608003f81f40f2050b803f81e00b105182000fa0500248107b814608604201b409802e0165c01e00b1054828c10007f03e8140061620ad04302100517007f03c01de0b105182000a0049020dc01f20f007083601ae0cf051823811008003f8140090030d806b83401460a004702200e2060028dc01f20f006c035c1600a304001fc0fa0600185c01e00b005182000fe07d02800c2e00f0058028c11c080036013c0619008604201c40d2029f907883841ba0a304b0120031e20a300f803e8204d02480c004000e0060022f810007e03e41ec0f107403741b00d0058028c10007d03c017009a04101afc83c416e0a90518287e41460a10147c82c014608801458028c11004101c80668210007f83e41a00b005181c007c03801b80c005e0290045f01fe0fc07d82ec1600a303e81d00b804d01e7c835c14609901b5041f80f607883a01b00a304001f40f006c030817809a03c006fc82e416a08604200dbe41920b005180a2000e806b83401600a305002640fe06f0307883bc14606fa305081640ae055ff07c83601ae0d005182800c1fe0f9051826412c036,0x197c193318f718ae186517991767174f16d11695165915f5159f156314d8143313c2132a12ee12a51234119c113910af104c0fce0f500f070ea40e680df70dbb0d720cf50c840c060ba30b250ae90a6b09ac092f0897082607b5076c070906da06760583053a050b04cf048603c7032f02f3022701de01a2011700e800ac00490000)) else (if page < 26 then (0x3f01f00f0060828c13204d01e00d7f01f20f506a02d0147fc0dd06d03601a00cd06082dc16a0a304f024811407f0305182640fa07103481840ba029fe07c02f81700a303b00db841ba07d02edc01e00c1051826410007f03c81b00d0060c105a828c13208604201500900189704b01fc0df06e83601a00c105702b014607d03881800a202d014ff03c017c0b005180baf206802c01400920460220022f8146071037813ef00fd07c03041700a304001d80d0058014fe82f01700b505181d4069e00b0054028c10007f0340140070029012002310828c13a05a01d5e01f00e106c828c13207903b01a0070035bc03f41f00f1070828c14009904302100f207603401800b003801aee83601a00c6050026412c08604201500900189481840a0030016807401c008be058028c13e02efd07883041680a303c81a40b203c0148052fc0fe078830414609904702000ec03e0175f81e20df057828c11a08003f81d80bc03e0177e83c41b00d505182800c1b20a304c8166020f1077828c11e02cbf83e016c0b404001f40f207601f00f006e03501480580297f07e02000fa0740360170079bc0d705f028013e0990477883781b00c10518183f01f00c105e028c132034ad00a39603f41e20ed060828c0780300124b01fa0f107681b007803001680900192c08003fc1fa0f107703401600a303800f006002d0120032000f107703401600a303e81b6000d0060828c13207d02e8136000f107702c0146079034d9409402a012408a04302100d003801a80c0052012005001b5c17c0b805180da000f107603401600a303f81bc05f2803400e005e029012001ef80fc07a030414609904001e40d805c01e00b6f00f807883b81a00b005182000ec05801a80a6ca0520190092045021810806802c01540a00490090028010006f106882c014607f037db021810802f014809e000f1074030414607f037f882c014608e03780ba000f107403401600a303801befc0fe07883bc14608003f81d80bc03ebe03f01e20bd058028c11808003a018409a03ce006402000d006102f01600aa04d0248022000f107603401600a303801bff81ee0f2073035817e09703b6a830416a0a304c81200315606b033c1920c703b01780b005700b5c028c13207f03c81def00f804001e40ec07402c00a6500c105c82d41460680178066820a300fd940518064013f20a304c810407a02d,0x1b2a1aba1a7119b3195018fa18cb184017d016f716ae164a160e1583152d1496145713cc12f3125c11f811bc113210a7100f0fb90f8a0f400e810e1d0dc70d7e0d280d100c9f0c210b620afe0a9a0a430982094608d5087e07e6074e0680063705ee0597054e04ea046c03d4034a02e60283022d01af01660102009e007b00490000) else (0x3fc1f20df06002dc14609e04c01840ae03e01860028c13006102b80f80700350180022300a304c01600ae03801a8022000e106802e81460a004f01800b205700cee83601700a004e8264110018a4032014606802c015c0a004f00478838418c0b805182640f2069e8070834018c0990430210091d00e1068032418c0990440123fc1dc0b705180bbc414600d002d940a083c417e0b7051826412e057028013c06002f010594078828c12408a043021002400d005001bc416208604200b2820ff07b03c41ac0a304f02600b005002780e006c0300105801fe0df06b828c1000580107f83d81ac0b7059029814609e04c00fc06d4006002e41520a304000e006002f0168082820e005182000f206102f0140041fe0f6059029812c08604200fc06dfe0f606b828c13203f01b60828c0e206f027ff83f41b40c105182781396501fe0f607883801b40d7060828c0f205e027ff83d81c00d7060828c0f205e02800e006d46040a7035819c08604201b80bc049017fe83d01da0dd05a82c814809401a6702180dc05e02b814009e02600c802000f820b905a8218108036d406483141460459a02d00fa07401c00d405a02900a4a015003801a80b40520260046b032014607903b01780b004f01480580111906b01d80bc05802b811802d1804c01600700270100064010007a301a806402a006f906a82e014603400c8057d81ea0d806b835418c0c504b015b300d805c02801340880300100038018008a8028013407003501800b40520260100038011ae0ce063828c08fe20be05181fc0de04fbe058028c09e00f8003f41e20e806682c00e1d00d706a834019e0c90620122c00e004001fc0c20580278083f81f00be05c028c06de20b0051821810800f003fc830417208604200d2000f907403601ae0c105b81e2900c804302100d005802801180114603500f006402a006f9074038014609804401fc0e206102a81200700350045301fa0e106e832418a08604201c40a002dc1058028c0fe071037d301d00d806a833019208d03601700a004d0247e03c01820b005180f406b7007c83c01b00d7058028c0fe07d03000c2ca04a0150092045021810806801b80c00520190090028009f60dd05e828c13dba0d4051826012b820a303c81c40d39e0c105181c40de02e,0x1a0a197318f61892180717a4173316d0166d160a15ce159f14eb145e1422136312ff127511ea1179110910b3107710210f870efd0ee80e770e070d7d0d340cf80c870c230b990b350ac40a880a3209c2093808a10865081c07e00789072606c20679062305da0576050504bc040b03800337029f024901be00fd00c1008500490000))) else (if page < 29 then (if page < 28 then (0x594049022810c08401a80a404a012005001a8012807c832414608003400dc06002f0148080011fe0f907b03c41b00c905c01e2800ff057828c100071037813c0700300105c02800ff06f835c1920b8051826410007803881a00a00300148082900ff06f832014606803081540114003e818408203e01c00d406148064028c0d006102a813c0116007883b41c00a303081780b00550287f83e41e20ef06f82e014605e02b8140092030014eee2ca828e900f1068832014605802b81540a0008ff07c828c13208401b005e580f1056028c0d803c01800a400b4809403fc1f20df06402a014609903401600ae05001800a4011600a403fc1ec0ee06f83201700a304c81e00e006102b8022c010007b03b81d00b805182640f007003081780b0050b2814809403e41900a805182640d005802b814006002d014d042000f907702a014607003401600ae05002780dc0116502500f906c034018c0a805182640c205902b80dc061fe0f606c028c13207803881a40c205d02c80a6820ff07403801be0d8057828c11e08804001840a00480180022820ff05802bc1500a3034014006e0300100022820ff05802bc1500a30388140092037018008001165012408a043021004a012006802800d4107f83d81c00df05702a014609903c018406e0300047f83e41ec0e806c035410c08403e01e2820ee06f82a014607102480dc06002d0045041fe0f6070037c14609903c01c00c20370180023e41e20a90518267fc1fa0ee05181c0059700b005381f20e006b833814607102f00c005e019006de02e01600a304c01f407b0007d03e41e20dc05181f007b0007d03e41b80b505181f007bfa0f905e02c81480940430210069fe0df05f828c13007801b80bbe41dc0a301700a3e41dc0a3018d001fe0f9077033c14606102880dc06002f00cfc83a414609804001b80b0057028013c06e008a003e417c0b8051823010003e01c00c005e0209402a0070030014809802a008002ff837c14605f027ef833815c0a3047803bfc1e20be05180ba500ff07883041500a303400e006e02900464028c13006802c015c09e0370044b815c0a3038813c07c03701800a7241700a905181e00516502500ff07b03d01be0d805f02a014607801c00dc06002700a8022000ff07b03d01be0c0054028c13c09803c01c409e03701a00c004c01600afe836817a0b504f0248115fe0f906002f81600a304c00dc06a0300140058011820bc054028c0a004601c00d4060029013008002c00e004001eca02a014609801c00d404c0160035e02c015a0aa05202740590007b03c41be0be05c82dc14609803c01840bc050017803a000fd07c83c414607002800e006002c014809804000e0045001e20c005182000700350180083e41e20e902c014009204601c00c005202600459408003fc1f40f607003601800ae05182740f005e02a013c09003e01c00bc0520200044641f20c005b828c0c205001f00e00600200070023f41f20bc05b82d4146034,0x21db214e20a920461fbb1ee21e711e0d1da91d2b1c871c621be41b8e1b1d1a51199218e0181f176d16b91622155614be1419139912e7126a11df113a10fe10b510030fad0f490ee50e750e120dd60da70d0f0c780be00b6f0b330aea0aae0a2309b3094208f9081e072b06d50631056604f3049d03de031f02ae021700fb00560000) else (0x3f81e00a905181fc07f4007883001680a304302101000380180083f01780b8058028c13008604200f7c414607f01f80b0051700a301880a2ca04b815c092045021810806e01f00c005e0290090028009fa0f1070836013a060c420a304e81fc0fa07ba0835c16e0a304b82000f20380047c83a41ae0c105c028c0fe06002780f807803801b80d40600200044a01d20a805180dc06a030b28092045021810802700b8048014004fd07403601a80d005e028c09002ce106f835c1740a304e7e83841ba0a304c0257f41e20bc05180b2800fd060028c0fe03e01c00d4060020a003e41800a304001f408203e01c0083d81be0a304f80dbe41ec0df06002e014609803f81f40c003e01b4001b40d806a83401740a304f0182000da06c034017e0bd05182780c10006c03501700a305002600fa06001e80d3a01b00d0063022010c0840245182780b403a010ff03e41ec0df06d033814609902f00db841ba0a303881b405b2e05882b414606e02780f806e030ec05e02b41540a40167e03c01980bc05180b2000f006e83681b00d005d028c14009e03000b3d41e00dd05e02c014602c8003741b40d806802e81600a305002780c002cb28128054024811408604201a007003701800b4052025009002aca024811408604200b4052025009002800de20cd05180b2520fd07883741b00c805182800d006002780d4052008f907883601920c404c81225208402a811006a024006002000bfa0f5070837417c0a304f7b035c17c0b805b828c1330007f83d81e20da051827813207803401800ae04f01a00a6500ff05f82ec1500a303400a40112805b02b815008604201a00820290044001ba0da06c03401740b8051828013c06001a7f83c41c20dd06703201500a304f01c40d005e02b80dc06a0300148022500a805181a006e03501800a7fc1e20ce060828c0e205e02300dc060029f9070831814609903881a4053fe0fd07a83841ba0a805182780e206802780dc06a0300148022e00f005181f40e2068028013c0614808003fc1fa0f907a83c01d20d605c028c13c09903401800a004fb803fc1f20f507803a41be0b805182640e2060ff07e83e41ea0f007483841ba0d605c028c13c0990347f83f41f20df058028c1320710378182e00f0058028c0fa07103401400610007f83e41ea0f007483681ac0b8058828c13c099038818009e0299402c41500a303400d40600290044001f20f507803541a00a304c81c40d00600284001f20ce05182640c005e02b80a3e4146099018d001f20b905182640c2030a0030014608001c00dc06a0300105002020ff07c837c1700a304000e0060020,0x1de61d9d1d121ca21c591c2a1b691b201ad41a63198b193418b4184417fb17b2177616f8167a163e15a7153614c5143a13d7139b131e12d51264121b11d2113a10e4104c0f7e0ef10ec20e100dba0d490cf30c9d0bde0b6d0aef0a570972090e08840821075606e5060c057404c3044603d502fc028b01f30182015300fc008b0000)) else (if page < 30 then (0x1fe0b0051823805df20d806803181520a302478037c1520a304001bc0d170078037c1520a304001a3f81e00df054828c100068f006f83041520a30406082a4146071034f0837c14605fb803c01820a304001a009fbe0a90518187e014608003b01840b003f01c00dc053d00b8054828c0517e07f021810808003b01b80bc03ed806a82a41400990430210068018f906002e41520a304c02000b00380180082300f9054828c13005801c00d404001ea0832014609803401600a00380100064011f20e8067828c13206102c80d3a01700a905182240734007c83001720a905182000700300107c82a414601900b801ec20c805182600d00580280124070020a404601900a304c01a00b005002480e00400190045fc18008002080f80700300105801c0080030817809202000cd8025c0ff07c83c41be0d7058028c10007003080dc033f20f105180e4033fe0fd074028c0f006102c8066800d5051826410007d03c81d40ba0380180083a41520a303881a6c00ff06f832014608003401840b005000b0022800ff07c83001700a304000e006a0300106f828c0c205fa30248027041520a304c8067fc1f20b805180fc06dd20a303c81a77c146077d806b82dc1520a30500063e41d00a30140062500f907883a414606102c80c3e41d20a30308147601aa0b505482801320188c02d014609804302100b005701c0022000fe07883b01d00d0067028c0e006e8003c41d00df068033814607f03e81b405bd00d8067828c0c205902a8123e41d00d505181f40e206d0247083541920a303e81c40db4107e83c41500a30340184070035014c60146098030815c07003500446016a0a304c02540b003801000640116502580f1056028c12408a04302100d803c01800a402400a0035a828c13009500afe82f414603db803f414607f03e818407a030b803f01e00a303f818407a030fc07883501780a303f81d00cc06102f016006002c00e00500114007b03001700a304001fc0780300107b02e01640a604302100fe04101f80dbe414603d01c80a3e41e00c105c028c07a034f6078835c1820b805181e00c203d014f8828c07a035,0x1859181d17c71771171a16c4167b163f161015b9158a150d14d1146013f0136612e8125d11fa11b1113310ea106c0fc70f630eff0e4d0e110dae0d160cda0c420bb70b880b660b2a0ae10ab20a900a3a09fe099a095e0908088a080c0781071e06bb066505e705830505043703fb03cc03680304023901bb013e010200ac002f0000) else (0x29c0ce064021810806e02f015c0a004f017dc41fe0e1067028c14206e02f015c0a0030bc053829810007f83601a00ce06302a41460a004001d80e206e03401800bc057,0x216018b01000000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1923 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<12934 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<12934 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<12934 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<12934 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<12934 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<12934 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<12934 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<12934 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<12934 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<12934 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<12934 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<12934 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<12934 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<12934 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<12934 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<12934 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12934 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12934 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12934 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12934 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12934 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12934 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12934 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12934 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12934 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12934 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12934 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12934 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12934 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12934 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 3, refAt (1920+i.val)<12934 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1923) : refAt i<12934 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
      · by_cases he27_29 : i<1856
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
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<12934, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1923) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<12934, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1923
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c70419835ec1492083d01508224410f60457013c8026e199e0a328000c1c2c0e1a0a3101a98321405f602af008d80444011a078503b9831cc0cfe0deb06a6819cc0cde066d0335819a40d0202e901758301c0e0607fd040d819dc0a160a33041982fdc0dfa02bd01508250410d20279036281f0c10ee038101cd820fc1082009b0641800640052000104f94145e016a00590024802340ee6070d038583bb411120ef1075a835340d9e06cb044780d5c073e050f049a80bec06a6097f0623828c40e36092f03e640d4e011a035305148142a0a1f0d4d036581b3c0d9a070d0385823b41cf2083f051880f741b49039f86a681c340e160e8103d5821da06af070b0386835340d9a086b036581b3c0ee6076103af81d7411a6080d01ab80d340a1e07e4805ac3534016a01238367839da016b070d03858012411c6083d002c802340ee60eed044483bc41d6a0d4d005a819dc11b200e3051880d440a16010701cf81ad4089e012304484142e0cee02af041980a72073f0351038581c34146208e3041e819dc11b2008d044481e140ee60d4d03ca81e3c0ec6075d00838042c0d6e06c707408210410ee07ab03cf83aac06d205b5043d8137403860577064982eea06a3070b0386828c41a9a08ed0075833da027f0d4d03b181d740e1a070b01a84048e0e1a070b041e819dc11b20ebd0639819fc1bd60d4d0337819b40cd6066903b181d74036a095f058280abc056209f3009f835d4023e01230445821e410f608c3071c803940216035187408033c12aa08768071c19dc0e1a070b041e83af41d6a04a1025282244111601b5036d8038a016b070d03858012411c6083d002c802341dda088903c281dcc1de20eb506a681d7c0eba04e706e281ff40f4a035104208301c0e3606c7003e81284094a0891044581b6c1bd9007d86a681c340e16050b0518401660092008d03b981c340e160eed044483bc41d6a0d4d03af81d740da20059051881f74016a007d027383714108206c701cf80d440e36050b840a80eae1da202e881cfc35340e1a070b06e2821040d8e0a31004680e3c1db2083f017d823b405d1007d805a81c2c0e1a0a3103ee835340da2008d03b9819dc17e6007d042080e7c1776029d0476803ac055e022d069040e7e0e1a070b0444821040eb20add06a681b44011a078503b981d7c0eba0bb90419808b411c6034f01a880d14107a0517028f8070c0f3a04dd043d8042c08660e8103188237a045b008d06a681c340e16039b01c6821dc107e0e8104768042a00fb0773033b82fcc016a070b0386828c40fba0d4d0368802340d8e007d00e9820cc107a0d8905908310411c5007d833b81c2c0e1a0a310046835341776029d0476803ac055e083f003e833da016b008d0639819fc1bd60d4d038681c2c1de60633051b822f4105a0841033b820f40d8e0c8303748074c053a02a7015883b4a00b30049004681dcc0e1a070b0776822241de20c73033f837ac1a9a04a1025282244111606df0783801641de6063306aa828dc117a082d0420819dc107a0c8300dc804a4131e0d748046c1dcc1a9a067503af81d740e1a070b05f4829ec09ce03ab076d80d4200b3070b038683bb4111204a5044581b7c094208ab0448835340da2004903b983ad400b2067705f980234016a083d075e806d401c70d75005ec0ac4053900b5838781e1409d2082d031b835ba011b0677038581c341dda088902508224400920eb50639819fc1bd60d4d042081f1c0d8e0c8300dc82a04053a083f046680abc00fb0381073e401660e16070d077682224094a088b0250822ac11220d4d0368801240f0a07730639819fc1bd6076303af83714108207c703638320c00aa0ee3047181ec41b4208f8802ac11d4036e0efc8024c1c340e160eed0444835340cea088d036883bd41dee004903d882fcc14f603a901d5821040d8e0ee3023a80154146204a1025282244115601b7041e81e041df9005586a681c340e16088d077b801240f62067505f9829ec07520841036383bd40da2039d043b80eac071e083f070180bec02360c73033f837ac19060eed044483bc41d6a07dd006f80ba40942059902cb8224417de001d052c836520093070b0386822341dee0ec5077a835340da20eed044483bc41d6a076703b68223c0ce200550252828c40fba0e7f017480bec05ee0305002c81ab40d6a0049012d401661a9a070d0385826c4135e004b004683ba4073e08768024c1c2c0e1a088f06a6801ec00fa0049002c83ba40216039f005a821da00ab076d033881c2c0e1a0767044781c940e66072f077b83bd41a9a088d036883bb411120ef1075a831cc0cfe06750339819ac0f260791044581b7c0d4a024102858235c017a016700b9805c404de025b0725808a4045a0227043c810640f160ad704ee8274c139a09e30553812a4098204dd0071801f400b2005507278042201c709c904e2819f4137e070d0385828cc1a9a066f0336832fc13e2067903358039c01c600e5006c827a41c9e067b04e08270c19c209590584822941692086502ce8032c10ee05490082802cc0ced0aa7838581c34111a088b036f828c41cfe0850846bc1c2c0e1a088d03b38223c11160241035281b7c0eda0671039281ccc1dea0d4d036883bb411120ef1075a819d40cd6079302508126409460a31073f80ba405f602f7018282a9c00fa025b002c8392c0452022d04d7821e408320ad70727402f60e16070d044581db40ce20767044781cac0e660ec506a681b4418e6067f06f5819bc0cda066b033482244115601290097820f413e604030236811bc0d2e067704208235c0d8e0c83005e82c441ab90ef786a681c2c0e1a088d036883bb411120ef1075a83bdc094204a50260822441156088b036f83be40576026d013783bec1e060f05078083c240ece088f03528059c0252083d0236811bc08e20677042083c2e017a029c8784c1c2c0e1a088b06a683c1c02ce0129041e811b408e20677062180a721e0f06a7035283bfa1e0b070b03868222c0e42073303c083c141dfd) (ReplayFast.packedGroup 2 0x111008b80d4c069a04a1049e822440b220595022b823b416fe082d05ef8311c107a0841034a8147e036e0a3a822bc1c340e160eed044481d8c0ebe083f01c681f1c06e5034d81a980abc0222008d03b981c340e1608890639819fc1bd60d4d03af81d7414620001047682054107e071d038d80e34071e038101a6821040cee050b043b831d4043a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x351010e8038a016b00490046835340e1a070b005a8145c069a022d042081b1c020e0d89047683102069b0517005a8016400920773038681c2c1dda0889077883ad41a9a) (ReplayFast.packedGroup 0 0xd3601e208ed041f80e1c136608e301bc820f40e9607b506e2828dc0cee))))
def a0 : List (Nat × Nat) := [(0,0xa083f81e20e105c82a414608003b01c00bc03e), (36,0xf006f82a4146080), (42,0xf9070834018c0a905181640ae019), (44,0xdf054828c100071), (62,0x7f03001600a304702000ec06e02f00e0060020), (70,0x7882a4146039), (77,0xf106c03541460a004302100f8060), (90,0xdf06002a4146080), (94,0xa483e010007903b01a00b0038), (113,0xff07c03841be0c805182000d0038), (145,0x5c028c082031), (159,0x1e20d505c028c07a02d), (278,0x14007883001720a90518264100030), (422,0x3c41c20df06082c81520a6051821810808003b010407e038), (424,0x3f81f00f105c028c0ec03f), (427,0xf105e02a4146031), (463,0x7882f414603d), (469,0x7f030010007f03b01b80bc04101f00e0060020), (645,0x5041f00a304001d80d0038), (647,0x78828c07e031), (655,0x8c02600ae04902080dc032008), (1922,0x29c0ff070834419c0a303701780ae050), (1923,0xff058028c09e00f), (1925,0x17807c02000f20760340160082019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x102e281e140dbe06db036c820f400b20879027481c4c0a0605210201810141b4e04cf05bc416660c360d4d038681c2c00aa0a01033b82f940626059905194186e18e6067f06f581c340e160c75075e82fb20b330d4d002a819dc0632070b03868222c136e09bb050481524036a00490094831b4180e0597859d805020a930d4d047681c340e16083d002c82dfc10590055804681e1418e6067f06f5835340e1a070b06e2821040d8e0c83000e80154074b0a01001540e761a9a070b0386820fc11da008d03c281dcc18e6067f06f5819d4061a030f0185829ec12a60a3306e281fe409ee04f50420819c410f206c7064181b340d3a039d047181e940556083d000c8010c08ae06e101d1c28140131039d838681c2c074a039d072f821da0557066d0386819ac0cd2066f0385831cc0cfe0deb04f9819c40d3a0d4d036683714108206c700468238c0f4a083d008f80aac10ee08c103d9804320557066d0386819ac0cd2066f0385831cc0cfe0deb04f9819c4006a0d4d03668320c1d020d3704fc83792016b0d4d038681c2c016a083f047680aaa016b070d038583bb41112078503b9800041a9a0675005a828c4061a030f0185829ec12a60a3301c7813d410f2057d009180e8c0a91057d834f81a7417cd00b58088802340002070d038583bb411120ef10639819fc1bd604a1025282244016a082d0471831d4071e038d01c0819dc1082087700dc835ea0a93078503b9831cc0cfe0deb06a6819d40e1a070b018680c3c06160a7b04a9828cc1b8a038f01a6813d4108208e3063a821e40d8e04658610820f207470115038681c2c1dda088903c281dcc00020c73033f837ac1a9a06750337819b40cd60669022b827cc07460517051880c34061e030b053d8254c1466038f03fc813dc1bca046503384145e0e1a070b0252811ee1e0e088a81d1c1dcc08ae06af035681aac190a0111004681c340e16082d063e820f41082034d033b8074c1dbe0029046c8345c18f1034d81c781e9205570c8500b28045402220001038681c2c1dda088902e2802340f0a0773075a831cc0cfe0deb06a6819d40cde066d0335819a405560a31018680c3c06160a7b05198139c1b8a095305818349c108207f90338821e40d8e0c83036681a74069a083d0370826e408ae09f3008f8292c074607a5060d80e7409ba087700ea83b820747066d0386819ac0cd2066f0385831cc0cfe0deb03b98115c13e60d4d033881b34022a03a306f2811961d020b8c822bc1c340e160d1e81d1c35340ce206cd008d80454011a0c73033f837ac0cde066d0335819a40e1a070b01ce80e3c10ee0b4b074083a5a069b0d4d033881b340e1a070b04168238c073a087707408204205570001038681c2c1dda0889077883534094204a50448822ac016a082d036780aaa016b0773038581c3411160f0700b98054c0f0a083d075e81b6c02520049012a8301c0ffa093d033b828a4016902ab83b981c2c0e1a088b0783805cc02a6011703c2831cc0cfe0deb063a82dfc00b206db00948012404aa07fd049e819dc124204e9005ac06d40281005982e281e140ee60d4d033a81c340e16083d027481c4c0a460403018c811b414f50049836d824920003070d038583bb411120ef1075a801240ee60785004680164016a05c301a680aac05f6000104718048c107a0ebd01c38139c17a607fd060380e54106e0c15044d40e560e1a070b077340e1e0cee08d90285400060556011101a6802d400b20049038681c2c1dda0889077883ad418e6067f06f583534074a038701d1800040cee083f04208128410660c83051d822420557034d005a80124011a0d4d038681c2c0556039501d180fa410ee084101ab83a0406a706c7008740aae069a00b50024802340e1a070b07768222418e6067f06f5835340cde066d0335819a411c6083d075e8048c05560353008781ad40d8e084106e2828dc0cee021d0071828c408ae044f0232833341122087b044182c1405620ca4822bc1c2c0e1a0eed044480124011a08e30420837140cee083d005a828dc043a00e30518835340c5e0add01a980d340b86075b03c281dcc1de20eb5033a819bc0cd60bc901a281efc0f0e0749030d81d2c11660a2f024f8222c106a088f053c825b4159a0d2b0532823ec05d208770664828ca06a7070d03858012411c6083d077682224016a05c303ad802340f0a0773075a835340cde066b03b181d7401aa0e8101fa821dc12aa074f01b5821ec06a60bc903c38389c1a0a07490431825b40796070f075d83714146e0a31044781efc0cee0cc1010e828bc03860aa1067340d4e0e1a070b005a8353401aa075d03b1801241d02087704aa821ec06d607730776822240eb605c301fa8238c107a0ebd075a819bc0cd604c302278243c08ae0dc5051b80d4c0cee0cc1010e821840c6a0ce702be80ac409ea0c4c822bc353418ba047b03a282e8205570123038681c2c009208e3041e80d34016a008d06a681d8c0eba02ab042081b1c08ae0891044b806dc021e00d507408145c10ee095501b48152408f501238091835320a2f00b5002481c340e160eed04448170c0f0a0bc903c383534055608410363820fc069a075b004681dcc07ea035703a780f2c021e0e8107134115e1a9a070d038580aac108206c7041f8012411c6083d075e83bb4111200b502e1802340f0a07730337819ac0942049f024c8128c089e0caf05188222c11320bc9073980f94079e0bb3051980d5c111e0dbf059840aae0e16070d041f802d41dda0889038783aec0556044f052a40aae0e16070d005a820fc1d6a004906e283bb41112008d0471819dc107a0a37010e8038c19ee03cf044780f2c1a9a03e5051881b3c1d7a034d02e181e140ee60ef10639819fc1bd6066f0336819ac0cd2076103ae82244119a01b504af828bc17760d3d015580adc195a088b00c981fe4150e012d04f980d4c10ee0e8106f2818a41b1d0353851b835340ec6075d031682392069b00b50024802340e1a070b0776822241d6a0d4d03b181d7c0699) (ReplayFast.packedGroup 3 0x14f80a7827cc16fe0dc3001a832e20b330677030d802340ee6070d038582224105a07a305ef820f407360a2900da821dc1aea02b1066e413a619be0c5281a7c21cc10f50045838581c341116039d051883534107e08ed030d802340f0a07730639819fc1bd6066f0336819ac0cd2075f03ae816641ad609f3000f804bc0c5a04e9057b8010c008a088f041b83bfc0a06010d04c281c6c1b6a0e81051980d3c0cee087705a0806d407360da08274c35340e16070d041f823b4011a07730274820b40c6e097f002182bc4111d062d830d81c340e16083d02a4820b4008609fc8314c1c340e160eed044481284094a08ab044581dcc0a2e))
def a1 : List (Nat × Nat) := [(0,0x6f82a4146080), (34,0xa003c41c20ce06302d81520a304081d80bc05702800c004000e), (36,0xa703380dc05e02b813c09200e), (42,0x7c83c41c20c6054828c0ae05001b80c001c00c), (44,0x7883b81c20c6054828c102048), (90,0x141078837c1520a3), (145,0x2e0146031), (167,0x2ca052425c10007f83f41e20d0058028c12408a04302100e003e01e00dc0600290090030014006), (341,0xa003f41f20f105c02b01520a3036013407c006), (422,0x1f20f105b82a4146028), (423,0xfd07883841b00a004302100c0054), (425,0xa0020008203e01e00e0060019), (451,0xa083e01700a304001d8092038), (458,0xbf03f814608003b01b80bc03e), (462,0x140078838416c0a905182040fe076), (465,0xb603b014007c03801b80c004c02000b0038018008), (466,0x2600b005001c00c004001900b0038018008), (555,0xf1058028c01e007), (562,0x2820c8043021009a0300100038018008), (573,0x3fc19c0b0051821810800f), (628,0x17807e83e01e20e1051828013208604201e40ec0750340180070035), (651,0x1fe0e106f82c014600f), (676,0x4b81fe0f107083181520a3040812006e030), (702,0xfd078828c09a00d), (715,0xa403f41e20ee05481c00d0058028012408c008), (716,0xfd07c03c41520a305002640ec06002b814009e028), (781,0x3c4146009), (788,0x1fe0f106f82a4146051)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdeb063a83ad40ec6075f036f802d40116083d00db801640432084706ba80e1402960ea88045c02d40a7606df038681c2c111207c70260812a4094a049d0448836a410820c73033f837ac00020843063a81d8c0ebe07810236803f40116087b072b80f5419d2037b01c280e2c10ee008f00218351a011f070d038582104003a053b042183534016e06c70367831cc0cfe0deb0337819b40cd6066904f98364415860ac5004a80444042e0ba704c28372a0117070d0385821041122001d029d81f1c09820da900008210c1a9a00b70363831cc0cfe0deb063a81b3c1d6a076303af806ac02da002b00978044400a6008100478022c06f600e101ed8367a0117070d0385821040cda066b0334819bc18e6067f06f5827cc000e084306a6802dc0d8e06cf01c280e2c10ee0e0306c8839ac007203190048815bc0506008a807ec1c340e160889023681e040a760d4d0420802dc0d8e0c73033f837ac18ea06cf0337819ac0ec6075f044d8211c06e6038501ee80f5410ee0743072b81d5410f604dd06bc82924148a011104c2828ca016b06df038681c2c111204a50455822441b520001042183534108200b70363831cc0cfe0deb063a81b3c1d6a066f0336819ac0cd2083f000e80164107a07810236802d411da04e5020181c6c0e560517077f80904007a009906a38359c140900b5838681c2c107a083f036f8000410860d4d0420802dc0d8e0c73033f837ac18ea06cf005a80c6417ca021700888014c04c60dfd046e837e4111d00b5838681c2c111204a5005a820f408da07810420820fc003a04c100008092c01fa02ab05d3815a40806056f04ba81ca406da04dd01a7c10b419f902ab838581c3410860d4d0420802dc0d8e0c73033f837ac18ea06cf0337819b40cd6066900a88098c04ca002d05598013402eb068704f9405460dbe0e1a807ec353404960315038681c2c111204a5005a820f408da07810420820fc003a06df026080004108600b70363831cc0cfe0deb063a81b3c01fa0175049080544005601ab043d812141d3e04dd012b81c740e5e02690132837f41dfd024b838681c2c111204a5005a820f408da07810420820fc003a04c10254812740002084306a6802dc0d8e0c73033f837ac18ea0a33007e805d4124201510015806ac10f60e570242815c417920a4f01da405d60e1a070b0444820f408da0781042183534108200b70494815bc12ea036d040e82a140769015180408014c0dbe070b03868000410860d4d0420802dc0d8e0c73033f837ac18ea06cf0337819b40cd606690559825c4009a09f306db81a14006a0ce90500821ac0f960e49028b403f60e1a070b042083534108606cf02b4815b40a4e0529043d821dc14e200530735402d60e1a070b0420820fc003a06df06d48000410860d4d005b81b1c18e6067f06f5831d40d9e0eb50337819b40cd6066902c98164419d20bef035280374007a009906a38027c140a09f30022c1a0c00590001875a831cc0cfe0deb06a6819d40e1a070b0776822241de20001002282234061e03190518829ec094204a504488222c115600b5041f803f410820c83002c820f40f02046d077e403f60e16070d005a820fc1dda0889000083534008a088d0187828c4094a088b02508224409520675018c829ec06420b5d077883ad40e1e03a90704822cc165e00a70425803f40b260591067482fbc0d4a00dd001e8188415dd00fd838581c34008a088d07768222400020d4d0187828c4094204a50455819d406320a7b077880c8411220e09070f811cc0752088b036f812a4062a0a3302b4803f40ad900b5838581c34008a088d07768222400020d4d0187828c4094a088b036f8128411560891025480c5414660675018c829ec06420ef101c7814ec016a04730704815a40ada0e1f007ec385c04d60e18805ac1c2c0e1a000106a680114111a030f0518819d406320a7b029d80e3c1dda088902528222c09420891025481274062a0a33019083bc41d6a0c73033f837ac0cde066b03b181d7c108207c7044b8320c06f603d5052281d0c0eaa00590523820f200b301b70094805b2008b0001038681c2c1dda088906a6819d40ee607850046802d40c360045002c828c4061a030f0185803bc14f60a33027383714071e0c1d04a982d4c1606084104718048c0ff20879015581b1c107a057d022b83b5c0dc20a010015811d4038a034e802cc01140c360001038681c2c1dda088902e2802340f0a0773077883ad41a9a076303af81284094a0517031482244111608ab007e8016402520151042081f1c036e016d042380e3c07020677043b80c4c06320d7b05198148c02960b3b0599405b6003a0d3b051d405460e16070d04488222c115600590094801540c36008d03b9835340ce6066d033481a041b8a038d063e819dc11c60d73018980c64036a01410519834f40562017500a6806841b860a2f014f8059c032e08cd03838091c04960b29000f829da01fb0d4d0022801540d96070b038683bb4111204a50445812841122062903b983bc40ec6075f0603816440a060595007e80e3418fa08e301bb800f4107a08ed00a7c04a4165900fd807e819dc0b2a0591060383534008a0055036581c340e160eed044481284094a08ab0445822440ee60517030d800041de2076303af821040f8e01b901b9828ec0102016d00248152201fb059502c8801140e1a070b0776822240ec6075f06e280e3c0f8e037a802ac1c340e16088f0281835b2008b00b503b9800040e1a070b0776822241de20eb506a681d840eba039d051881284094a04a9028b818a4008a06cd036580d5c10d6088f040b80d5406b205030519836cc062606768022c22ac0e16070d0445822441112039d0518820fc0b8a078503b983534008a06b7035881b1c01fa00550420819dc11660313018c828cc0b320151041e831b4036a014e80a8c2b740e1a070b04208222411c6046f042a839cc10e607ec80a7c1c2c0e1a089106a6823b40c360c73033f837ac0cde066d0335819a41a7a0d75000f80544029d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x843063a835340d9e0eb5029d8023c00b208ed041e811b409ca040304ba81ca40e5604dd02918148416fe041100408207417ca0bc28047c14ec0e16070d044883534108200b7036381b3c0ec6075f044d8211c06e600fd01c280f74107a0877036d806dc1d020d6300864022e0e1a070b044481f1c11220da900008210c1a9a0841005b831cc0cfe) (ReplayFast.packedGroup 0 0x47c1e14094a08ab03e3813040952049d0448836a410820c73033f837ac0002))))
def a2 : List (Nat × Nat) := [(0,0x37c1520a3), (34,0x11804c00e004001900b0034010005), (42,0xff07882dc14602e), (44,0x35813007602f015c09e04902080dc032008), (69,0xff07c837c1ac0a304c01c40c004f), (71,0x1fe0f907883841be0d605b828c13008604201c00c004f), (167,0x6702b80dc05e02b814009e04901f00c005e026), (168,0xb803c014607d03881a009e030), (182,0x35813007602f01600ae04602080dc032008), (186,0xb28092045021810802500a8048014006), (423,0x3f01f20f506e83141680a3)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d506b6836140e850085838581c34107e083d043d81d8c0ebe0435021d81104088a097502ac8211a000b0005069b81b040e1a070b00e0821ec004a01cf00008210c1a9a00b70363831cc0cfe0deb063a81b3c1d6a066d033480ed40226011b0642839ac00860ec904dc801441a7e0a33034f8021403d201e1004e8035c143104e7838681c2c0382087b04b082f2c0396083d00e8821dc10460d3501b6828cc16d2043481dac2f2c1a9a06c703b181d740e1a070b00828380c10ee0d3501b6802d60f5603668043c1c340e1600810250822241082017500e0821ec004a01cf00e88022c0dba04510258812bc1b520001042183534016e06c70639819fc1bd60c7503678080c040e01ff008380414016a088d00438380c01ba00e1043b834d417de036d02c38366c1b310087838581c3410860d4d005b831cc0cfe0deb063a81b3c107e0eb901ee80e1419d20877069b8021c073b0aa30028405d60116070d03858020409420889036e811440002084306a682104016e06c70639819fc1bd60c75036781d8c0ebe0d610101807f403fe027300158209c02ea03550083835640e16070d042183534016e0c73033f837ac18ea06cf0337819b40cd60669000c8024c07030dab04f940d560e16070d044681b741a9a0841005b831cc0cfe0deb063a81b3c11360d5507778096c042e0ba7048a82f1414650175810183534016e06c70639819fc1bd60c750367819bc0cda066b033481c340e1600b5044d820dc003206a504f9835ac140d00b586a681b1c0e1a070b06c48041c020a0877047683ae4073e036d03d64022e0e1a070b004081284111206dd0228812ac1b520001042183534108200b70363831cc0cfe0deb063a81b3c1d6a0677018d8073c03ee020300fe80ae40052029d01508085c111a0d5106c48041410ee039f051681eb201030da9038581c340002084306a682104016e06c70639819fc1bd60c75036783ad40cde066d0335819a41122008b033b806e401020319010b80a74054e02a9015b800a4009a0a9500ba40206016a0081038681c2c108208910045819dc03720001042183534016e06c70639819fc1bd60c750367819bc0cda066b033481d8c0ebe088d002a81a9406aa002b0014835ec104e001b043b8211c13e6037f074a835ac000e087b01c080e7411120b2501d4c1b74140d039d804581c2c0e1a08910639819fc1bd600010421831d41082067700dc83534016e035506bd80204016a076303af81b1c005608270423821dc06fe0029074a819b40cd6066903378006c13e60007043d80e04111a0d6b002a81a940d9e0eb5024e81294095208ab01ab828cc073a010504bc80e7c0f5a0e390516821e4054206d9050140e760e1a070b043d8000410860d4d005b81b1c18e6067f06f5831d40d9e0eb50635826e40a16083d036c8248408c2038d843c82d0c12e90357838681c2c10ee084306a682104016e066f033581d7406ad0381838681c2c10ee067700008210c1a9a0841005b819bc0cd6075d018d80c4c11120a33024e812a406af053106cb82db206ab0081038581c34111a00550352802d4108208910045819dc03720da900008210c1a9a00b70363831cc0cfe0deb063a81b3c1d6a066f0336819ac0cd2076303af8044400a6006b00cc82a5413e60d6b050081b740db20889043c813040f8e0e390423800d4009a00510490801bc050603130454828cc075e04f5024582b440557058d04a8401be0e16070d00008210c1242088d002a835340d9e076303af80f7400de037302c881f1415a2077103fc8019a05070d4d038681c2c020e010f01bf83a0410ed00b5804081c340e16084104488022c0cee01b906d48000410860d4d005b81b1c18e6067f06f5831d40d9e0eb50337819b40cd6066900b6828ec025e005304f9802d4111a005506b581a94007a0a01002881b6402630035007ec38e410f100b5836380c64042e0a808040c1c340e16084104488022c0cee01b906d4831cc0cfe0deb00008210c18ea0eb506a6819bc0cda066b0334820fc003a016d051d834f4025e026304f980244111207810040823b401c2088d067481b7c06320217046e402060e1a070b0420819dc03720c73033f837ac00020843063a83534107e0a3b004f8020400a6001d005b81b3c1d6a0099001e8223c016a031901898223414660b7f040b81dac17ce0b3d0552402d60e1a070b0420819dc03720c73033f837ac18ea0d4d051d80444016e06c7036782a04174601068048c1c340e160841033b806e418e6067f06f58000410860c7506a6820fc1476009f008880074016e06c7036783ad406360a8107758085c020e00990446800f4106d008b838581c3411220da900008210c1a9a0841005b81b1c18e6067f06f5831d40d9e0eb50045806c40dba0091018f802d4107e005904de805b415a601110040804c409a204d3007e8041c021e0d9f03b482e540c7e024b838c83bfa01fb070d0385820f41a9a00dd0070833a41b5e0403038d81cac1dfd00b586a68022c0122031f038581c3411220001042182104016e06c70639819fc1bd60c75036781d8c0ebe053b004a826f415a6011103e38192c020e0e030324821dc070a037a804ac14ec0e16070d04488353400020843036781d8c0ebe00b48048c022c0e16070d04488353400020843036781d8c0ebe0091029d80254016b089b072d8357c1afd0095838581c34111a0091002a81a94011606dd0448836a40002084306a682104016e06c70639819fc1bd60c75036783ad400b208ed04de820f401020d83027282dfc0c9a0b968048c1c2c0e1a088d02d28022c11220da900008210c1a9a0841005b831cc0cfe0deb063a81b3c1d6a083f000e8016411da09bd041e80204013e0b7f004c82e4c007a008f83b58223a0117070b0386822441b520001042183534108200b70639819fc1bd60c75036783ad4111204a504558022c111a07850047820fc003a00590476820f408da04e5020181c6c0e560517077f825fc007a0af08047c1c340e16088900458023c1119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70d042181b3c09ca09210735809941ddd0005838681c2c1082008102508222402ea01c1043d82f2c0396083d00e780744011606dd0228812c409560da900008210c1a9a00b70363831cc0cfe0deb063a819bc0cd6076303af8021c03f209610273834dc0d460005041f802141686087900f4828cc0b3e0527021c8111406e603dd02ca8163c07b6) (ReplayFast.packedGroup 1 0x5843d820f4000a089b02d4822ec10ee0d3703518010c010a0d1b0480815bc16c603e906c9834b41a6609748042c35340e16))))
def a3 : List (Nat × Nat) := [(2,0x1fe0f907b037c1b00d706702a014609e04c024810c08404001e00ac054028013c09004101c00c005202000c805802a008), (55,0x9604001fe0df05b828c12c07903801a407e036016809c04800c), (64,0x1fe0df06b028c13004f), (66,0x1f20e906483041500a3040013c06e035), (69,0x1fe0f806f828c13004f), (71,0xf1058821810802e), (72,0x7f83e01be0b605182600c2057), (74,0xff07c837c1ac0b705182600c2036), (90,0xf405a82c81480a304a010407a034), (126,0x1e20a3043021009802c), (152,0x78828c10c08402600a404a005), (186,0x7f837c146098040016009e015), (293,0xff058028c11a02e), (321,0x2800f105c82dc14608001f00e0060020), (341,0x10007f83f41de0ec06f837016a07c), (426,0xb804601fe0f90780304146098040018409e029), (427,0x3f41f00da06a83001500a304f0260128034), (448,0x2ca04a0150092045021810803801800a404c0150090028010006), (454,0xe806c032418c0860420150098048), (462,0x29c12806702a00dc05e028013c0700300148090010007), (468,0xb0818409e0300100038018008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67f06f581c2c0e1a00010421831d41a9a06cf033a82104016e0005044581294095e042b025982224112201b1003780c6c0646031f053d8223401020055004a800f411da0a3b06bf8014c17210081838581c341a9a00050445812941112006f018f8223406360841025782244036200010421802dc18e6067f06f5831d41d6a075f041f823b41476001d004f80264007a088f06db82cfa00df070d038582104000a088b025282224095e089100d8810ac0002084306a6802dc0d8e06cf004082234010e011100fe82dbc00de083f0048823b41b6208370083401be0e16070d004082234000a088b025282224108204af0448806c41a9a06c70043807f416de06e3043c838e4096a0ecf041e8066400a6011103be812cc095a042b00008210c016e06cf075a831cc0cfe0deb0337819b40cd60669002a801bc0066003504f9820140036092100c982b2c026a010704bc8035c14660b3703958206a00df070b038680204111a005500028222c094a08890420812bc112201b106a681b1c010e01fd05b781b8c10f20e39025a82f8400d600530088812cc0f6a00010421802dc18e6067f06f5831d40d9e076303af80144009a003d049080254108e0acb033b80a0c12f2006f02d0828ca010f070b03868001411160081044681df4108204a50444812bc112201b1025981ed4095a042b025a8000410860d4d005b81b1c18e6067f06f5831d40d9e0eb50337819b40cd6066903b181d7c00520d7b00158253c10ee001b041f80254108e0e9504f9819dc06fe0d6b000381a1c10f6035705198021c0dce06e3041e821e41c720979006680454040602af063b8231c05420771016583792010f0d4d038681c2c108206c70639819fc1bd600010421831d4016e0005044581294111204af0448806c40052066d0335819a40cde002b000d827cc0d0e00810446835ac129e083f002a812cc0f6a076303af8211c0d9e09190101807fc140e0283003bc01dc00a10081838681c2c10820005044581294111204af0448806c40002084306a6802dc0d8e0c73033f837ac18ea0eb503758246403fa02b904a7820fc012a0b19033b400161a9a070d0385821040d8e0001042181b3c1b520081025081144111206dd004580014010e009d044680cc402320d550049807f404c608dd06b081e6c1d9e025b05d38072a012705a9044d81c2c0e1a084306a682104016e06c70639819fc1bd60c750367819bc0cda066b0334800a4005a01d100e08073c10f60355045d8006404ca087704f9839ac00720ec90028828cc01260df2808cc0cc4010e070b03868000410860d4d0420802dc0d8e06cf008c8041a0663070b038680274111a008700028022c010204a1044481b741b520001042183534108200b70363831cc0cfe0deb063a81b3c022202030134800a403f2079b07678070410f6096101988096c04860ce90120836dc1ada083e8198c1c340e1601c1043d822340dba0d4d00008210c0d9e01cb04908054411ba0a3306748167c0a4e0a2500f0c163c0b0501cb838681c2c038201cb043d404660e16070d004e82234010e000500458020409420889036e836a40002084306a682104016e06c70639819fc1bd60c75036780464022202030134800a40f360ecf00e0821ec02ea025b046e82e9c03970ec90750828ca02eb070d0385833a4048203df0447404660e16070d004e82234010e000500458020409420889036e81144096204ab00008210c1a9a0841005b81b1c18e6067f06f5831d40d9e076303b081d7c0eba0105006b8269c1c0600c904358391c107e0b7101ee80dcc19d20827012d8038604c6002c806bc35340e16070d00008210c0d9e00b70363804140cde066b03b181d840eba087703d58035c01c200dd044782fbc0b0e058d041581d0c0232014b81b580db406cd011986a681c340e16074906dd825e410d6076504174035e0e1a070b008c40276010e0005004581c340e1600810250822240dba045106d48000410860d4d0420802dc0d8e06cf004e8035c1b120107043b823b402330c0d075c4035e0b4a070d0385822241a9a0841005b81b1c18e6067f06f5831d40d9e01110089804640406002900fc81e6c03a201c10757821ec1d92056f0519814ac0a5a01e9043b8350401f9009d838681c2c09420889036e8114409560da900008210c1a9a00b7036381b3c18e6067f06f58226c1aa2083703ba823b40d4a009d008783a041a3a0e82804ec1c340e1604a10444812bc1a9a06c70639819fc1bd600010421831d40d9e011700b98080c04d209b906e083b32010f0005004581c340e1600810250822240dba04b10255836a40002084306a682104016e06c7036780c6c06460317018f828cc111a008707408027401ae010d045b822a4106e07750352800f40f72070b03868223410860d4d005b81b1c18e6067f06f5831d40d9e0d2f069f821e4010604f505bf8149201af070b038683534010204a1044480c7c111a0323018d8022c0dba045106d4823b41d72083f002a80f740d4a0d8c804ec1c2c0e1a084306a682104016e06c70639819fc1bd60c75008883a740052092107644021e0e16070d06a682224063e088d018b828cc0646031b036e8210c108200b70363831cc0cfe0deb063a81b3c0cde066b03b181d840eba087702948009406ce008703a1831741612094d02c0821fc10560921028e821e41c560f0702be82272010f070b0386835341112031f044680c5c14660323042081b1c0e92033102bd821ec0382002900fe837ba004b066f03358365a000b008b038681c2c010204a10444812c4095600010421835340cde066b03b181d74000a031b018b80c7c1466088d0012821dc0a520e9506cb80d9a004b06dd06a681c340e160841005b81b1c18e6067f06f5831d40d9e0d370004821ec129a04e50490820f40396012b04ad8361c02960d388002c022c0e1a070b004081284111206dd0228812c4095e0001042183534108200b70363831cc0cfe0deb063a81b3c0cde017500e880704036201cf00e5800940009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3906a681c2c0e1a0001042181b3c1d6a0ca70019809e404fa072503b8828cc10f6087100314024e0e1a070b043b833941749009183b181d740e1a070b074080e7c10ee0ba50045c14d406d1008786a68041c021e02830040c1dd407a205ad03ab826a200df00050639819fc1bd6070b03868000410860c7506a681b3c0226015306f14001618e6) (ReplayFast.packedGroup 1 0x9585cc820f4013a0383043b83a040129009d86a680c6c0e1a070b00488025410ee009305168009417120a33019682ea2012b))))
def a4 : List (Nat × Nat) := [(2,0x7f837c146098), (18,0x1fa0da05e82d414609e), (55,0x2820ff07c837c1900a303401600ae050), (59,0x2500a801f80e006002f014809001e008), (64,0x7f83c41820b805b826408203d), (67,0x5001fe0f105b828c13208001f00e0060020), (69,0x7e82f01700b505902900ea034), (72,0x1f00f105c028c0ea03d), (73,0x1f00bc05c028c0ea034), (74,0x17809603e01e20ee06f83681a00cd05b828c13c099043021010007903b01d40c205d02c00e005200c), (112,0xb8826007002000c8058028008), (165,0x3e41780b50590290128034), (186,0x1fe0a303881bc09e03f), (240,0x10007f83f41e80ec06f837017e07c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10421831d41a9a06cf03b181d840ebe056902b6837ec1242083d0716806dc026e01a706f683a0410f609330242812241cae04330296821e4146603d5040480ddc0e36072b001e828e406be0cb7059680b6405a202e50609816720047070b0386801bc11160da9002a8001418e6067f06f58000410860c7506a681b3c1d6a0675006c829ec0a76039100118128408e6099b0448837ec1242083d036d804a41aea0d8700d0800f41bce01928011c1c2c0e1a0675006c829ec000a03910103814ec0b4a005500378222c0d4a0da90639819fc1bd600010421831d41a9a06cf075a81d8c0ebe0889036481b7405620317018f828cc06d2042b001e8362c1902010d045b81dd407a20757046080fd4114e037b0717834fc107a0023057d8224208570d4d038681c2c1112031703648001407220207029d8169400de088b06d480004108606cf03b181d7c182208a9072d80ddc021a04bf02c781e1c1b790369838681c2c111206dd06a681b24000a0675053d80e440a7600550639819fc1bd600010421831d40d9e076303af8371c18220c0101bb835a4112102b186a681c340e1608890364807dc040600868103c0ac41a9900d9838581c3400de088b06d4800141a9a0001042181b3c01b203910103822240d9206dd018d807dc040600870158c23b41d7102078002803640722053b02d2801540e16070d00378222c0d4a0da90639819fc1bd600010421831d41a9a06cf075a819bc0cd6076303af81284093a04a903c2822ac06620207051980c4c05620801043d809dc054a02af0154828e4059601c106008226c06ee0c7f043582c34145e093501ea8369c0ee20d3d03d382d6205630d4d018981c2c0e1a0001042181b3c1d6a0c73033f837ac0cde066d0335819a404f202a50154820141961020783ac80e440b4a0055038581c3410860d4d010380ac407120113014f804bc063608c88097c11cc0eb207850639819fc1bd60c75056d838dc09ca012e814fc1c340e16087700128228a01b3006f002a8001400020eb506a681d8c0eba070d038580364063603130444828cc093a04a903c280cc4071202a9014f810ac10ee03830012828b406d1042b838681c2c111207590274410261006087a81efc19bc0cd6070d0385821ac1cc203b581e381fc207130d4d038581c34108606cf0639819fc1bd6066f0336819ac0cd208050165827cc1cc208190012821da06630005038581c34000208430490831b406ad02cb8639819fc1bd6070b03868210c18ea0d4d0367819bc0cda066b033480134100a0e3a8158c19bc0cd6038903ba80f44048f08fb01fa4081e0cde066b03b181d740e1a070b074080e7c10ee038301b580ca4161208cf03a1404be0e1a070b044481d640f0a0711023781374100608ad02044036600aa070b0386801bc111606a506d48001418e6067f06f58000410860c7506a681b3c1d6a06730337819b40cd60669034080ac4066202cb041e8289c040602b90103808240f060087015080a7411da0bf5006c81bd41242020d01ab822240dba0a0706b5827cc076a08910455804bc04c6040500b3805ac032e0469012381bbc0e0e081d049f81a641c7103b58002811441aad0357800281284115603228158c1c2c0e1a006f044580154000a0c73033f837ac00020843063a83ad41a9a06b7035a81b1c0d920889025081274095204c103c282244115603570191808740252029d007180ac40e22046f05a38051a06af070d0385822240f0a0c73033f837ac00020843063a835340d9e0eb50337819b40cd6066903c881e3c124204ef014e81c4408de02a9040481374009a080503a4827cc0e860819001a821dc10d6038301dc83984174902cb802a81c2c0e1a006f044581a94000a0c73033f837ac00020843063a835340d9e0eb50337819b40cd6066906b0822441156009503c280cc406460921014e80b2c055206d900268201410f2035584f9800d41c710331835281c2c0e1a0001042181b6c043a02ca8191c1c340e160d708165c31cc0cfe0deb038581c3400020843063a835340d9e0eb50337819b40cd60669014e80aa41406080506b34098e0dba040305a382e64043a012906754072e0e16070d00008210c1d6a02af028582e64026309210201402560e1a070b05928222200df00550002835340e16070d00008210c0d9e076303af81294095e0889044881b24013a006f047680f7403820677018d804c4042e092105658072c0706033f043b80dcc1b12058501018025203970005038681c2c094a0889025782244013a006f06a6823b40382067700008210c00aa0131010b824841596031b01ee81b240d9e0eb503b181d7c06ee0585004a8080c05720105004880a82012b042b000281c340e1604a50444812bc1122009d00378353411da01c1033b8015402620cb303b8819c400020843010b8248415a20acb018d81b240efa04b30256812d412320be1046381b8c10f204f50519825e4022a02af004a404c61a9a070d03858129411120677018d81b2418e6067f06f58000410860c75036783ad40cde066d0335819a4053a02a9015c80134100a091904f981b8c026101c181c883ae2013b0675038681c2c199a01af00d6829ec107a05a5029d80e441141006f86a681c340e1604a5044481b24095e08910215812d400aa00050639819fc1bd600010421831d40d9e0675004e829ec0b4a053b01c88046403820317018f828cc1b860c8100e58377c09ca092106f0801bc029a010d051c822a203970d4d03678080c03fe010d0454800f4172101c1800281c340e1604a50444802740cea0a7b02d2814ec0722011906a681b240002084303678021c04060b6e808cc1c2c0e1a0675053d81b9c1d5a083d006bc11dc0ad1009d86a681c340e1604a5044481b240efa04b30256810ac096a000500008210c0d9e031b004380454040602af016d8246417c208c70371821e41c720095037381bac1d5a0c8102d28289c15a20bfd027a81fe410f608f70519402561a9a031b038581c3400020843075a802540541) (ReplayFast.packedGroup 2 0xd9044481b24013a09030448812ac09620c11019c838bc07a2058f01ed80f5416ae0743047980d241b9a07490086826141b7900d9838581c34111604a1044880ac40db601b5006c40ac60f0a070d0385820f409ca0356806cc00140b4a0785038581c3409420891004e82b6c0eb204a9024e80e44040e053b06668222c1b5200550639819fc1bd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x843036781b24013a031b0448820cc08a2008704768355a01b3000500118333400de0c73033f837ac0e16070d00008210c18ea0d4d0367819bc0cd605a5029d80e44040e) (ReplayFast.packedGroup 0 0x27610f60407021782022010f00d9033b8008c000a0d4d038581c340002))))
def a5 : List (Nat × Nat) := [(17,0x3fc1e20df05b828c0b0038), (55,0x3fc1e20df06782dc146038), (67,0x3fc1e20df05b828c0c2038), (74,0xb0038014608002c015c09e020), (78,0x1ba0d8068032418c0b705002641100860420150090018), (107,0x8003e41ec0e806482e0132078), (108,0x3fc1f20f106f82dc146038), (140,0x8003d81700a304c81e00c2051), (151,0x25210007e83e41e20e1063028c132068030013c06a029), (152,0xd8068032418c0a304401a4090029), (224,0x3fc1f20b7051826407e036), (229,0x14107c037c1b00d0064831814608804001e40c2038), (291,0x4001fa0da06082f81700b0050027812408a), (305,0xf807403601a00c9063022010007903b01840b005702780e0052008), (335,0x3f41f20da05c028c13c034), (344,0x7f83e41e20e106f8338146048), (357,0x4a01500a303400e005e02d), (401,0x3a01c20d0063028c132048), (408,0x7f83841be0d0067028c0f2069), (426,0x594078833414609204502181080290128048014006), (427,0x7f83a01c20df0680338146048), (452,0x2500fd07883681500a304f01a007002f), (474,0x3f41b40bd056827812408a), (495,0x1fa0f106d028c13c02c), (516,0x1fa0f107083601a00a004302100c0054)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9210636820f40f06001f0447836940b120170800fc1e0c000a0711033b805dc02d60d4d038681c2c010e0889018d83afc0d920023041f823b400020843036783ad4042e09210636803640806040101508007c10d60e3903b8821e4103a08210371813dc03ee0a330101809e404f608c50586405de1a9a070d03858021c1112031b075f8008c107e08ed00008210c0d9e0c73033f837ac035e0833044882c34095e04ab0228835441115001f838581c34000208430011820fc007a0d4d00438222406360ebf0364823b418e6067f06f5831d40d9e0eb50337819b40cd6066900bb80144006a09f3000f82244095e04ab02288358411160d51009ac080c1619001f835082b1c003e013504fd405de1a9a070d03858021c1112031b03648008c107e08ed00008210c0d9e011300ff82c341ac20acb0455405ae1a9a070d03858021c11120677018d8008c107e08ed000280004108606cf075a83334013a02170490831b4107a0783022d811a410f600d90150809dc04fa0a33043b8168411d6067100b88223c02d6011305868236c072e009080b8c1dac0a06092280b5c1c2c0e1a0891044483afc107e0c73033f837ac00020843063a835340d9e0eb50337819b40cd60669001e80144006a09f305638007c033a020100ca805fc118d00d986a6823b40d9e070d038580abc055a0b0d05bf81dd40b5a0cb2804ec35340e1a070b0043822240cee031b0011820fc11da0c73033f837ac00020843063a81b3c1d6a050b014e82c3405520da28043c1c2c0e1a0023041f8001418e6067f06f58000410860c7506a681b3c0f22078f0250812940f0a089104458021c013a046f0239820f40cee06db0198835d409de00e300a680c641162008f006c40276010e04a50250822ac0e16070d0448800140eb207850260812a4093a0023041f800041d6a0d4d004e819dc06620171015480a7402ee031900b581e5c107901718639819fc1bd6070b03868210c18ea09710047805c202ef067703c2835340e1a070b014e825f406360a33026e8200c11590171833b8353411da0c73033f837ac0e16070d0421831d40d9e066f0336819ac0cd2097100268298c106e0da5040b827cc161e0e55001a8203202d704a503c2802740cee0331004381c2c0e1a088b0002812a40046083f0250822cc1122075907788353411da0c73033f837ac00020843063a81b3c1d6a066f0336819ac0cd2079103c781b6c0252016b00b88145c01b204ef00bb8064c1302019b00d08010c009a01470344827ca02ef0711033b81c2c0e1a083f0639819fc1bd600010421831d41a9a06cf075a819bc0cda066b03348007c169a09f30199835ac10ee03b3071180aa4113a0103014e405c60e16070d044883534107e08ed00008210c1d6a072b03ba81dac0766088f0199800f415fa034a80b5c1c2c0e1a04a10448812941116012903c2802740cee033100438001409520023041f822cc0eb20ef10639819fc1bd600010421831d41d6a079103c7805ac09de0d3d006c800740e5607be80b5c1c2c0e1a089103ac83bc418e6067f06f58000410860c75075a835340e220b2303df8005c0d8e0155800e834ec1629009d804381c2c0e1a04a504458001409520023041f81284116608ab044881d640982049d0778831cc0cfe0deb00008210c18ea0d4d036780ac40db60129004e821dc07420ded014f828cc02aa0171006c82e4c12420d7500a6831cc0cfe0deb038581c3410860c7504b8820dc02d50171838581c3411220ef106a6820fc11da0001042183ad40e56076b05978260c111d016b838681c2c053e0a3303c28353411da0c73033f837ac10860c7503678376c12e2098506d281b241c560e27026e405560742070b03868222c0db6075906a6823b418e6067f06f58210c18ea06cf0337819b40cd60669070f8388402aa097100268298c111e0da504f9838ac006a074303b58209202ab0d4d008980534130a0993036381efa013b070b038681284112204a5044580ac4025206db0043822ac09520ef106a68008c107e08ed000280004108606cf07408027402aa0517006c8387c1c420e230089805bc021602550024405561d02070b03868224411160129036d8353411da0c73033f837ac00020843063a81b3c1d6a077503b581dc4111e0671001e81a941a7e011300b78020c0336010d00b582d84032e06ef07274027609ca009c806cc1c2c0e1a04a504458128411220ef106a6823b40002084303678145c127a0c0705bf805c40091009d8639819fc1bd6070b03868210c18ea0d4d0367824841cd6014d06ba4021e0e16070d02528222c000a04a90011820fc094208b30455822440eb207850260812741de20d4d0476831cc0cfe0deb00008210c18ea06cf033a83334010e0a7b0158806b40db601b7009b8069c09ba087b0400824cc090a0e57024483a0410f20a33035f8036406960349038d81cac0e2203a7028b83bfc013a0c15008681ac41c9e015500b5805dc02e2016105bf832da01b3070d0385813040f0a000503ac83334094208910252819d4115604a90011820fc11660087053d80ac4035a04dd00d3821ec090a0a330243812741cae093304008222c0db60ef106a680004108606cf0337819ac0f26078f02178262c013a00d901d381dd410c603f506f6832dc136a0524806cc0004000a070b03868008c107e0ef10252812a4094208910455819d40982078504598021c14f60759066680ac4035a04dd00d3821ec1002042f04c5802740866032d024e8395c0d7e0933043c83a04090e0485009b8222c0db60d4d04768210c0d9e00d907358044c02de010d03568393c040f015500b5403660e16070d033a829ec0982076303b0815bc0b26059102c5824f41056077101e44027618e6067f06f581c2c0e1a0843063a835340d9e0e1f07124021e199a0759038681c2c035e01b900da806a419b604dc8037c10bc06950023800281c340e16006f00118333401b2067703fb8021c111204a1026081d64112208ab026e806e4036a01a9041e8289c0139) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x843063a81b3c0ec2075f032081dac0a06010701018374c1baa01f901af8164c1bad009d800f816940e1a070b0043822241d7e0d4d03648008c107e08ed0002831cc0cfe0deb00008210c18ea06cf03b081d7c111e083703b582d5418de0721038d805c4063e010701018374403ee0ccd06ea4007e000a070b0386800041086067700bb80274042e) (ReplayFast.packedGroup 1 0x1b30a2700bb833341a9a070d03858021c1112031f0375802741d7e06c90011820fc11da0c73033f837ac0002))))
def a6 : List (Nat × Nat) := [(15,0x1fe0f8078837c146038), (17,0x1fe0f106f82dc146038), (55,0xdd06c035418a0a004c8258110018), (67,0x1fe0f1070837c146038), (78,0x3fc1e20e806f828c07002e), (108,0x3fc1e20e806f82bc1460990388164090038), (154,0xb083000f206102080f8070030), (170,0xd603c81d80bc05802b81180700370100064028008), (184,0x8003fc1e20e806802bc146070), (187,0x3fc1e20df05181e40b2038), (259,0x14e06701780b6050027813408c00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7015c807fc040a02a506f180a1c170a08df043b81eac126201048050c1c2c0e1a001f0446800041086021706a6802e40046031f037583afc0d92000503678028402320e0505c5807dc04e608dd0777805d41619011986a681b241ab500a1838581c34003e088d00008210c042e0d4d005c8008c063e06eb0364800140d9e04a1024e81304099606590448806bc01420151046e8095c1466024306748090402ea065f02c7835b4020e0951041f8044c01470e23043b402861a9a070b038680004108600b9075f81b2418e6067f06f5831d40d9e0eb5013480aec04e60b7b070280414054a01fb014f80b3414650023838581c34003e088d000283534000208430367822241de204a1024e81294095204c104488222c11560e1f00438008c063200a1005181c840e660781077f8145c107a024104838036604de00488051c35340e16070d044680c6411120e1f036f811cc18e6067f06f5831d40d9e0adb019180264025201b501358051c0282099305a3402861a9a070b03868223406320843005c8222408e607590639819fc1bd60c75036781e440f1e04f103e48159416ee0adb043b8026404ca0e6b04cb820fc16fa03d50721402660e16070d044681b7c1a9a066f03358054411ba0a33067480904148a03d704474021e0e16070d00008210c000a001f044681284094a08ab070f8222c0dbe0891023981d6409520ef10639819fc1bd60c75075a835340b260591029d82fbc19d2083f0459800f40d4a0a39006e8029c0142016f004c83c140092001d051380d5c0a9e07be8011c1c2c0e1a00010421800141112001f044681284094a08ab070f8222c0dbe089102398130409520ef10639819fc1bd60c7506a681b3c0046008702b4815bc0722083f0711805bc04ca015105198387415b60733070983c12010f0023038581c3400020843000282224003e088d02508129411560e1f04458224408e607590260812a418e6067f06f5831d41a9a06cf03c881e3c09e207c9038882b6c010e0391041f822cc1c46005301328054414660491024281fb410f6034b05a681b1c18c50087800281c340e1608890260800041086001f044681284094a08ab070f81f2415b60d4d0011802bc111606df0239812a4093a0c73033f837ac18ea056d070b8383c1c2a0e0b067e8099406c6099707204008e0e16070d00008210c000a0889000f82234094204a504558387c1116047303ac813040952049d06a6821dc100203a102b4815b4053e07c9070b8383c0a5e0a33056d80b8411de0315067a8389c05a20739049581252003f0005038581c340002084306a6819d4003e0be900578029c14f6083f0608830040b4a053b044881d2c01460921001181c2c0e1a0005033a83534003e0be9053d80004108600a7060882244015e0801043d8028c09ca083d00d38021c040a09210600828bc0e96083f029d8169401760c73033f837ac18ea0eb5008c82cac1d86088b018b812b4053e0a328051c00140e16070d033a83534003e0be9053d80004108600a7060081d2c107e053b02d28226c038200af043b802ec0d9e076303ae826840ad20529066682d9408e603410519820f41112036b018b81b9c0d920ebf03d5807dc013b020300844021e000a070b0386819d41a9a001f05f4829ec000208430053830040e960c110448802bc1002087b041f814ec0b4a0c73033f837ac18ea04e50490837d400470889024e812941c5a088a800fc001418e6067f06f581c2c0e1a00010421831d41a9a06cf0011820fc11da0087044481b24003e05a5004e8139412420ead00518044c00da008300a682dfc1bea087b040083a04164e010d0087828cc116e0775018f8370c0a4a0033065e4028e1a9a08ed0639819fc1bd6070b03868210c18ea06cf0337819b40cd6066904b88013414c6088f041b827cc0ed60dd304c28066c1465009d800f81c340e1600870444835340046083f04768001418e6067f06f58000410860c75036783ad40cde066d0335819a4013a003d006c8028c02d6017700898046c10660dc70028814e4112201a50563821ec13e6003904004028e01b2009d000f816940e1a070b0043822241a9a0023041f823b4000a0001042181b3c1d6a0c73033f837ac0cde066d0335819a40636031705198065c1c0a08b504488028c0142006d004182b1c16fe09f305688370c1ad6019b03fc813dc190200628051c1c2c0e1a0d4d00438222406360005000f816940002084303678065c1c0a08b5044880c5c146600d90011820fc013a003d0364823b418e6067f06f5831d41d6a066f0336819ac0cd2005100cd827cc158e00a305bf82e441b860c8100864066e0e1a070b001a800e410d60e6101e1821da032f070d038583534010e0889018b828cc063600d900008210c0046083f004e800f4003e08ed0002831cc0cfe0deb063a81b3c1d6a066f0336819ac0cd20113008b8046c1b8e005105bf814e41b860891001a805fe158e09f280bbc1c2c0e1a000104218008c107e009d001e8021c11120ebf06a681b2411da0c73033f837ac18ea06cf075a819bc0cda066b0334805ac0226011b01018014403ee0d6103718224410f20ac701aa405ae01b2001f02d2835340e1a070b0043822240d920023041f823b4000a0001042181b3c1c0a0107008782e840eea072705c781654124500d9838581c34000208430011820fc013a003d000f8021c11120ebf06a681b2411da00050639819fc1bd60c75036783ad40dd6031f006c807dc0406020100ff83814020e009904b881d5c0c4a0a2f05ea8246c107900d986a681c340e160087044480c7c0dd6009d000f81b240046083f0002831cc0cfe0deb00008210c18ea06cf00bb805ac0ed60dd1006c405de02ee000506668007c0b4a0d4d038681c2c010e088903648008c107e08ed00008210c0d9e0e0500838043c0ad2077502c982e3a02d7070b03868210c007a0d4d0476831cc0cfe0deb063a81b3c0cde066d0335819a40226011704b8801441b3e0253044582afc1bfe0edc806cc03640009) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91b048880074002f00170017402861a9a070b03868007c111a0023018f81bac0d92000104218085c014204b10254812cc0e9e08910445833a4035e00950139823720143070b03868007c111a000104218085c1a9a00b9001180c7c0dd60ebf03648001418e6067f06f5831d40d9e0eb50337819ac0142088b0252812bc095a01190448838141716) (ReplayFast.packedGroup 0 0x2f8101807f404e60e05046e80864107a))))
def a7 : List (Nat × Nat) := [(11,0x11804c82540b0038010006402c008), (15,0x7f83c41be0a3), (17,0xff07c837c146060), (23,0x5841f20f00518280132096043021010007103701840b0057028010407003701800a4040008), (67,0x1fe0f907b83841be0a3), (76,0x5c01fe0f0070837414609e04001a009e030), (78,0xb0830010004101f00f0060020), (80,0xff07c837c146079), (81,0x2500b4054028c10c08403400dc060029), (108,0xb883380dc05e02b813c09200e), (140,0xa0838014608003c81840bc050), (191,0x2ca04d816c092045021810807602b80f80700370178048014004), (205,0x1fa0f105180a404a005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d011f81fac1a020bef043c803ac0fc6005d00854021e0e16070d024f822440ef607590002828c41a9a030d00008210c01720ef1075a831cc0cfe0deb0337819b40cd60669035a81b940dd20879041e8289c0646046f01fe8108408020b4300d48064c0d1e09f3001a821ac10da076503b7800be1362088e8013c1c340e16088903ac81e440002078f027982234000a0a3106a680c341de20c73033f837ac10860c75036783ad4098e04c302628007c056a02a9015b80aec15ca088b024f8008c112206e50374821e4107a0a2701918100409160ad502478104c07fa042101fb82d0c14660ae300d4809dc1c1a019300c2821dc145e0027019780d2a0047070b038682234000a0a3106a680004108606cf046e8095c14ba023f072581fac1871001f875a835340e16070d00008210c01720005051880c340a16076303ae80a740546018d043d8121414660279013d821dc118a032d05c480d9c070600d304b1820fa000b0c73033f837ac0e16070d00008210c18ea0d4d036781e440f1e0005000f8223400460677005c8085c063204f3001782224094204a50254813040eb200e304488222c11560711023781e040dbe0b47026e80c8c0132012900da8017e04d601468017c3ad400460d4d038581c3400020843033b802e4003e088d018c8085c0a16079103c7813cc000a0c73033f837ac18ea06cf03c981b241d7e06eb001782164199a01c900d7806fc107a0a270448821ec095e045104278222c10f20085015d809cc04ca02a300fc801341d8e09610519814cc01420b0d00828021c1aae0885002f81f2a01430d4d038581c34108600b903678353c1c4608c48043c1c340e160a3306a6822340cee0319008283a4c10e90085838581c34111a0d4d046e81f9c04ad002f83c88008c0002078f000f81c2c0e1a088d0421819dc042e04f306a680c64017200050639819fc1bd60c75075a81284094a00e302688134c06ae08910445822ac0e2201ad01314008e0e16070d000f82234000a0d4d00008210c0d9e0023075f81bac063e00a10017802140942049d025281304099600870445822ac1c3e01c10089809a411ba025700a8833a40482024305198163c1ada0a25041f82544014501c1838581c341122047306a682234063e06c9042181b3c0f22078f0702815a409e2071100a080704015e0ec080e0c38141a9a070b038682234063e06eb0364820040382029f043d809cc146601bd80d282f1a0283047303ac8353411360623032582422010b0d4d038581c34003e088d001180c7c0dd60ebf0364800140002084303678021403ee020300ff809cc1c0a014100e0802bc037901c1838581c34111a0d4d018f81bac04ae06c9043b8065c034208c1048e828ca03430d4d038681c2c149a010900e0820fa032f0d4d03b081d740e1a070b03d58320410d6016b85b88391a028300050011835340e16070d00008210c0d9e0ebf03648007c111a031f03758021403ee0203070280284174e0219041e811dc0282016b0053820fc16fa053b02c4815a202d700050011835340e16070d00008210c0d9e0e0500508007c111a031f0364838040ad2059302c882fbc16fa0b83006e83a14021d0141800281c340e16001f04468000410860219041e811dc174e0141043d8008c1a9a06cf075f81b24063e06eb0042807dc04060e0500fe80284015e0ec107008226c15fe0891047e805aa028300050011835340e16070d00008210c0d9e0ebf03648007c111a031f03758021403ee02030702809cc03fe00a1023582004015e0ec107008226c1c460e6b010c829440ace01410519814b4049e0cf9049c402161a9a070b03868007c111a0023018f81b24000a0001042181b3c199a00850445812bc112201ad00d2806c410f6080100578065c03420269013283814037b0e23044d83b020343070b03868000410860d4d000282004015e0a270256800bc003e088d001180c7c0d9206cf00a08067402260e05076081d5c123a0345051980cac1aa5019d838581c3410860d4d0057831cc0cfe0deb063a81b3c0cde066d0335819a410320e0d04f98201418950197800281c340e16002300428222c095e089100d2821ec100201ad041e806c4199a00a106a68007c111a031f037583afc0d920001042181e4c0f1e0ba705e7805ac040601f906eb8258419f2054502c5828cc0a4e057f02c1805de06b2088480b5c1c2c0e1a0001042183534015e002f00508007c111a0023018f81b24000a06cf0702838040ad20ec1029d8226c0eae08b3048d4021601420d4d038581c34003e088d001180c7c0dd60ebf0364800140002084303678021411220c110053805dc02d6087b00de8062c107a01f90101838141c020df705d3822d202d7070b038680214112201770002833341a9a001f04468008c063e06eb00008210c1002016b00a08086411b90177838581c340002084306a680014182200a700508007c111a0023018f81bac1d7e06c90367809a404e6026507028380403f208b500c5839ac17ad0085800283334005e00a106a681c2c0e1a001f04468008c063e06c900008210c0d9e01ad00d2806c4107a0a27043d82004015e016b00a0809a41c0a0e0107608226c0eae0085048d80d14129603710480822ca02d7070b03868000410860d4d005780014199a00a1000f822340046031f037583afc0d9206cf06aa8090c19d2024100ba8164c1ada0107041f8044c04060e2306eb807e20283002f0050835340e16070d000f822340046031f037580014000208430367819bc0cd6076103ae8237404b60ba705e783a8410f20a330114808ac0b3e09290293821ac1c8e058b01e380ef4112605828017c35340e16070d000f822340046031f037583afc000a0001042181b3c18e6067f06f581d440e9604b10254812cc0e9e0c0104488222c11560ce9001783334035a01a500d8820f4144e087b048d8294c1c0a08790089809a41bb2025b039381ccc0fd1002f86a68029c0e16070d044680c7c0dd606c90639819fc1bd60c750367800bc03ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d83c8800040f1e04f3038581c34111a0005051883534061a0843005c81b3c1d6a0ae504458127c0ef60891002e80a7415ea0ccd00d4820f4144e040105a1821e40dca0c65046e401760e16070d0002828c4111a00010421835340d9e0ae5044583ad40172030d028581e440f1e04f30639819fc1bd60c75015480adc009e004d00438237404ae) (ReplayFast.packedGroup 1 0x99804380ba4156e02eb011b83124033a070502e38042c10ba02cf029982112010f0d4d0072803ac17dd))))
def a8 : List (Nat × Nat) := [(2,0x3fc1be0a3), (15,0x17807c03841be0dd05182640f2068), (17,0x17007803841be0dd05182000d0050), (19,0xf8078037c1ba0a304c81e40d0060), (23,0x2800c0057021810808003f8104070020), (46,0x17007c03c01c20df05182640f2068), (47,0xb881a00b00500248118088008), (66,0x170078028c100068028013c09a030), (67,0x77028c0fe03f), (76,0x5f82f014009404041fc0f807803b81aa0cf06482a014609904001fc0f207603a81c40d006403001780ae04202080e0060022), (160,0x3fc1f20e106b03041700a304f0264110061), (181,0xbc05682a814808604201c40da02c), (187,0x3f41e00ed07503901980bd), (203,0x3e416a0a304c81c40da03d), (208,0x2800ff07c830014609904000f0060020), (222,0x16004001f40c205e02b81540a0020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b06a681b1c108206b70002828c4061a00010421802e418e6067f06f5831d40d9e0eb50337819b40cd60669017980c1c14720805014e8257c107e09f30666806a4144e0819061f402d60e16070d0002828c41a9a00e5075a80004108600b901868142c0d8e0841035b82224004607850778831cc0cfe0deb063a81b3c0cde066d0335819a40ec6075d05dd80ba4199a02f3018380134100a02a3000f827cc031a04dd00cd8206410f605c30519821dc0216027b0196802d2035f070b03868001414620d4d018680004108600b90778831cc0cfe0deb063a83ad40f2a079102518129c035a054304458396c12e202f305e84009e0e1a070b06a681b1c10820889001181e141de200050518816ec15b60027044780394045201af0253808020453070b03868001414620d4d007281b1c108206b1018680004108600b9036783ad4190202cb008980b6405e6006d049a80ba40ca60c9f031e832b40ab607f906548018c006608c08100c1c340e160d4d0363821041112078502dd82b6c0f0e0473035b800141462030d077883ad41c720e3f01ef81afc0e720a330727833d40582049501758200406120e8100e0c09e405a90027838681c2c1a9a06c70420822240046078502dd82b6c0f0e0473035b80004108600b907788001414620c73033f837ac18ea0eb503b081d7c004e01af024f8129c118607170282822441c7e064501af8248c07a60e5502b2820fc151e08d30597406be0e1a070b06a681b1c10820889001181e140b760adb03c381ad40d5a0005051880c341de20eb504458028c035e074b03a78128c184a0d2b0448804a410a101af838681c2c11120ef10011835340d8e084103c2816ec15b607870051838e408e606b70002828c4061a0001042181b3c1d6a04b7071f80f7c182206bf039c828cc1c9e0cf501608125405d6080101798388a035b074f066b4028e0e16070d0002828c41a9a08ed0072806b2004f0787038681c2c1a9a06c704208001414620c8100138230c014608ed00d6c03ac18220cd7025b4028e0e16070d06a681b1c10820c8100138230c11160787035a81ab4000a0a31018680004108600b90639819fc1bd60c75036783ad40cde066d0335819a40146004f0026800d413e606930021821441c9a0c07011d81544124500a383c381c340e160d4d0363821040d6e0005051880004108606cf075a819bc0cd6011301798042c05d203a70669834ac0e360d7704b64009e0e16070d0002828c41a9a030d00008210c017202cb00728190c13490023838581c34000a0a3106a680c3411120ef100008210c0d9e0eb5044680174093e04a7024d81dec1122002700518008c0d6206b500c28223c0e2e019d00d6806bc189608150429406be1a9a070b0386800141462030d00ce819c419020eb500008210c0d9e088d00c28223c112200b90639819fc1bd60c750337819b40cd6066903b4806bc009e004d0706800d410ee09f301d081a4c0d1e029f00c9828cc056e0bd880d7c1c2c0e1a088d0002828c41a9a030d00008210c017206cf008980994021608dd011f8021a035b0d4d0338832040e16070d0446800141462030d00008210c01720c73033f837ac18ea06cf00d4806d410f6083d04008265c0066006d05678338c00c60a330392823fa033b070b0386835341d6a0001042181b3c000a0a31044680614111e005d007181d9401d60c4b042940616047a00e504294038e0e1a070b00718223a004700a3001381c2c0e1a088907788001414620d4d018680174093e089100008210c017206cf0011820cc0352087b0400806741362010704d380612033b070d0385806a410f6080100da820f405220889023981dec111a0d4d02df82f2418aa0653062481fbc1466025f00ccc031c13210023805181c2c0e1a088d0002828c41a9a030d00008210c01720eb500118066414660bd9048a80aec19e50199838681c2c111200270051811cc0eb20ef10002828c41a9a030d002e81dec00020843005c83ad418ae0857046080aec1552087a8011c028c004e070d0385822241de20005051883534061a005d03bd8126c094e088d00008210c01720c73033f837ac18ea0eb500cc828cc0b660adb0245821e40dca002305bd821dc0742029e80ccc1c2c0e1a0005051883534061a00010421802e40d9e0eb505ec80abc1362010704bc80616111e00eb04358038e0eca0cec8051c009c0e16070d044483bc4000a0a3106a680c3400ba049f04488223400020843005c831cc0cfe0deb063a83ad4108206c700dc80284054a028700518044c00a6002906bd821dc1d2a00e305c44028e004e0eb506a681c2c0e1a00010421802e4000a0a310186822241de2005d024f82244108201b9005080a94050e06c703bd8126c094e088d0639819fc1bd60c750367819bc0cda066b03348013c009a00a3001580444033201930349827cc158a0035043b821ac01c6029f046f828cc01a6014781df8041201c7070b03868001414620d4d00008210c0d9e038501cc82c84107d00a386a681c340e160841036382244108606cf0639819fc1bd6066f0336819ac0cd2068f000e827cc107e0ac5043b80e14112e089f046f8152c0aa60e548050c35340e1a070b042081b1c18e6067f06f58210c18ea06cf0337819b40cd6066900504009e0e16070d044483bc4000a0a3106a680c3400ba049f044880004108600b90639819fc1bd60c750367819bc0cda066b03348009c108206c70537806e4014302a70154800a40056004f0026802660d0e0e68802ec1c2c0e1a088d0002828c41a9a0001042181b3c1d6a079303c88222c14be06df011d8021c10a50027838581c34111a0005051883534061a0889077883ad40f260791002e80c14004e088b052f808ec010e03948013c1c340e160d4d00008210c01720005051880c341d6a0889002e80aec053a02a300c6821ec18e6067f06f5831d40d9e0265002681bec199a0305001381d640a16079103c7813cc111a0ef1033981a04093e077b04488137415ea083d01918107c0131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5051880c340a1606c7042081adc00460785077881b3c01ca00b50126809241116049f024d82244040209ab011480aa4053a02a3000f8333409ba05c302da8042c058e0a328114c35340d8606c5038581c34000a0a310639819fc1bd600010421831d40d9e06730337819b40cd60669034080134100a038904f9828cc0077003b04a0408060e1a) (ReplayFast.packedGroup 1 0x40305b50519829b404f60877019682e2406ce03830069820fc11da0934805ac1c340e1608890013806bc1d6a0d4d00008210c0172))))
def a9 : List (Nat × Nat) := [(17,0x1e00df05181e40d0060), (19,0x7c837c1600a303c81a00c0021), (29,0x7f03e81ec0cc042014809404401e00e0048014005), (46,0x3c01be0ce05182000d005e), (76,0x165012408a043021004e02500b805402400a), (80,0x5e41500a304c01a00b0038), (81,0x1f20f106f836819c0b005182640bc03f), (90,0x6f82c0146079034018005e021), (113,0x1fc0f005f02b414602e), (163,0x2800bd05a82b410004101e00e0060020), (194,0x7f03c010007f03b01c40d005e028010406002f), (204,0x17107e02000fa0740360170082035), (206,0x78037c15a0a304001a00bc050), (214,0xdf058028c13e02e), (215,0x7c03841be0b0051827c0f2068), (224,0x17c07e02000fa07a03c8170078035), (256,0x2f014008083e01e20e106a83001640a4051826410c08404001e40ec0750340104070029), (276,0x9403c41be0da05182780f606803300e005e021)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f305c981a1c107a01b70014406be0e16070d041f8301c0b7607850002828c40ec6075f069582fbc1116023d024f8129c124607b5044f8153c06e5018d838581c340cea001f053d822240002084306a68028c108206c7005b81c340e16084103b181d7c1a9a08ed041f80014146200eb033a829ec01ca088f03b5806b4113e037d01b98209c070a08770337819b4197e09f1033c82fd413d2067b04e08270c102a0719004381414180e00db0778831cc0cfe0deb00008210c18ea0eb503398008c022202fb01778026414660e71016082ad4138a067d04df82294016b000300164028e0e16070d0002828c41a9a00e5044781dac010e05050444816ec0f0a0ef100514026618e6067f06f581c2c0e1a0843063a835340d9e011300268013c02e6088b041f819d414f6066f0336819ac0cd2019b05f3827cc132e0aa3043b81b6c0a520385041e8227c08ee0b4e8011c1c2c0e1a000505188353401ca088f03b5823b4107e0001042181b3c020a0d89012a80e7c10ee0d8105194007e0e1a070b04448001414620d4d00008210c0d9e0eb5005c80c3400460785000f8009c0132050b005a8041c1b12025504768205406a208770519820fc0e3a038300c682104014201c705dc81022016b070d0385822241a9a00010421802e4000a0a3101868008c003e0027004c806bc1d6a050b005a81e141de206cf03b181d840eb605c301508043c073e01df018380a740546018d05dc8024414660bab026e80f9c019a07870415838fa03bf039f0639819fc1bd6070b03868000410860c7506a681b3c009a004f0002828c41d6a066f0336819ac0cd202e900ef8301c1cc2019b0165827cc111e0bef002180a96079e083e8150c1c2c0e1a00050518831cc0cfe0deb00008210c18ea0eb506a6823b4102a0351041f81c6407d2037f062782ec203bf070b03868001414620eb506a683a04073e00f5043b83304174a02e9042080f9c180e0c8705f7402661a9a070b038680004108600b90002828c4061a0023000f8009c11120ef1036783ad40b7601df051980264055e0307012a809ac021e02e9074080e7c193e028782b28090a04ab070b03868001414620d4d00008210c0d9e01070082825e4102a039f05c04077e1a9a070b038680004108600b90639819fc1bd60c750367802d4009a0005051880c340046001f0013822241de20eb50337819b40cd6066900cd8077c13e6071d03ad82014193a007c804cc008c0e1a070b0444816ec1a9a00010421802e418e6067f06f5831d40d9e00b500268013c000a0a3101868007c004e078503b181d7414660099012a809ac021e0e8101cf824ac019a0877043c820940732095506df82b6c196a026f83c38125204d7070d0385822240b76078507788001414620d4d04768039401d6083f0461806b40716089f0051c2b6c0f0e00a2812ac007c0002070b03868210c1a9a06cf0639819fc1bd60c75005c802d4009e004d004c800141462030d00118009c04aa010504bc80e7c10190099838581c34000a0a3106a680c3400020843005c831cc0cfe0deb063a83ad40cde066d0335819a40222083305ec82104005200990015409560046070d0385822240b7600b506a680004108600b90002828c4061a001f001381e141de20c73033f837ac18ea06cf075a81c64102a007d00838301c0fb6083303f28248c17b20a3902b2815441cb101df86a681c2c0e1a00010421802e418e6067f06f5831d40d9e00b50026800141462030d00118007c004e0889077883ad40cde066d0335819a4033609f304028077c17ce07b9038c81f94180e007c80efc1c2c0e1a00010421835340d9e0c73033f837ac18ea00b9005a8013c0cda066b0334819bc0046004d00cd827cc0086083f0002828c4061a001f001382014035a068f0349822240b760785077883ad40eba0997043b823040a520385054d8237c0f66029f044a80414093201df00cf8064c112100b586a681c2c0e1a00010421802e4000a0a3101868008c003e0027036783ad4022602a9005a83624020e0105043b823b4102a039f041f81c740e32080d04bc828cc031a038503d9406360e1a070b044481e14053a02a305dc80634081100b5838581c3400460d4d00008210c01720005051880c34003e0027005a8230c111601ad0447805bc055202f30089822240f0a0c73033f837ac18ea06cf075a819bc0cd6075b02e180954053a02a305dc8063409ba087b056a82984179a087906948098e0db2089c812ac1c2c0e1a08c30445806b40f0a0005051883534061a00010421802e41de206cf03b181d7c04aa010f0476803ac107e0d2b069480e2c06ee0caf044f81544112208ab002480c8a04ab070b03868223c000a0a31075a8353401ea0cd105ca402d6055202f300898007c0046070b03868001414620d4d018680004108600b9044483bc40d9e0eb50072826c41356010f01748170c193e0e8101cf8093410ee088b024f82244016a0a33016380a8c0732024382ad8237a016b070d0385822241182029d05dc83152004f070b0386800141462000106a681dd40ed607710447819c41362011301654007e0046070b03868001414620d4d018680004108600b9036781b1c1082002703ba81dac0ee2088f0338803940596011301548042c1902001e8013c008c0e16070d0002828c41a9a030d00008210c017208890778831cc0cfe0deb063a81b3c004e01af005a8223c1186088b000f80aa40566004f002680954060e02430519409560e16070d0445835340d8e0841035a81adc11120785077880014146200010421831cc0cfe0deb0337819b40cd6066903c881e3c0b6a019b04f98010c1546083f0603834ac047603d3040d82914148604ee8121c1c2c0e1a0005051883ad4048602eb016080b0c1c9d0243838581c34000a0a31075a8353401d600db0695808ae1c9e0201816080bba003f0eb506a681c2c0e1a00010421802e4000a0a3101868142c0d8e0841035b822240046078503b181d74053a02a3000f83334031a04dd043d8170c0401) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c7005b8009c020e0111008980bec009e02e9060380ab41116024d011d81fcc111e07cd05c981c74107a0c6b036d835ac1dbe09f3023a8071409ba087b002181c340e16083f00d781d3c101d02ad860381c2c0e1a0001042183534108200b70639819fc1bd60c750367801340d8e05bb0002828c40cde066d0335819a4093e08c3044882014047a) (ReplayFast.packedGroup 1 0x35f00050518831cc0cfe0deb00008210c18ea0d4d036783ad40cde066d0335819a41082))))
def a10 : List (Nat × Nat) := [(15,0xdf05181e40d0060), (17,0x2800f9078837c1800a304000fc070020), (19,0x78837c1620a304001a0070020), (76,0xa083f41e20e106702f81500a304f02300f006e0340178070036), (81,0x3e41e20df05182640c003f), (90,0x11804c00e006a02000e806402c008), (198,0x78837c1800a304001a00c003f), (215,0x8003e41e20e106f83401800a304c021810808003401800bc03e), (239,0x17e09403e01e20df060828c10006802f00f807a038), (256,0x17e07f02000fe07d03b01b80bc05b), (277,0xbf03f814609e04001fc0fa0760370178074021), (289,0x3e41d20bc05c028c0f2034), (298,0x2800f106f83001600a304001f4070020), (305,0x94813c09a0300100038018008), (309,0x7c83c41be0c1058028c0c003f), (311,0x3f01be0dd06a033013805c), (323,0x1f20e905e028c0f2034), (336,0x2500f8078837c1820b005181a007e038), (338,0x1820bf0578218108036)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38b01cf80daa027302f3038681c2c1112013703c2806340cea001f053d8003c0b7e00050518831cc0cfe0deb00008210c18ea0d4d0337819ac17920787009c820f40db606e10445821e411860e39051c80b2c107e00af05d7824c410ed0139800781c340e160889009b81e140cea001f053d816fc1792078700c680674060202f3017d809ac1de200050518831cc0cfe0deb00008210c18ea0eb506a681d8c0ebe04e505c981484059a049f046180aec11220a39009e804e40dc2083f00c9821e407160baf030f80f9406f102cd83c381ad40e16070d033a829ec000a0d4d00008210c0d9e088b025b81b641a360879041f8105c173902bb838581c340cea0a7b0272822240f0a05bf05e481d6c18e6067f06f58210c18ea0d4d04618232c14720411041f820740716042d05a74067605ee02f5038681c2c1112078502df800140002084306a681b7c0dca06e90445821e4107a08c3071c811b40c82063b05e482a1419de0a32809bc0634001e070b0386819d4003e0a7b044483bc4000a0a3106a680004108606cf075a8223400ba0d1103bd81ea410a60137037281ba414660879041e811b41509018d800781c2c0e1a0675000f829ec11120ef10002828c41a9a0001042181b3c1d6a073303ba81dbc0ed2088d03388223c01ca0185011e81ba405d2083d0182811b4157a025e8007c1c2c0e1a0675000f829ec11120ef10002828c418e6067f06f58000410860c7506a681b3c1d6a0673033481a040ec2000f044680174093e04a7024d8224401ee018d015a808f4046e023906258223c033a0765013a819c4146600cd0113824d402260115013480bec009a0a7d0175800dc0d6602bd01618286c056f0057003240ad610a602b3817480ac60d6a0ed0813ac31cc0cfe0deb063a835340d9e076303ae81c340e160877014f808a40a52002501d0820fc06ce0841000e83a540d8e022b84b7800b2033b0c73033f837ac0e16070d00008210c18ea0d4d03678383402260107008581ad4018a019d04354063600ba070b03868001414620c73033f837ac00020843063a835340d9e00df0072803ac010e083f04478038c19da05070338806341466022907068031402260265008281ad411b90229838681c2c10ee0385014f40636000a070b0386828c41a9a00e500758038c0ce2005d04478021c0a0e00db044680004108606cf075a8089c04be02690182808ac12f100f7877880174093604a7038581c34111a0005051883534000208430367819bc0cda0cbf04f8831cc0cfe06750339802dc015e00bb0420821dc1002029f03ac811cc10f60a3300c68319c01ca00eb006d8021c01e600f704478038c19da0507033881cac044e0345012f80ca4065e02e1053382ad4138a067d04df822940d32022380f882122031b070d03858000410860d4d005783bc400ba049b0253802ec053e0a33005b8210408e607590053820fc10ee088d0002828c40d9e0eb50337819ac026e072b01a280ca4150e01af00c680ba2035f070d0385808fc047a088f01e982fba031b0305017d81c2c0e1a088d06a68097c15d201970084404de00ba070b038682234000a0a3106a680004108606cf075a823bc008202e901828097a0083023d06254003e0e16070d033a8007c14f6088907788001414620d4d00008210c0d9e0eb503c2816ec031a01af03ac811cc15b607870114802dc015e00a7005d820041822000f009b807b402120159014f8389c00820a33035f80bac05820e4e80acc1c2c0e1a0001042183534014e083f005d81d8c0ebe074b003dc1d3c06f10041817b80c240d5a070b03868224410f607870444816ec0f0a0ef10002828c41a9a0001042181b3c0ce60669034080a7c1c4e04b7051981afc0e7208c3067a8393c092a02c100bc8299c15220e39050881fe4196e06f901188088c04ea040d0656814140852007b00ac8010414390137838581c3411220675053d8200410f60877044481e140b760adb03c3811cc0eb20ef10002828c41a9a0001042181b3c1d6a072b03b881efc0ce2074b051783204053e0e270084828cc0d7e0e4f0160805e405d60309018082a44032201950297804dc169e083c8007c1c340e160877033a8007c14f6088903c2816ec15b60787023981d641de20005051883ad41a9a066f0336832fc13e20c73033f819cc05f60c85017580ba4001e072b03b881efc068a067103a581d24065e0c81014f8389c146606bf0160833d41c9e0ab504e2819f4137e02ad04524003e0e16070d0448819d4003e0a7b0400821ec1112078502dd82b6c0f0e047303ac83bc4000a01ed00078230c035a04b68007c301c190a02db00a981c340e16087703c3819d4003e0a7b0444816ec0f0a00050518831cc0cfe0deb00008210c18ea06730336819a40d02024d011e80924195a088b05c981fe4094e083d014f8389c034e0a33053381afc0e72095d067a80b441c9e08790297809fc1c720b8904a08003c055b0699042d408a60e16070d033a8007c14f6088903c2816ec035e0adb03c3806341de200050518800041d6a0d4d0156807b4045209a28156c35340e1a070b03b581dc4111e067101658320413490229860380ac40e16070d033a8007c14f6088903c2816ec035e0adb03c3806341de200050518831cc0cfe0deb00008210c18ea0d4d036783ad403da0935008980bec009e02ad017581c04049a022902538222a03db0d4d038681c2c1d02039f0640821dc10020e61071c8209410f604950519807b410f102b180d7806340e16070d033a8007c14f6088902dd83bc4000a0a310639819fc1bd600010421831d41a9a06cf075a819bc0cda066b03348009c020e0113017d8013c05d20c070156820140596023d003c827cc1c720b9306b58119410f102ad8639819fc1bd6070b03868000410860c7506a681b3c009a0675000f829ec1112078502dd82b6c0f0e04730778800140cde066d0335819a40fca0bef0461806b4096e0e550608838f4101901af80c681c2c0e1a0675000f829ec111205bb03c283bc4035d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37050980b42027b070b03868224418e6067f06f58210c18ea0d4d023a811cc0ac6054d04208225c016e0971009cc014c1475000b835a80634001e070b0386819d4003e0a7b009b809ac11120c73033f837ac00020843063a835340d9e076303ae80bec05e201390227811d408e6046304488210410f60a3b005b800a41492083f00878002c10ee) (ReplayFast.packedGroup 1 0xcec2f2415aa048d0247821ec14b6067b04e080486138609c704f08272c13a209db04f5809fc0242))))
def a11 : List (Nat × Nat) := [(5,0xbf837c14609e04001a00c0051), (7,0x1be0c005182000d0060), (32,0x19e0b005181fc0e206f), (61,0x6f82e016e0b2053027c12c036), (123,0xf907803841be0c005182000d0039), (144,0xe2c5f907e03901b40c204001f40d806802e01680aa04902100f005a029), (155,0x1e00df05182000d0060), (156,0x9482600b005702080dc032008), (158,0xf907483841b20d6054028c0d002f), (172,0x6f828c13e039), (198,0x1be0b105182000d0060), (206,0x38b164c2000fc07203841b40d806803341840c1051828013c08604202000fa06c03401800b404902100f005a029), (215,0x1760b705181fc0e206f), (246,0x7c83c41ba0da058028c13203d), (273,0x17104e01f40aa03c010007402800c), (276,0x3f41f20da05b828c13c034), (277,0x60026010004101f00e006002000c8058028008), (314,0x7e83e41b40c0051827810005701f00e0068029), (342,0xa082700b803c016808003a014), (344,0xbf830010005102080f8070030), (345,0x7f030010007f03b01b80bc05102080f8070030), (346,0x1fc0f006002000fe07603881b80d005e02080f8070030), (347,0x25812a05602a80d806a01e00e806002e016808801800a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb89002680e1403360d09041f4010e026e070d03858040c10ee00ff04448001414620d4d000580c3c111a07850185828cc01de0675000f829ec0b820c73033f837ac00020843063a81b3c0cde066d0335819a415b608410363802dc009e004d00cd827cc007e068f0021806b4107e022901c281e3411d20dbb074a825a402190137838681c2c000a0a3106a68002c06160a33033a8007c14f60103043b814a401fe08890187822340f0a00ef02e0831cc0cfe0deb00008210c18ea06cf0337819b40cd6066903b181d740226005300b78003c108206c7005b80434073e07ad045180d9c0052002d01c28398c08ea083f026e800640ea60c5f04f9835ac1139000f838681c2c000a0a3106a68002c06160a33033a8007c14f60877029482224061e088d03c28170408e60adb01d081e1c11be029f042f815e4035a083d06568003a020700ff038681c2c111200050518835340016030f044681e1406160a330077819d4003e0a7b02e0831cc0cfe0deb00008210c18ea06cf0337819b40cd6066900578040c13e60d6b040c8066c02260e5f035b81b1c10820473056d8200c0916087b043c80486024a0e328081c1c2c0e1a00050518835340016030f044683a04000208430057803fc111207850185828cc01de0675000f829ec0b8206cf00818222c094e049b046180f7c024200330089801b401060e5f0358804bc12ee0cad055f404be0ff20cba8081c03fc0e1a070b04448001414620d4d000580c3c111a07850185828cc01de0675000f829ec0b820ef10639819fc1bd600010421831d4020606b7035a81b1c10820473056d81e1c0242016f0097838dc084601330272822ac181201668090c1c2c0e1a0001042183534015e0c73033f837ac18ea06cf04028265c035a03de8081c1c2c0e1a0001042183534015e00050518831cc0cfe0deb063a81b3c1cbe011304cb838e417ce0879034f804060db209b8807fc1c340e1608890002828c41a9a000b0187822340f0a030b0519819d4003e0a7b02e083bc418e6067f06f58000410860c750367819bc0cda066b0334803fc02060775046081ee40576003300b7801b4197a052504378301c107a012104618222c0db60101044e8059c1ad6012b04f9404060e1a070b00008210c0cea001f053d8001414620d4d000580c2c146608c1018782234111205c103ba81e140d9e00ff015d801b40f720033065e821bc024208c305158222c025e084102908040c115201010077831cc0cfe0deb063a819bc0cda066b033481a8c1a5209f301f382b141cda08908090c1c340e1600050518835340016030f044681dd406160a33044481e140cea001f053d80004108606cf007f80aec00da08c103dc800cc197a086f041e817040a4a0c0702908020c0eb608a90080803bc18e6067f06f5831d40cde066d0335819a40242049f04bb804f4157e0a8d05428200c13e606a9043c821ec023e0e328090c1c340e1600050518835340016030f044681dd406160a33044481e140cea001f053d80004108606cf007f80aec00da08c103dc800cc197a086f041e817040a4a0c07008181d6c18e6067f06f5831d40f2607910445828ac0a1206a5009781b6c06b6089d0192822e2001f0ef1038681c2c094604a706a5806b20017070b0386819d4003e0a7b044483bc4000a0a310639819fc1bd600010421831d41d6a0d4d03b181d7c001e018d009b809ac0016074b03a78129c035a088b012680ba405e60a39041f80e2c06f1000b80c68003c0e16070d033a8007c14f6013701358222418e6067f06f58000410860c7506a681b3c00160121023a811cc08da08410363802dc1dbe010f074080e7c034d012180c68003c0e16070d033a8007c14f601370135822240f0a05bf03ad83bc4000a0a310639819fc1bd600010421831d41d6a0d4d0337819ac17920787009080ba405e602bb05d580b3410ee0399049880fd41c4e03cb01e6838a2059b0bc9038681c2c1112075b0639819fc1bd60843063a835340d9e076303b0802bc1c460997041f821ac1c7e03b701e5820aa05770c73033f837ac0e16070d0421831d41a9a08c1051f81ee20243070b0386819d4003e0a7b000780634026e088903c2816fc1792078700f78001414620c73033f837ac00020843063a835340d9e0c07068881494024208c103dc802bc006609970036832f202430137038581c34000a0a3100c68003c1a220675000f829ec111205bf03c28301c0a4a07f905e481e1c03de026b077883ad414660cf5009080bac04ff0309016940486026e070b0386800141462000f033a8007c14f6088902df8327c031a078505e481e1c03de026b03ad831cc0cfe0deb00008210c18ea0d4d036780484058202c3024f8393c1116024d06958223c07ce03cd01e78389c107e00af0736407be0e1a070b074080e7c03da01a7843b8230407320e7a8090c0634026e070d0385822241de2000f03c2819d4003e0a7b02df82f240f0e0005025b8230c14620d110603814940ff2026b03ad831cc0cfe0deb00008210c18ea0d4d036781e4c0f1e076303b08048410f60ccf056a8395c14660bab027d81afc058203b70727820ac0796083f0053825c4033b01130087404860e16070d0002828c4031a0137044483bc4001e0785033a8007c14f605bf05e481e1c096e08c301228092411220d110603814940ff20b93041e8002c0eb60c73033f837ac00020843063a81e4c0f1e01a70090821e4023a01ef048581a7c1782069d027d82ec4076e0e3e8090c1fe40f0e070b038680014146200010421819bc0cda0cbf04f8819d40ce6079503c981e440f1e0e39027a81234091e0a33052d80af40582067b04f78270413da01208005c0634001e070b0386819d4003e0a7b009b809ac1112078502df81d6c1de2000505188000410860eb506a6819bc0cda0cbf04f8819cc0f2a079303c881e3c001602eb017481c0c180e0d11064f82e4c0a4a083d03fc81b6c0fa206e10445821e4093e08c3071c813d404920a33006680af4058209ef04f6804f40339) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84303ae802dc014e00bb00ac82104107e08df03ac811cc153608948021c1c340e1600050518835340016030b051980c3c111a0675000f829ec111200010081821dc0a520137002181e1c090a013d01d08237c053e03c300d68056405960670809ec1c340e1608770294831cc0cfe0deb0421831d41a9a06cf0337819b40cd60669042083414016e) (ReplayFast.packedGroup 0 0x207))))
def a12 : List (Nat × Nat) := [(5,0xdf05182000d0060), (7,0xa7037c1600a304c81a00c0034), (33,0x1be0b005181a00c000e), (127,0xdf060828c0d0060), (128,0xa0813c09a0300100038018008), (129,0x8003f41f20f4070837c1a00b5054028c10c0840300104072034), (144,0x129042015409a0350120030010005), (151,0x2580fd07883b414603c01800b404800c), (206,0x94820008203e01e00e0060020), (247,0x7c83c41ba0da06082c014603d), (319,0xbf83f010007d03d01b00b803c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2548007c1c2c0e1a0001042182224001600530007819dc042e021d0446820f40b6a0137004181d6414850083800581c2c0e1a000104218003c0cee0217010e804dc000a0a3106a680c340172087704448014c12420c73033f837ac18ea066f0336819ac0cd208410041828b40a62087b00a18071c089e0bb7044880a9c034f002b00c6c00a40036000704f94020e1a9a070b0386800041086000f033b802e4001602170002828c4061a021d041e804dc059e08890446816d400a60921004181cbc0e5604dd0202811840319008386a681c2c0e1a000104218003c0cee00b900058085c000a0a31018680aec111a08890029816d411d6087902be8020c043a083d009b80b3c12420ef1036783ad412460c070172801f40eb60bc9039a811c4034d02e5838681c2c107a000104218222400160053049081c740e360427026e81014089e08aa8167c0aec0e1a070b0444822340b6a000104218002c00a609210778800141a9a06cf075a8207407f60ccf05e480b360e3a072f064d801f20577070d038582224111a05b500008210c0016092107788001414620eb506a68349c09ea077503b582b44111e0c0700d5c039412ce09b080d3c1c340e16084104448002c000208430007819dc042e088d02da8001414620d4d0186802e410ee0053049083bc418e6067f06f5831d40d9e0eb503b181d740e36072b040a8248c180e007d017480f0405e20e9901b3406360e1a070b0444800041086000b04908014c001e0677010b80874026e014302278210410f601c704468001414620d4d0186802e410ee0c73033f837ac18ea06cf03b181d74115604a7024d8107c004a0087059e80d9c0eea0e950083805360222002880a1c1c340e1608890446816d4107a04dd039481cbc08020d27040e404de0e1a070b0444822340b6a083d043b800041086000b0029824840ec6075d02618122c090a081d020081cac0e2205210682815dc1a91000f838681c2c10ee000b04448001414620c73033f837ac00020843063a835340d9e076303ae816cc1182052900078130c0916049102428207410f60137042083414016e0b8901b380e141d2603bb041f8399401be010d008882244027b01ab051d404de1242070d038580e840ace021706368223402070e35041e4003e0e1a070b043b814a4111205b300008210c00160053056d8003c089e04750231811b41122083d010c822340206076b0447804b4070a08e9046f80f1418b9012d838581c340002084306a682104016e00050518831cc0cfe0deb063a83ad4107e0a3b008dc0074013f009f052c4040e0e16070d000580004108608890029816cc15b6000f0236820f40432088d0639819fc1bd60c7501928113c112204cf043b814a412420ef106a681b3c1a4e09230581821e4180e057d03708020c0e6a06a70213826dc01ff004904454020e0e1a070b043b819ac0ec6075d058b80c9c0e8a03668029c1c340e16078503c08309c1119000f838581c340002084306a682104016e08c10444816cc1de20005051881b3c1d6a04dd038e81cbc001e088d01878010e0fb6007c8007c1c340e16087704608000410860d4d0420802dc111205b3026e81cbc0ea607550002828c40e3a0815000781c8c17e2000b049083bc41d6a0043008880bec00a60083055d8301c04a6081a8041c046c022a075503a981cbc0e3a05b3038681c2c10ee0c73033f837ac00020843063a835340d9e066f0336819ac0cd2008304a88293c0ff204f7027a82a1c1bca08790445827cc0afa06d9022b826e20107070b03868000410860d4d005b821dc0a520005051881b3c1d6a0c73033f837ac0cde066d0335819a40f1a086103a1808a40f7a0b4505a4820fc14b207f9000c83a5a00a7070b03868000410860d4d0420802dc0a520c73033f837ac18ea06cf0337819b40cd6066903d581ecc0f5a00cd02bf80e14005a0861041f800640f7a003d04f98066c00a10043838681c2c111205b3026e81cbc0e460bf106a6800141462071d040a81d540ea6052900008210c001609210778831cc0cfe0deb063a81b3c1d6a066f033581e540f220107008682614052a030f03d9836ec0ade0b53049180e140f1a086102a0821e4180e074303de8127c0afa0573044580b9c003f06a5036c827fa001f070d0385822240b66000104218002c12420ef10002828c41a9a06cf075a819bc0cd6011301798041c021a09850187836ec111a092303c68301c0e86057301734002e0e1a070b04448001414620c73033f837ac00020843063a835340d9e067503b181d74003e0a7b00058170401de030f01858223414660785007f8003c0e5e072503b582f9c111e0043043b8040c0a5202cb00898014c010606c7008680e7c190207ad01b3800a41cc60475026e4020e0e1a070b0021821dc001e072b039782224000a0a3106a68002c061e088d03c280c2c14660675000f829ec0b820841023982b6c0742078701a381d2c053d0043838581c34000a0a3106a68002c061e088d000781dac111e030b051981c9417ce072f007f822240f0a00ef033a8007c14f605c10639819fc1bd600010421831d40d9e066f0336819ac0cd200af0740838340066011300368020c029a0e5f035881ad40d8e012f0420811cc15b608030245821ec10f2012104f982afc180e024d05688222c09ca049f041e82244025a011d00a14003e01fe070d03858001414620d4d000580c2c1466030f0446803bc000208430367831cc0cfe0deb0337819b40cd60669002181ab408ae09f30007802bc1cbe0113040c4003e0e16070d00008210c000a0a3106a68002c061e088d0185828cc0cda066b0334819bc18e6067f06f58010c08ae09f300cd81ab401fe00ef033a8007c14f6088902e0831d40d9e076303ae821dc0a52010300268044c00a6016f00868003c073e084101b381eb41cc600290016836ec08ea002107398224410c2049f06948222a0207070d03858001414620d4d000580c2c14660675000f829ec10ee0529044480c3c111a078502e0800040205) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef10002828c41d6a066f033581e540f2208df05c4815ac0e8e044702a0822ac083e0a8700438050e035e02e8809bc1c2c0e1a00050518835340616087707788000410860eb502dd8170c0cee00b900418067c055e08330644809dc145a087b019682e24087203830220820fc112208ab05a6832320107070b03868001414620d4d0185825e41aca) (ReplayFast.packedGroup 1 0x59f02e901758093c128202bb8068807c603e202d0812ac1c2c0e1a067500058000410860217053d824841112))))
def a13 : List (Nat × Nat) := [(5,0x6f828c0d0060), (7,0x1fa0df0518180068020), (15,0xbf813c09a0300178080018008), (33,0xfe06002c014608e04001fc0ec07102f00e0060020), (41,0xe1068828c0d2029), (65,0xa003c41be0c005181f4070020), (79,0x11905b01fc0ec03801b80bc052016), (127,0x14e067021810806e02f015c09200e), (129,0x7c83c41b00c404c8218108048), (141,0x2320b603f81d80ae03801b80bc052019), (150,0x37c16c0a304c01600ae02f), (155,0x2020f1070837c1b80d8064831c14609904401f4068020), (158,0x8c02600ae05502080dc032008), (161,0x5f81fc0bb05b828c10007f03b01c40bc03e), (166,0xa082600b00380100064028008), (198,0x59408c026012408a04302100b005702a80e004001900b8048014008), (211,0x2ca0460130092045021810805802b815407002000c8048014008), (213,0x3f818008003f81d80dc05e02080e005e020), (248,0x17c07e02000fa074036015407801d), (298,0x5f81e80df06c031c1700a304001c40c0034), (349,0x17c07e02000fa074036015408201d), (358,0x4001fc0f107403401800a305082000ec07002f00e0060020), (359,0x2fc17c07f03f010007f03e81d80e807103481980c805e02a810808203e011007802400a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x111017d8321410f602eb05498250203db070b03868000410860d4d0420802dc111a088902dd800141462030b00058014c12420ef1036783ad412460c07015b80ba40f560dbf017d80e6401050097838581c340016000104218010c0432088d0444819d4043a0a7b02dd8003c10ee09210002828c4012e01ed016780c5c0eea0c9f00f740b3e1a9a070d03858037c01d6083f01c28227a03df0787038581c34000a0a3106a6828cc06160889077880004108606cf075a80c5c03de02b680f6c1e1c0e1a070b0444816ec000a0a3106a6828cc0616000104218002c12420ef1036783ad40146031703ba8327c03da02b6804bc1c340e1608890007828cc19ea04c9026181e1c0016000104218010c0432088d033a8087414f605bb0002828c41a9a030b05d5821dc00a60921077883ad4016e00a7005d82104107e0c1107138159c0ad208010051812dc0e72052f024a838e4019a009703958230c1246052105f581fe404ab0cc701744025e0e1a070b042081d8c0ec20347016780d1200870005038581c341462000f05d5828cc10ee0001042182224001600530490835340cea076303b0820f4012e0043026381e1c09920255005c802dc014e00bb00ac829ec0ace0841048d820fc1c4e0569051382024059f036f01b0820aa04ab070d038582224001e0a33041e8025c008604c903c3821dc0002084300058014c124200050518819bc0cd6031f012a80b3c144e032301cb80d1c191e0401017881124145e081d049882ebc0679031f838681c2c1466083d004b8001414620d4d0185800041086088900058014c12420ef1036783ad4063e074d025380bc4111604030395806b4049a007c818fc0c7c0f0e070d0385828cc107a00970002828c41a9a030b00008210c1112000b0029824841de20c73033f837ac18ea076303af80c5c01be00e50075820fc111e089f01c2819dc042e088d059f8020c0ed604b7040a839bc0e360aaf01b940c7e0f0e070b0386800041086088900058014c12420ef10002828c41a9a0323017880c5c01be02cd018dc0e0c107d0317838681c2c11120a33067a81e1c000a0a3106a680c2c00160ef100008210c0d9e0eb50337819b4197e09f1033c831cc0cfe0675033981e540f26079103c78041c05b602fb064280ba405d609e9037e81c0c057a02c10161819ec13de0ab504e0827b4138a09c3033e8271c1ce209bf04f082294139600d104e88276c13d606f3037a80b42059f070d03858003c1466083d004b8010c0002084304448002c00a60921012a80c8c059e02f182518129c115502cf838681c2c10ee03970444813240f0e04c70002828c41756000104218002c00a60921075a835340cde066b03ca81e440ec607610713824c40e720ba504158189c0ad20899022381502059b070b03868001414620d4d03b181d7c01be00eb0043820fc06f20caf020f829d204ab070d038582224001e0a33041e8025c00860cf5026481e1c098e00050518835340616087700008210c001609210367819d40cde066b03b181d7404aa0217048a829ec0732056704408394c0a5e0d05016880dac05b603eb04988043c01ca01ac812ac1c340e160a33041e8025c000a0a3106a680c2c0002084304448002c00a60921077881b3c1d6a088d03ba8327c12460255015b809ac026d02b7817480bec021d0255838681c2c107a0005051882eac14660001042182224001600530490835340ec60761006a81e9c019a0dbf02018209407ce041f04158399411550137800283ad41a9a070d0385823b41a8a0350804bc1c2c0e1a00050518835340616000104218002c124208890778831cc0cfe0deb063a83ad40ce6066d033481a04099a044f0236811bc08c204710448819dc1082087b005c8085c0426020d058382234055e030701538020c18c20a93064f826b20087070b03868001414620d4d0007828cc0616087700008210c1112000b0029824841de206cf075a804dc108200b7002182234012e0bc9016681372012f070b03868000410860d4d0420802dc000a0a310007828cc061608770005822241de20c73033f837ac18ea06cf075a819bc0cda066b033481d8c0eba05bb02e1819dc01060213010680444022602af017d8321410660c890015800a404ee0a2d041383a5410f60b8901b3810e407620789012a80adc012e001901c040ade0e16070d0002828c41a9a030b075a819cc0cde066d0335819a40d02076303af8396c06e600eb03bb80bac0e8606bd04a040956000a0eb5022181f5a0087070d0385820f4000a0a3106a6828cc0616000104218222400160053049083bc41d6a067503c981e44042e0a7b012a8045404d202fb06428010c0b76020b01748021c0f52050d03958107c0805020b800581c2c0e1a00010421808440416000505188353406160889077881b3c1d6a06730336819a40d0207610127808fc047a023701288021c111e0c2b017581d94057a02c304a0819c4143600d1034c80ada0087070b0386800041086088900058014c1de200050518835340d9e0eb505e4813740e3a072f0021409560e16070d0002828c41a9a0a330185800041086088900058014c0d9e02cf05e4825e4020a0083012a40b3e0e16070d0002828c41a9a0a33018580004108606cf02dd816fc12f20105012ac0b3c0f560e44809bc1c340e16083d0002828c41a9a000f051980c2c10ee000104218222400160053049083bc41d6a06750337819ac0eb20a270191813740802013704468085c14f6080101d0816fc10f6081d012a80b3c016e00a701a380d14107e0c11051780ca4112208ab05438107c07fa01af004380ba405cf03010172c064402fa01928167c1c2c0e1a000505188353406160001042181b3c12f2010504d8821ac17f2092a812ac1c2c0e1a067500058000410860217053d8001414620d4d051980c2c10ee076303af80b6c05f60c85012a814bc0a8e02cf006f83a22059f000b038581c340002084301088082c000a0a3106a6828cc06160889077883ad40ce6066d033481a04059d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1290695807b401be02e9042880bec1a5207750041407b60ec6075f038681c2c107e038501bc4025e0e16070d00058000410860043010c8223411120675010e829ec0b76020f010a8001414620d4d0007828cc06160877002983bc418e6067f06f5831d41d6a06730336819a40d020097056d82104059e00b700f681cbc0eea04dd00418075408c6) (ReplayFast.packedGroup 1 0x7c19d4001e0a3301858010c043a0219053d82234012e074b03a78128c094e015904488222c0db6))))
def a14 : List (Nat × Nat) := [(7,0x7f03841be0b5051821810807f03b01a40c005e02080d0052020), (155,0x3e01e20df06082d414603f), (246,0x1f20be05a828c12c036), (261,0x5f82e012c078037c14607d03881bc0c001e), (298,0xfe07e02000fe07d03b01d00dc06c02f017007c03c), (347,0x7f02000fe076037017808203e01e00e0060020), (358,0x37c1b40c705c028c0bc03f), (359,0x3e416a0a304f02600fe03f), (370,0xab03580ec05e02b815408c016), (371,0xbf83580ec05e02b815408c016), (376,0xe106f831c14609f), (397,0x1720b504c8218108036)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5051881b3c111a030f010c820f408da00130363804dc12920107006380314019205bf05e4828cc090a0e66809bc1c340e16088900448002c00020843044680864107a046d0002828c41a9a030f004d8014c12420ef1075a8045402ca0269017d8321405d2023b0105808f404a2088b05198223c189605b303b281cbc0e5604dd03388344c08010013838681c2c111200890005800041086088d010c820f408da0005051883534061e009b0007802bc00a60921077881b3c1d6a08410513810040072001300858045402ca0269017d8321405d2023b0105808f404a2088b05198223c189605b303b282b6c1a2606708009c1c2c0e1a000104218002c1242088900298223404320841019181d6400260089041e811b4042e0005075a81e540f2205bf01d38246c0ad204490648400e60e1a070b0444820f408da0d4d00638031401920a3302d98399c090a0ada8009c1c340e16088900448002c00020843044680864107a046d0002828c41a9a030f004d8003c015e0053049083bc40d9e0eb5009b833b4047a02e9017d80c1400260039035a81b1c04b6084103d780e9c1269003986a68043c020e00c500648343418b20e668009c1c340e16088907788001414620d4d044680c3c1d6a009b009b833b4047a02e9017d80224000208430007802bc0d9e001303638043c020e05bf05c74004e0e1a070b044483bc4000a0a3106a682234061e0eb5004d804dc19da023d017480c0405ee008900058000410860219041e811b4001e00530490831cc0cfe0deb063a81b3c0cde066d0335819a40ec2075f042081d64144e0323048d80d14080200a3051781124112208ab021080ff415c6035f00c88064c0d3e0abf00be827cc10f60039000980fe413ed0137838681c2c111200890005800041086088d010c820f408da0005051883534061e009b0007802bc00a60921077881b3c1d6a072f03958100c080200a305f7808f405d202fb017b80c04060a0137035681ad40d8e025b042080624123603450517807bc0892087b0448822ac07fa02e480f7c1c340e160889021783a7c17b60ada80c4c1c2c0e1a0005051883534061e009b0044800041086000f005781b3c074e03910085820fc018a0bfb05cf404de0e4a0d4d008380fbc1b5900a3838581c34111a0005051881e4c0f22041f052f4026e0112070b0386800041086088900058014c124200050518835340f2607910072803ac010e009b0446833b404320a5f0395820f4083e046d02014026e0e16070d0002828c41a9a00e504478037c107e00eb007780224000208430007802bc1112000b00298248418e6067f06f5831d40ec6075f0051816ec0ed6084100d68205404d606c701678227c0e3a002301be80b6c06e607b50227839bc09ba056f0718833f414660ad502448307c10f10089838581c340002084304448002c00a609210002828c41d6a0d4d03b181d7c0cee0217010e8223401120323004d8037c01d6008701a8820fc083e033f05de822aa0137000f033b81c2c0e1a000b00008210c042e088d0444802240eb2021d041e811bc013601a304908014c064602f107408001414620d4d0186802bc1de206cf075a8043c126a06ad035a8170c0eea0bc9064f8248c0f0e041f025b8222c1a5a08508044c003c0e16070d00058000410860677010b822341d020005051883534061a00af04448014c1de20c73033f837ac18ea06cf075a821040d8e0089015b8043c180e01110157820cc03460d7b05248329c04f20891043d81cbc1466044f0667402260112070d0385800041086000b033b80874107a0217044683534001e00af04448014c12420005051883ad40ec6075f006f8039401d60351041f8223c075e076900d682054176a071b022782efa0113000f038581c34001600010421819dc042e088d07408001414620d4d0186802bc18e6067f06f5831d40d9e0eb500c48037c06a20137041f80e0c108206c70044804120313000f038581c34001600010421819dc042e088d07408001414620d4d0186802bc18e6067f06f5831d40d9e0189042081b1c021e00898088820cc03460089001440626001e070b03868002c00020843033b8085c111a0e81010e820f4000a0a3106a680c34015e0889036781d6408de009b00d18043c126a06c701cb806220347070b03868001414620d4d033b80c3400020843075a80abc10660c88804dc1c340e16027d013c8026c10f50189838681c2c1112000104218002c0cee021d041e811bc1242005301918289c0eb20005051883534061a000f005783bc41d6a07bf01a281124145e032d0448822ac10f601a901fe8010e04fa0aea8007c1c2c0e1a000104218222400160053049083bc4000a0a31075a835340cde066b043b8003c0d6e06c704208010c03de0677010b80874061a088d041e8289c0646046f020080b340f7e03450224828bc0652032f0196822441156087b06a1806a407fa0a8700c981afc060201a30727805e403120351018bc1bb405d502cd838681c2c108203830199820fc10aa04490459407be0086070d038583534001e06c7042081adc10ee000104218222400160053049083bc4000a0a31075a819bc0cd60473040080e8410f601ef041e8289c0646091b01a281124145e03290448822ac067a0a87024d80ff4045206bf0166828cc1c9e030b0160805e405d6030100c8407be0e1a070b06a68003c0d8e08410400821ec10ee03a10444811cc008606c3036281adc0002084300058014c12420ef10002828c41d6a06730336819a40d02021d010c80854041e088d0051816ec15b6056703c3814a40a5e0e27051981afc0e72030b04a0833d41c9e02eb024a80c241c720097806682a420087070d038583534001e06c7042081ad40d5a087700008210c1112000b0029824841de20005051883ad40cea074f02518129c05e20891044580c8c0252021d010c829ec111a05bb023980e8401460d2b02b3821440a52030b05194003e0e1a070b043b8002c11120ef10002828c400020843075a8003c1a99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb002982b6c08e6000f06a681c441236034503a480324043a064705a7810cc0f8100c9804481c340e1608890009816ec0002084300058014c15b6074903a581c440f0e047303ba8026c1a9a000f00578001414620eb50337819ac15c208070217820c4103a0cfb03e04004e01360089038581c340002084306a68003c015e088900058014c1242) (ReplayFast.packedGroup 0 0xc9842080e9c1112001302dd800041086))))
def a15 : List (Nat × Nat) := [(7,0x6f828c0c0034), (9,0x78037c146060), (28,0xf90740340146099030012007a035), (33,0xf806b02000f207602f01600ae05502300e006a016), (68,0x7c037c146060), (75,0x2f80fc04001fc0fa07402d815408202d), (77,0x6f828c0c003f), (81,0xf0077837c18e0a3), (100,0x4d81f20df06483041460a004302100c0018), (209,0x14107c037c146074), (395,0x17e07f02000fe07602f01740b603e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f0019821da00270671038581c34000a0a3106a68002c06220ebf036480004108606cf075a8004c021e0107074083a4c019a07750460821dc0cee00510174801a4180e0cb3042c8073c039201bf06788210200a30677038681c2c1d02087703ba819c4000a0a3106a68002c062206c90639819fc1bd600010421831d40d9e0eb50337819b40cd6066903b181d7405e602f50183827fc0d4e045704f9800d400a20067003881ef407ce09550048821ec037e0c888034c002c09960e810460819dc0eea0e93038581c34000a0a3106a680c441d7e0eb5017480bac180e065b0659815fc03be06570011c0aa405450013838581c34000a0a3106a68002c06220ebf0364831cc0cfe0deb00008210c18ea06cf075a8045405f609b9017481a9c180e0013044781dac0f9900138338835340d9e0c73033f837ac0cde066d0335819a40e1a070b003a81a8400ce019b04f9400460e16070d0002828c41a9a000b018883afc0d920001042181b3c1d6a001300368008c00220069043b819540cc6010704a880bec0133066101754008e0016006d026b8003c0026070b03868001414620d4d018883afc00020eb5006f8039401d60087040a820fc18de01ad04618301c0d4e071903f08026c0206087700978008c05f6050b004c80bbc0cce066504a84008e001e0d4d038581c34000a0a31040a81f8401be083f000580c440d920001042183ad4004608c904bc819dc06a207ab01c1815ec1082053500e7802840545012f81bf8219a0207070b03868222c000a0a3106a68002c06220ebf0364831cc0cfe0deb00008210c18ea06cf074083a74132e010500b78227402d2069d03278032608320878804dc1c2c0e1a000f0002828c41a9a00e504618222c102a06a7038d8021c180e000b063780c441d7e06c900008210c0cea092103dd8148414f60655010c8008c107a017302018197402cd006d800781c2c0e1a000505188353400160311075f81b2418e6067f06f58000410860c750367819bc0cda0cbf04f8819cc0cea09d904ea8273c13ca006d006f8039401d600e9006d82054107e0c6f00d68230c0d4e07e1025d812e40e82073b06578277c138a067d04df8229401960cd9034c826e4140e010500fc807dc0716037f0360819dc19aa02a08036c003c0026000b038581c34000a0a310008821dc00d206eb00368022600820073811d8222a00db070b03868001414620d4d000580c441d7e06c900008210c0d9e0eb5017480adc0606030503d583a4403f201f702bd8062c00d70531043d401a60e1a070b0008821dc001e00130002828c41a9a000b018883afc0d920001042181b3c1d6a0521029282484180e02e9015b80bec060a030703d583a44020e057b0460814d4054606768007c1c2c0e1a000505188353400160311075f81b2400020843075a81dd40ed6002704478248401ca09b1017d8003c05d10013838581c34000a0a3106a68002c06220ebf036480004108606cf075a8132c11c20013003481dd4004e010704908080c05f601f9017481bac180e0ad08034c01a40e1a070b00098004410ee000b04708132c000a0a3106a680c441d7e06c900008210c0d9e0eb5065680ba4056e02f3018181eac03f20e61037580b2c124205208034c002c09960787075f800140e1a070b044781dac035a08c3025d4004e001604cb03c383afc0e16070d0002828c41a9a00e500438223c0ed6050500d6812ea00230e81038581c34000a0a3106a68002c062206c900008210c0d9e010f0008824841d390011874081c2c0e1a000505188353400160311075f81b2400020843036783ad4021e02b7074e8003e180e025305684002e0e16070d0002828c41a9a0001042181b3c1112000b04908014c001e00af00448026c002605bb006480a54061e030b05198004400d2072f039581c940eea076b05f38397c111e0033035881b1c10820473056d839cc1006006b05688301c15ce083f040480e440f82036502b3401ae0e16070d0421800cc1d020d4d0057831cc0cfe0deb063a81b3c025e057700368159c1a7e03910650401a60022070d03858001414620d4d006480c2c1466030f00078004c1d0200890444816ec013600010421802bc00160053049081b3c0a420b53058181fe410f2067102be800cc025e006b00b1801a400e60e5f035b81ad40d8e04dd04018292c1082087b040e8047402050073838681c2c000a0a3106a68032406160a330009822240002084303678003c1d02030f0005824841606067100198014c011205bb029082d4c10f2057d0097801ac00d20e730639819fc1bd60c750057801b41a7e066f033581d8c0ec208a905e4800f40f0e057502bc8223c035a074304b6820aa00d30089038581c340002084306a68003c015e08890639819fc1bd60c750227811d408e60d7b0448400460e1a070b0002828c41a9a00c90185828cc061e000f000983a040112088902dd800041086000b0029824840d9e011500088148416a60b03043c819c40afa0033009740046022a0113008881c340e1600050518835340192030b051980c3c001e0013074080224111205bb00008210c015e000b00298248418e6067f06f5831d40d9e066f0336819ac0cd2079303c881cbc0e4a076b03b882f9c111e0033069f800fc13e60d6b0097801a415a2007302848127c11220011023a811cc1af5001186b581c340e160889026e8200c0916087b043c80044024a09f48064c003c00260e81004481c340e16088902dd8026c0002084306a6802bc00160053049083bc4000a0a310639819fc1bd60c75075a8032402260115017d80ba4180e025305688248c0ff2076b03b88223c0ce20033069f804de00e6093a8064c003c00260e81004481c340e16088902dd8026c0002084306a6802bc00160053049083bc4000a0a31036783ad40ce6066d033481a041592010f049a81adc0d8e06c303ba8327c108202e9023982b6c074e0309017c80324107a021d010c80854041e0567029081fe40aee0a33067a8267201930089038681c2c0191) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xebf0364831cc0cfe0deb00008210c18ea06cf075a819bc0cda0cbf04f8819e40cea067303b081d7c002207f9027a813dc10f206710371815f4002600df0072803ac01d200db0043820fc111e0b3f06038144c06ba088b00d681c740d4e09e904dc8282c13fe09b700b4819ec05de06f104e082ad4138609c50670819f4137e08a500658041400c6) (ReplayFast.packedGroup 0 0x14600ca0651002b8057402ad0011838581c34000a0a3106a68002c0622))))
def a16 : List (Nat × Nat) := [(5,0x37c146060), (7,0x4001e20ec06f82c4146038), (8,0x8003f41e20df06c0340146038), (9,0x4001fa0f106f82b014606c02800f807000c), (17,0x9483e010007903b01d00d0038), (40,0x2580e106683281820ac05501b00d406102d012c08404101e00e806002e016808801800a), (53,0x1fa0f505a8218108054), (54,0x10007e83c41d80e006f8340146038), (57,0x19c08604201fc0e206f), (68,0x2c014608604201fc0e206f), (76,0xbf03f81f60f107082000fe07603881840bc03e), (77,0x4001e20ec070837c1b00d005181a407e038), (100,0x7603701a00ca046021810804c), (151,0x10007e830416e0b5058028008203f), (155,0x12c05601bc0d803c01780b404e024)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d017482e54060e0b99033b400460e16070d0002828c41a9a000b018883afc0d920c73033f837ac00020843063a81b3c0cde066d065f827c40ce6067504ec82754139e09e503b081d7c002204d500388037c01ca00eb00748036c010e088f028c814440a0a035d0637806b4097206a703f0812ec195e0741039d80fc413be09c5033e826fc114a00cb034c8020e137201048038c01c400160011026a81c2c0e1a000505188353406220ebf036483ad40cea02eb00338080c190a008305198026c03d601f905b38231c0dce06e30445820cc107a0879053d813941d46087b05a183494120a08910513806c41081009b816080b0c0cde066d065f827c418e6067f033a819cc0136073d039b81cfc13ce09dd0558819ea01070011003380abc0406000b075f81c2c0e1a000505188353406220eb5003880ba4180e04d5036480004108605b1027f819dc0a160b99041980464167a083d04638348c0dc6072b03928072c11c2088b043c810740831007586428080c001604d5038581c34000a0a3106a680c441d7e0001042183ad40ce6066d033481a04073e06d3003a828cc0b620e61033b8142c034600cb04198084c041a07050463801e60dda093e803ac1c2c0e1a000505188353400160311075f81b24019a02c9071c825cc03f10067838581c34000a0a3106a68002c062206c900008210c0d9e079503c78019a00e30011038581c34000a0a3106a68002c062206c900008210c0d9e079503c780bec00e2006780878041c1d02039f02de80fc40b6e08f48008c1c2c0e1a0005051883534001603110364831cc0cfe0deb00008210c18ea06cf0337819b40cd6066903b081d7400220a330033801d405f602f3017e8043c020e00cd01cf81dd410d60e3904068391c10f2069f03fc81b8c03d209ff00af8115c13e6068900928047c009a087b041e824841a1d0075803381c340e16001105198001414620d4d000580c441d7e06c90639819fc1bd600010421831d40d9e0eb501748020c01ea0113008a801d413720079049083ab40a150079838681c2c00220a3306a68002c0002084303678019c010600f50364831cc0cfe0deb063a83afc000a0a31018883ad405d20113008a801d4137206e3043c838e4019a06e7041e81bac05b602eb015e81c0c180e0673034082b44124607f9027c81cac004e0063020081bf40dee0b430510823dc043d00758603835340e16070d00008210c0d9e007904908094c15a2092303fc81dac0ee2088f0338801d4020700cd0032401e60d4e0c07038581c34000a0a3106a68002c062206c90639819fc1bd600010421831d40d9e00270027801e40f9900f5800583afc0e16070d0002828c41a9a0311075a80ba4180e02eb0364831cc0cfe0deb00008210c18ea06cf00878041c019a039f006880b240eea0c9f071c8203410f207e5037180934111600f500ff8227403f20c2302538026a01eb070b03868000410860921000583afc000a0a3106a680c441d6a02e90364831cc0cfe0deb063a81b3c03be004f0757801e401430a0700fd4020e00ce070d0385800441466000505188353400160311036480004108606cf034f8020c021e0107006680e7c17610083833681c340cd60669033781c2c18e6067f06f5835ac13e606b3000583afc000a0a3106a680c441d6a006701748301c00020843063a81b3c02260153003f8020c1a220c9f04908142c009e0eaf05c981a4c1a31007f808b8044c0cda070d0335819a40cde070b0639819fc1bd60d6b04f981aa41a9a0843036781dac0ee2088f003f819c201070c85008b8044c0cda070d0335819a40cde070b0639819fc1bd60d6b04f981aa400160ebf0002828c41a9a0311075a8019c05d20c0701758004414660001042181b3c0ec2075f004181a640136074d03a7806b406be007f85ff800fe007e007e804dc19d40ce602c30639819fc05820ab504e2819f4137e066f0336832fc13e2067904f4822940cf60e7105a84020e180e070d0385828cc196e02db01018044c0d66069f0002828c41a9a000b018883afc0d920001042181b3c0cea0e390406821e4073e0c9700f4807ec10660a7b07578244c12460c0f02b3808f406fa080a8033c1c340e16001105198001414620d4d000580c441d7e06c90639819fc1bd600010421831d40d9e0eb50337819b4197e09f1033c819d40ce6076103af8039401d600e9006d8021c111e0c0703b580d74035a0c6f0353827a40cf609c104e1801c405de02c107388019c156a008304e2826e40cfa09bf045281a6c0d3200fc8038c1d840ebe070b03868001414620d4d0072803ac111e076b01ae81a9c0e36000b063782cfc11160087060383afc0d920c73033f837ac00020843063a81b3c0cde066d0335819a405e602ff04ff8059c1ad609f3009982a8c0256004f0034c04c41079006786a6803d40cde066d065f827c40cf2070b038680014146200e900728223c0ed601ad04f4819ec138209c303b081d7c01d6035d038c81a9c0e36071d0005831bc167e00df041f8036c00220a33075f81b2418e6067f06f58000410860c750367819d40ce607630160839c4156a09c5033e826fc114a01eb0033838e41762087901f481a6c1366089f0507812e40c46061d01a24019e0016070d0385800441466066f0336832fc13e206790002828c41a9a00e900728223c0ed601ad04f4819ec138209c30738819d40ce600db0639819fc05820ab504e2819f4137e08a500f581d840ebe00eb01ae81a9c18de0087060382cfc06220ebf0364837ac00020843063a81b3c19b206990503807e403f60655002883a9c01360eaf0150401460016070b03868001414620d4d018880394111e076b0637828cc0cde066d065f827c40cf200e900d6827a40cf609c104e1839c40cea0673006d831cc0cfe02c1055a827140cfa09bf0452807ac0d920ebf06f58000410860c75036781d840ebe00eb01ae81a9c0d320a0700fc82cfc111600870603826dc02d2064f031c8282c057e00f5033481e4c0f1e068103fc8014409f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1042181b3c1d6a0675068880ba410a60305010b83a3c04b60a7b03d78230200e3000b038581c34111a06eb0002828c41a9a0311075f81b2400020843036783ad40e420727039981f6c056e007d042982e54042e06768008c1c2c0e1a000505188353400160311075f81b2400020843036783ad400220721039381ccc0f060ca3040a820f4056e) (ReplayFast.packedGroup 0 0x32e1d7e))))
def a17 : List (Nat × Nat) := [(8,0xf106f8360146038), (31,0x12e05700f806002f01500a401c007), (40,0xfc07883b41be0c105181ec07e02d), (51,0x5002020f106f828c07c038), (52,0x1b00d0063028c11008604201a4090029), (56,0x1e00df068828c07c038), (58,0x14108083c41be0a303d81a807a038), (60,0x7b03901a80cc06402e810807402200f007002400a), (63,0x14107882c41500a303780f807000d), (65,0x30010005002080f00700300100038018008), (77,0x14607f03e81ec03c01c), (80,0x2000c205e02e01600a00300100038018008), (101,0x7f03c01be0c1058028c10c08404001fc0e2061028010407c03d), (129,0x12c05601f40d804101800b405400c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x505188353400160311075f83ad4006e00630446801740112030503d480ba200c70063001b8002c0e16070d00008210c1a9a00110053819d401720a7b005b821041822089100578200410f601a50002828c406220ebf0639819fc1bd60c75036783ad401ee00cf010180c0c03fe02050098804cc118600e5006880ba4193e04e5041e8377412ba00fc8099c002c0e16070d00008210c1a9a00a7033a802e414f600b7042083044112200af0400821ec034a0159005d83afc000a0c73033f837ac18ea0eb50445822ac09720df102698135c09ca091b0191828bc131900d1800581c2c0e1a0001042183534014e0675005c829ec016e0841060882244015e0801043d8069410ee00bb0002828c406220ebf0364831cc0cfe0deb063a81b3c1d6a076303ae80394135e02e901cf832040492036b04518237c065e0a330297803441d190131800581c2c0e1a0001042183534014e0675005c829ec016e0841060882244015e0801043d8069410ee0159005d8001414620311075f81b2418e6067f06f5831d40d9e0eb503b181d7409aa05bd02d8812e4146608c300f280394135609af03e980e7c019a00d101638092406d6032f0746403de0016070b03868000410860d4d00088029c0cea00b9053d802dc10820c110448802bc1002087b00d2821dc01760005051880c441d7e06c9035d81b740dce06eb0371831bc1d5a088b041e8289c10f20403020f838e41036052303d9828cc09aa05bd00f2826bc01eb020304634018e006e070d03858000410860d4d0008802bc10ee00b70420819d401720a7b005d800141462000b018881b24033e020901388017400c600cf035d81b740dce06e3063783ab41116083d0513821e40806041f071c8148c0f6605bd04d74033e0016070b03868000410860d4d0053819d401720a7b005b821041822089100578200410f601a5043b8056401760005051880c441d7e06c900fb807ec099604d500f28078c14660879014f814a409ea00cb83c68160a00c70271002e808240602000b038581c340002084306a68029c0cea00b9053d802dc10820c110448802bc1002087b00d2821dc000a0a31018883afc0d9206cf075a81bac12ae008900fd8132c09aa02610177807940ff2066104a8828ca00bb070b03868001414620d4d000580c44000208430367822340dd60b9a801bc002c0e16070d00008210c1a9a00110053819d401720a7b005b821041822089100578200410f601a5043b8056401760005051880c441d7e06c9036783ad40cde066d065f827c40ce6072f039581efc068a0a2f01948296c0cf609c104e18271c13c209cb04e8800dc1156041f00438015c0326019f01808082405d2005b044681bac030a09570680803da00b7070d03858000410860d4d005b821040cea00b9053d800141462000b018881b240d9e077503b88042419020670802bc1c340e1603fd048b820f2006f071f03998002c0e16070d00008210c1a9a00a7033a802e414f600b7042083044112200af0400821ec034a083f043b8056401760005051880c441d7e06c9036783ad40f2a079303c881e3c006a077503b581dc4111e0671007281ecc0212011500cf80bec190a019300ca80ba405d6017900bd8301c0dfe024d0122827bc11160adf04f6808a413b60a3304f58026c006e004f811782a5a006b071f03998002c0e16070d00008210c1a9a00a7033a802e414f600b7042083044112200af0400821ec034a01590002828c406220ebf036481b3c1d6a088d002e81bac030a088f03b4803dc03ee04bd013981e2c11ba07df04cc400460e16070d0002828c41a9a000b018881b2418e6067f06f58000410860c750367819bc0cda066b033480044111a06eb002b8039401d600870447833b401c600a303b481ccc0e5606710031809a404ca08c9003480134009e0035002d827cc00e3068d0506401a60e1a070b0490808641ca10063800881c2c0e1a000505188353400ae00e50075833b40e56073304468021c047e00a3000581bac0622000104218237418660068802bc002c0e16070d0008822340dd6000505188353406220ebf0364831cc0cfe0deb00008210c18ea06cf075a819bc0cda066b0334801c40196072b0074808fc047a0237011c808ec111e0bef044581da40eca074f0083819c40226019f010180bec190a02eb007a8033c00c20921010c8093c0422083d020181004125a03fd04488015c0d2e0699034e827cc01360879051982d0c1d460be100c98126c0d1e0d3f013a4015e0e16070d04488067c022a0671000583afc1a9a06c90639819fc1bd600010421831d40d9e0eb50339819bc0cda066b033481a040ec209b9003180194006a06d7002b827cc1436068b03848064200c30d4d000581b240e16070d0002828c406220001042181b3c0196088d0074808f4111e07690083809a402260765033881bac18e6067f06f5831d40cde066d0335819a4128e004d0027800d400c209f30095c1a3413710125838581c34111a0d4d000581b24000a0a31018880004108606cf0065803a4047a088f03b48041c01ea02690089808fc17de074f011d8222c0dd60ebf0639819fc1bd60c75061e80464042e0a33024f8126c1c1a02750448403d60e16070d0002828c41a9a000b01888000410860eb5033b8085c0a1500cf838681c2c1a9a00110065800141462088d0074808f4111e076503388031410ee000b036480c4400020843036781da4020e026907478033c019a0ebf075a80bec05d60111011f82fbc0e9e023b044581cac18e6067f06f5831d40f26078f04518320406da03850420820fc07c60dc904a7815cc107a0891044381574125900e9806581c940016070b0386822340dd6000505188353406220ebf036480004108606cf075a819d4056e02e9042980bec042e0107053d8036e07de0ba08065c1c2c0e1a088d0002828c41a9a000b018883afc0d920001042181b3c1d6a0089015b80ba401960ed08044c1c340e1600888065c002c0e16070d044681bac000a0a3106a680c440195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5290519807940a5e02df0002828c4062200e5007982054118602d1039081c640ff20ea504094018e0e16070d00008210c006e0921000583534002200a7033a802e414f600b7042083044112200af0400821ec034a0877005d8001414620311075f81b240d9e0eb5044681bac011207a9017480c0c060a01f7061581354109a0a32801bc1c2c0e1a) (ReplayFast.packedGroup 0 0x3460ace))))
def a18 : List (Nat × Nat) := [(8,0x6f8360146038), (26,0x3c01be0c6058828c0d0039), (27,0x6f8360146068), (39,0x9602b00fa06501800b404801d), (43,0x67831c146047), (45,0x5001e20df058828c07c039), (46,0x2e00f006f82c0146068), (48,0x1e00df05181a007c038), (49,0xf006f83601600a3), (52,0x6c034018c0a304401c40d2029), (56,0xb881400600270100030010007), (68,0xb005181fc0e206f), (101,0x8003f41e80ec06f83701b607c), (103,0x2c00f106f828c0a0039), (104,0x5842000f907883a01be0d805c02d41600a304302100f006102a810407e039), (109,0x3e41820b1051823008203d), (116,0x1e00df05181b807c038), (122,0x5041c008003081780b8058), (123,0x1e20df06c02c0146051), (146,0x1e00df05181e407c038), (149,0xa081400600270100030010007), (152,0xbf05002020f106f82c0146039)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c68028c009c0cee070b03868000410860d4d0420802dc001e000b000881344000a0a31018883afc0d920eb50088807f4054e01f7046380a74163606e3063780794124200508013c1c2c0e1a0001042183534108200b7000e820f4001e000b000881344000a0a31018883afc0d92040b0233821ec004e011100fe807dc118e06eb0371831bc03ca00518446821e401ca0a3300338349a004f070b038680074107a0011022c8224408ce087b00008210c1a9a0841005b8002c0d920c73033f837ac18ea066f0336819ac0cd201a6800ec002c002204d1038581c34000a0a3106a680c441d7e06c90639819fc1bd600010421831d40cde066d0335819a40dce01cd00fb807f4004e001d02338116408ee087b04488210418e200b700c640076004e000b075f835340d9206e7038581c34000a0a3101888004409a201cd00fb807f418e6067f06f58000410860c750337819b40cd6066900308007410f600510420811f4005207b7051e8209c000e087704f980064107e038505c3401460e1a070b002d821e4004e000b075f835340d9206e70002828c40622001102688073403ee02730102807fc001e0001042181b3c18e6067f06f58117c11220051002e837741c710051838581c34004e0011022f8224400c2001d043d8016c10f2000b075f835340d9206e70002828c4062204d100e6807dc040a030301018003c18e6067f06f58000410860c75036783ad4124202190446837a41c720c8100828043c0b7a052106938327c00a202ee8030c1c340e16005b043c8009c00160ebf06a681b240dce0005051880c44002204d100e6807dc040a01ff01818080c001e0001042181b3c1d6a0c73033f837ac0cea078f005b802bc014e0159042082004182204bd025c82dcc1122078703c581de408360719038a820540ce202e9064083774008201090490822340b7a0c9e802dc009c00160ebf06a681b240dce070b03868001414620311000881344039a01f701818080c001e0c73033f837ac00020843063a83ad400b600b700578029c02b208410400830440972087b064a824840432088d009881df41186092300728326200b70027000583afc1a9a06c9037381c2c0e1a0005051880c44002204d100e6807dc040a030301018003c18e6067f06f58000410860c75075a8016c1242021904468007410f6011d00a28018408be089100948222c118600e504d880ba400ce0c9e8030c1c340e16001d043d8002c1d7e0d4d036481b9c000a0a3101888004409a201cd00fb807f418e6067f06f58000410860c750337819b40cd606690420800a40f6e00070348827ca003b0027000583afc1a9a06c9037381c2c0e1a0005051880c44002204d100e6807dc03fa0c73033f837ac00020843063a811ac087a04550420800a40f6e0891000e82f2c1d36083f043b80e141711005b80138002c1d7e0d4d036481b9c0e16070d0002828c40622001102688073403ee02050639819fc1bd600010421831d4121a0ed5001ac11ac10f50027800583afc1a9a06c9037381c2c0e1a0005051880c44002204d100e6807dc05720001042183ad40cee00b9010e80a72001f000b0008813440e16070d0002828c41a9a0311075f81b2400b602030007820f40dce01cd00fb4003e00b6000b0008813440e16070d0002828c41a9a0311075f8028c0cee000f037180462001f000b002d8080c0e16070d0002828c41a9a0311075f8004409a200a3033b820cc118e0eb5001a81dac111e00e5017d80bac034602c50519823840dda0673034081b2400c2002700008210c042602e90122809240e0a0a23003f808f4190a011503b8819c40e4a07330367819b40cd20879027a8003c11aa0235003a82d0c00ca01e7005dc1b5c127d00a380308016c04060111038581c34000a0a3106a6800d40ed6088f007281dd400160011026880c441d7e06c90639819fc1bd600010421831d40d9e076303ae8119c08b20479023b821ec112208c70420835f40052012d00f2821dc1d2a0a3301c28239a00c3005b0101800d40022000b038581c340002084306a6819d4017200b70067829ec108206e7023b820f200b7070b03868001414620d4d001a81dac111e00e503ba8002c062206c900008210c0d9e005b0083400d600160011026881c2c0e1a000505188353406220ebf0364822340dd600610043800d4039a08390619400d60e16070d044680014146200610043808fc001606eb0008813441a9a0311075f81b24000208430367820f4006a02590139807dc00c701b3022e82242006b070d0385820f4000a0a3100308021c01460d4d00758037c006a000b044681bac0e56073300088134406220ebf0364831cc0cfe0deb00008210c18ea067504908085c080a0a7b01fd811e408ee087b00fb821041a2a01fd00158209c03da08768030c00d40016070b0386822340dd6001102688001414620d4d018883afc0d920001042181b3c0cea00610092803a404320a7b011e820f4111e047903b4800de10fa01f6801ac1c2c0e1a088d00088000410860d4d033a802e4016e0a7b04208117c08ee0891041e8247c043200348008c1c2c0e1a000505188353400160311075f81b2400020843075a819d40cde066b0008802e4016e00af0053802ec14f60841043b820fc10020c11043d82244034a0037003181cbc0e66072b040481efc06520a2f0068822340dd602190034820f4115600a301fe8021c0326098701808050c150d00d1838581c340002084306a680044016e0841003181cac0176072f03df828bc0e66003704908002c014e0675005c829ec1822089100578200410f601a5075f8001414620eb503b58223c01ca005b00cf8080c032600cf036e81b9c1116083d01fe8100a00c7070b03868000410860037049080044000a0a3106a68002c06220ebf075a8018c01ee00cf010180c0c026200d101748328c180e0aec8068c1c340e160001042183534002200af033a802e414f600b704208200410f6000b043b800dc124200bb0031803dc019e02030181804c401a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x877041f8225c1cb6037301bf812f401d6078703c48041c086e0a2d00d14001e004e0677038581c340002084306a682104016e000b000881344000a0a31018883afc0d920c73033f837ac18ea06cf0337819b40cd6066903b181d7c00a2002b001482d7c104e000704f98006c00320891041f810fc06ea037301bf803ac020e020300d18016e0306) (ReplayFast.packedGroup 0 0x1985f28209c1796))))
def a19 : List (Nat × Nat) := [(3,0xdf05182600b0055), (7,0x37c1620a3), (8,0x37c1b00a3), (12,0x2300fe07c03d81c00df06b03541880b2053028c13008604202000fe07902f015c0a804101c00d006002000c805c02a008), (14,0x37c146049), (19,0xf906f828c130058), (26,0x1f20d904c8218108054), (27,0x70030010006102f01600a004101f00e0060020), (45,0x16007002000ea06102f01600aa015), (49,0x1b20c904302100c2059), (93,0x7b03901a80cc06402d010805602200f007002400a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x729039781d6c10820c1700e3821ec09060485043c828cc12f2080d04098034c0466093500828143c09f9005d838681c2c11120005000083534063a031304b282f8c1466084102428316a0073070d0385820f41112000500008353402260833018e80a4c0182030d018983144063209650518828cc0e3a0729039781d4c111a0007077f82a24166a03888004c1c340e160889041e81e0411220005000083534005a0009051382f8c0eb20c1102e08169c0b7605b3051882234146600df00148045c04d20c2d038f830bc1862088b056c808ec044e0e490435400a6000a070d038582224107a078102dd816cc000207590271801441a9a05a705188037c0b82002d000a800e4021600a70056800a200a3070d0385828cc144e083d06a681d840eba0c8100698031c10d60e45043b8391c07420411046f8155408010039838681c2c111205b3051981704107a002d0000800140f02001506a680a6c0abe056102ab8042c007200d3046f400260e1a070b041e800b400020005044481e04002a089106a6821040d8e0009014b820cc053601c700838013410f60a330005c16cc14e5000986a681c340e1608410363820f4005a00010002822240f0200150448819bc0cd6076303b08002400560027000580414009a0a3302d983a4c09be0965038e81cbc0ea608150522828c407b208be8026c35340d8e0001038681c2c111200150082825e4002600d305188300c0e46072f04064002e0e1a070b0444820f40f02000106a6819bc0cd605c100778137c1462071d039481cbc0ea60755029c83bfc01ce059b0584828cc062a088d000582b82005b0d4d035c81b3c1815002b86a681c340e1600b7005f800a61b3a08428013c35340e1a070b042081b1c00020889000a81d8c0eba0985008380434146605c107498137c12ca072303978398c17e200c506dc400560eb605bf026f4004e1a9a06c703b181d7c0e1a070b006f803ac107e09b3005f80e2c070a01050063821da00170d4d036381c340e16088903c08000409ca0cc30416816ec1d9606cf026f825940e3a072f0003828cc00220985040a828c20013070d038582104107a08910444800140002011101348002c002600090518814e40b4e096500038005409ca000e8004c31cc0cfe0deb038681c2c10820c8306a681b1c11120781000081d8c0ebe00ef006f803ac010e083f04d980e3c0a7a00bf01c28210c06e6087703678209c005a0009043d82d0c10f2001b044680064047e07ef000ec1b9404b5001b8272816ec0ade042d04b24004e04d2070d038582224107a078100008004c1462001b02dd82b840e5204de8009c044c18e6067f06f58320c1a9a06c7038681c2c1112083d03c0819bc0cda066b0334831a4180606cf005b81c740e52072f052b82b8408020eff0445800741119000b81348044c18e6067f06f581c340e1608410641835340d8e0889041e81e04112200050337819b40cd606690005822340da2001900098006c14620c690601802dc0e3a072903978295c08020eff04458007609d604ed058880134100a0dce800dc1c340e160889041e81e0400320d4d044681b440002001b05198125c091604df043c81c8c0e52072f060d81fa40dca040104908251a0037070b0386822341a9a030f036882224107a0781061681cac14ae04010445813b402a1001986a681c2c0e1a088d036882224000204e304b281cbc0b4e05b305188342c1465001386a681c2c0e1a08410005822340da20269041e82244111200050003828cc002a0a31068581cac00250015838581c34111a0d4d04448001c14660315036881e0400020c6906018169c0e3a072f03ec800441852092101ff8222c16d6025e8009c1c2c0e1a088d06a682224000e0a33018a81b44190a026900b98045c02220c73033f837ac10820c830363820f40f0208910002819cc0cda066903c981e441a16072f038f8300c185e0c31061b8222c14be084300a882b64047600b700348089c04420225074f834b410d60879043d81d941c92040f03f180054157e083f035282a2c005a0a8300f98267c02b601568005c1c340e160889041e81e041122000500008353409ca05bb026f825940e520ae10003828cc0022000f05188249c0616000a8007c15bc001e05688008c14e41202056f0007c0db4069d000b838681c2c11120005000082594000e0a33067a820f411220781026f81ca4125a088b03aa81d4c0e5e0723064280bec02ca066f0336819ac0cd2000b02188213c161603f900ee821e40d7e06d900088248c0a420c0701198003a0023070d0385821e4190a02fb00b2819b40cd2008903f48003e15e6015f034d8285a00170c85017d835340d8e070d0385821ec103a0015071c824ac08220521004480bb4055a009a8003c122c090a081c8002c19d40e1a070b06668210403a201d500eb806ec11120aad053d400060e1a070b000580044003a083d003181c340e16001d041e8003c0016001102688001414620d4d018883afc0d920001042183ad4000e047702348116c0cee087b0448802e41672088d03c180064002602af017d8142c160e02e90490828cc180e081a800cc1c2c0e1a000b000881344000a0a3100008210c003a083d023b819dc1a9a00b903648116c11220b39044681e541d6a079102a181d8c0ebe00df007580d44107e034301b94004e0e1a070b000e820f400160011026880014146200010421811dc0cee0d4d005c81b2408b60891059c822340f06031103678041c021e0067006a83a041982006d027b8289409ea0bc104b98004a000f070d038580074107a000f00058004409a2000505188353406220ebf036480004108606cf0420802dc004e06770003821ec08a60891059c822340032011100fe807dc0dc60c6f043c80394025a0e39008780a0c027d0019800281e541d6a0791001381c340e16001d041e80044000e087b02298150c112203fb033b8000410860d4d0420802dc001604d1051880c441d7e06c90639819fc1bd60c75036781d8c0ebe002b001483a6c0031) (ReplayFast.packedGroup 2 0x31838681c2c1112000506a681b1c038e0031043d8120c00c6088d0368801941c8a09790066816bc07e6010f0518834440f510065806980fb402090063838681c2c1112000106a681d840eba0cc30416816ac12f206cf0518821ac130a010500438034c0a220e468030c01740e1a070b04448001400020d4d03c981e3c09be096505f181adc0e46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x483050b81bc40fe9006d86a681c2c0e1a088d036881e6404ae017505ee8222a00cf0227033b835340e1a070b051b80fb40b5e03f106608340c14620c8b053f80b8c14d9) (ReplayFast.packedGroup 0 0x1d605a60277036a821ec03b6))))
def a20 : List (Nat × Nat) := [(0,0x1be0a3), (2,0x364146059), (3,0xfd070837418a0a3), (4,0x1f20a303001640ac048), (5,0x3f41f20e106f03601aa060), (7,0x2000fc07c83d81d00dd06c0314146078), (8,0x8003fc1f80f907403741b00d70648314146078), (9,0x2800f906b828c10007f03e80fc060019), (10,0x3e41c20de06c0340182060), (12,0x17007c83c01b80d806b8340146060), (13,0x3e41ec0f107083781b00d506483140f0060), (14,0xb803c010007103701b009a030), (19,0x2800f906c034014609803000f8070030), (20,0x14008083e41460990300164090037), (21,0xc905181e0072019), (22,0x7c8324146031), (24,0xa004041f80dd064828c10007d03c81800b2019), (28,0x5041ae0a303c81800b2048), (38,0x14007c83601ae0d005182000fa06001f80e0060019), (40,0x4041f80f907803741b00d0051826409003d), (46,0x35c1a00a304081e40c0059), (48,0xa004001ae0d005181e40c0059), (49,0x5002020f106c032414608003e8180070020), (50,0x14008082f410007d02080e0060020), (51,0x8083f01f00e1060828c13208003e81c40b802d), (54,0x17007f83c01b00d7051826410007d03c81b00a003f), (58,0xbe05301f80e106e836014608604202000fa07903a81b00c005c02c81580a004801f80f005a01e00e006002400a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b077f82fc40fd20c1901208387c00730a990018c09b404b90019800481c2c0e1a089104448001400020d4d033a800c414f600390134801340032072f026f8300c0b6605bb0519822340dd20c3a800cc0004000a070d0385822240cea0031053d800e404d2004d000a822441a9a0019060d831a409be0a3102d9816ec14660b5b0616400660e1a070b0444819d400620a7b001c809a4009a0165000483af4112200050000831cc0cfe0deb06a6819bc0cda066b033481b3c003205bb026f8259417c606b7039181d4c0eaa084100e2821ec00160483023f812240f420a33043c81b84105200df034e829ac1372011f0073c115c13e500df838681c2c14660723035b8321405b60d4d04358203401a607cf01dc8341c05a6087700588026c01bb069b005fc000c10b500b1800081c340e160a410518400661a9a06cf038681c2c1112004d0446800640dd20219012b8384417360e4b0519828c417e207230601401361a9a070d038581c840e4e072d039981e140ef6077f060c8223411160879036781fa418510039838581c340cea0031053d80024112208890002800041a9a004d039881aec0e420727039681ccc0f0a077b03bf83064111a088b043c81b3c0fd20c290136800e40b66000b05f88259410f6069d00938292a00730c19003681c340e160879044681fa41a9a06cf06148099404da0219075e8222400020c73033f837ac0cde066d0335819a40f26078f0519813f4102600cd034e802a40d8e0841001c83044126a05bf01d382594128a0a6b05808047c13e500a986a68033412f20a0d0087803c41a51006d86a681c340e160c7b005b82102009b070b0386819d400620a7b00048224411120005000083534002a004d03ac8381c18220be300368138c180605b302dd819c414620a3304468033401be0cf503748089c149a0935036281b0c18f6009b061d8029605c202d28026c0004000a070d0385822240cea0031053d800540012089106a6821040d8e01c5043d8002c1466004d0054802fc016e00b1041f8048c170e0e870634821dc067601090167828c200eb05b304b2401361a9a06c7000081c340e160889000a839740002070d038582224002a0d4d00268143c16b5006d800081c340e160889000a835340eb20c1105f18138c180605b302dd828c41466088d006f833d40dd20063043b80e8400ea0935003681e9c0436021903ea401d61a9a070d03858029c186a0c7a8036c1c340e160d4d05198037c00c6087701d0822341c0e0b21049a81b140d8600d300cb8026c11be025702978019e05c202d68031c031c00c300a5049a400c600120ebd038581c34112208890002800041a9a079303c78074c029201c304198210410f607590055800c414660063067a8120c10f206e100368018400ce007500688223416b60e4503f78034c00ca04fd012b824d40d6207e10170809b414d202d300b080a440daa06f1054e8393c01ab03e10662403460e16070d0435828cc1082075906a681d840eba05bb02d581dc4146200c5049a8034c018e07a705d28391c101a087701cd80ccc0a2207e501c18210c0696083f05178033e05120a8e8062c1c2c0e1a086b03b883534102a0ccb0043401d60e1a070b0420822240eb200ab0018828cc00c60cf502418019c00da0879075e83534019a023104bc824d40d8a06c3003a816ac11da0a31041f8026c06720eb3016981fec108602d90627401d61a9a06c3036281c340e1608790519808c4019a06cd037082224108207590000819cc0cda066903408223404ae02e101368099414fe02d303fa821dc100206d5004d81bc41d560a9d04a18393c142a084301658298c07c200ec8033c1c340e160a330444800041a9a0cc302df80fb4111a00670722401b60e1a070b0241821e414660cf5042081d6401560d4d03c981e3c0e420727039981e14188a088d0170809940da207ef027e8204c019a0039053f8234411e2010a8031c1c340e160a330444821040eb200ab0000835340f26078f0271813840e420727039981e140efe0c450446821e404ca06d10477813f4102600cd001c8042c0b7e03ed067f833020073070d0385821041a9a0815051883bfc01ba00cf0165400c60e1a070b0444821040eb2000106a681e4c0f220873058e81214111a0a310271813840da206e9039081c9c0e66077b02dc82e6c102a0bf1052f80994021600c503e6821dc1d5602ca8004c1c2c0e1a089104448001400020d4d041e81e0400120677001c8017400c200310519816d4092e05b902d182d6c09c60a31035b81c740e5e081506218041a0063070b0386822441112083d03c0800240cee0039003080174000a000100318138c092e00308031c1c340e16088906a681adc0e46072f03ad8310c12f20063040682d6c00c90031838581c3411220889041e81e0400120677001c8018400ba00050000835340f2a078f03b181d840eba04db001882104144e00ab00368330c105a05ab0367828c401a2083f04768042c01a600c7006682e9410ee086b0199801d41c8e0367028d814dc085a04008068c1c340e1608410513820f41a9a0339040481efc0e92033303f6821dc085e0e810200824d40a2a00868055c1c340e16084106a6802e4015608430067c1ffc107d006d838681c2c107a0009033b822440072088903c08017400c2003104208289c19ea04db0002835340f2a078f03b181d7400da086b003a8033c01a600c7072282e9410ee04830199814dc06cd00cf833b81c2c0e1a088d0051822240f02000106a6802b411de091503b282a74126a088f006e80306107e053f06ab402b61a9a070b0386822340da202d101708095c02a2025f035a8222c189201048051c1c340e160217061a82fca00eb070d0385821040ec6075d013b809e404f6087b043b80cb410aa0367019b80ee40f41006d838581c34111a083d0004819dc11220039044481e0400ba006100188210419ea04db0002800041a9a066d033480334044e006704bc82a74126a06b5036281b0c00da02e10136801d405a1) (ReplayFast.packedGroup 2 0x889000081e1409be0a31040f81cbc1836006d06a681b3c17c60841035b8330c163e0027041f80f74183a0af901658140408f6089c806fc00640012070b038682244111200050000835340cea088d05ae80c64062a0321037480c3c14f60a3304b2828c40016048b0249821ec10f201c50093821040eb20be3055581c840e4e072d039981e041116))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa29009d824f41a620501023d4009e0e1a070b0444800040f0a04df05188207c0e5e0c1b0036835340d9e06b7075e8009c02260b1301658222c0a0209368013c1c340e16) (ReplayFast.packedGroup 0 0x9e0d9e06b7075e81a74004e))))
def a21 : List (Nat × Nat) := [(4,0xa303001640ac048), (12,0xa304001800b2056), (19,0x2000ff07c83c41c20d806b83301600a3050821810807e03e81c00d806002e01640a004d024810405a029), (24,0xa683c00e206e03601a00a0030), (28,0x7803300e206e03601a00b8050026811006002d), (38,0x2e00f90708344146080), (48,0xa0030010004101f00f006e035), (49,0xa0030010007d02080f806e035), (51,0xb883f010007d03d01d00d805c), (54,0xd7058028c072029), (58,0x3f41f20e106f03701b0060), (81,0xad05181e40e2069), (82,0xb883f010007d03d01b00b803c), (84,0x2e2140058028c10007d028013c0700300168080018008), (85,0x3601ae0a305001e4072018), (86,0x5001f80f0064828c13208003e81d00d80680300170078038), (88,0x4001f40f906b82f814607e), (95,0x14104e0170078035010007403200c), (96,0x7f835c146099043021007e036), (98,0x2020f105181fc07e02c), (103,0x2d815007f03c81a007003701780a402c008), (104,0x5002020fc07883841b00c005182000f206801c00b0030008), (106,0x7f83781ae0a004f826411c03f), (110,0x14104e017009a03c01a808003a019), (111,0xf005181800b2056), (115,0x2ca03c41600a3049022810c084009003c014004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84102e8817ec10f605fd0309818040002060503b18177c0ec205d903af817540eba05d30337819ac0f2a079102f0821dc07420345041d80cbc146a044d02e68061c0b9e05ff04558244c00ae060f02b58237c0be2028b02a08184403220371019a80dbc03ea05e303a1817ac0bf201af01dc8182c0bb605c902e5817740bae004b83b382b02006705ef038581c34111a0ba707588181c0c0605b305198169c1462099502f48185c0c2a05c1030c817b4108205d102fd821ec0bfa06130306818040002060506a681d8c0bbe076102ec81d7c0baa075d02e9819bc0cd603ad00578029c009605e701a2820ec0bc2087702f1820fc182205d7051a80cd4065e05ff04558173c0e8605cd002b806bc0be2060b00598063c033e018704898183c0ad608df014580dbc0772061100c8817ac0bb601f50019402ce0c16005702f88179c0bd2070b0386828c40c2e061902f683534111a06d10306800040c0a076302ef81d840bb2075f02ea81d740ba609af008483a2c111e0087007581ea40516054703b2810940bd6061103078176c006705f902e54000e004e0d4d038581c340036088d036882224000a000100058120c091207ef051980c54019a003305d3802cc000600bf0082829340212083f01c983ae414620e7f0421802bc016e08010420402fe0e1a070b044480004002a005305e94000e000a070b03868006c111a002704448120c091207ef00008002c019a00330059821e40dca0d4d051980c540f1e0793027e8121c015a06d10337819b4197e09f1033a819cc0f2a07910340809a405b60c8500268096c14d202d3037e81c0c0a5a0181037a81c1413de0a1f042e827b4050a09eb04eb8274c139a09e304e4827140cfa09bf00018169c09be0723039781d4c0eb208130452821040d3a00be8001c321404d2070b03868006c111a06e506a680c54015a06d10002828c41856009b061d81a6c10b6000300ec402ce174e070d0385821e40dca0d4d00008222400160a33018a81adc0d6206c7042083ac400a60219026f820f4144e05a70200828c407f200b90054c057c008f02dd0169400ce00360001000281c340e16088900138002c090600cd0446821e40dca0d4d051980c540f1e079303f7813f409120487023f802b40da206730336819a40d020257013480b8404da0265005980b4c008e00a90082824d40d6e06c7036281b0c017206d5026f8210414620721039381cb40e66078104008306410260eff041e800cc195609428054c099c04ca026d013481c340e160879037283534062a06d104448000418e6067f06f5819d40cde066d0335819a4002a0721039381cb40e66077b03c082eb414f20c1904098222c107a015f063a80b2c048200a9008f818ac01f60e748023c00040e1a070b04448002c111a0d4d051980c540906087903f781b440dca025701708033414d2052d01338121c08fe06750337819ac01a600c7007c8030c002a0567039081cb40e66077b03e4829e41832088b00238037e0c56097a8069c1c340e1608890000835340d6e06c7026f821040e5a07330400802bc183100cd838681c2c14660d4d0069803341c8900c7838581c34111a088903f7835340002000b051980c540da20483043c81b9404ae02e10134829a4149a01090296820fc07260eb902b3828c4135e00eb073f833b40f92072f026f402ce05c20269038581c340036088d06a680004000a088900138002c1466031503f7812240da2000902d3816fc146200b300db82104100200c70169802e402120105073f80346015e0842805cc35340d8a06c3004d402ce0e1a070b04448009c0b7e0269000d822341a9a000100028002c146603150241802b40da2083d005981b1c005609790032839120167070d0385820f41112002702d3828c409b605bf026c80b8404d2001b044683534000200050005828cc062a07ef024481b4410820a270400800a400a2083f016980e44058602c103df82dd4066a00af072780412015b0027038581c340036088d000482224000a0001014b806e4036a029900d480a44053608330420820f410f6075903c08002c09c604df05198122400a207ef00564009e0e16070d000d82234001208890002800041a9a067700dc806d4035203190420820f410f60833051381d640f0204e3026f8120c0912048503f7821e40dca00d100598009c1d6e00a3020082ae40ce100b3838681c2c10820d4d005c802cc1dca08428013c1c2c0e1a088d0241821e40dca0485051981fbc0912083d03c0821040eb20a2706a6819dc063206d103c881e3c153e0279043b83aac09e6040101fc8009a01a3070b0386822340dca0a3306a680c640da202dd01368095c051e00a30468819c2004f070b03868223410f206e50519835340da20ab900af839140d620064800dc00240e1a070b04448001400020d4d066181e140036067700dc806d403520be90420820f410f60a2703ac8138c09be0ccf018e816ac1466083305188034408020323021780d2c00ba044d0013401761a9a0771028c801740ce100d1838581c340b560a31051983534063a0be9030d828a40a2a00d1002ec021c007b00cd049a4009e1a9a070d0385820f4105a06cf042081d64144e067705f481e140ec6075d020080c8c085a042f045582024068a08c3041f808b401ca03b3049a8018c004300d301b34006e0e1a070b044481e14000a00010661800241a9a05bb04b28137c0d6e0729039781d6418360c05042081b3c10f601b7060b800840372000b041e828cc15c204e502168006c0ace040301be8112c107e08af047680a34103e0985000cc00f413110009838681c2c111200050000835340cea089100048006401be078502e28017409be0be304b2829ec0e46072f03a982104038a087b0005811fc1466030b0518814e4004e080d03e78341c0b350027838581c3400320d4d0000800141112067504488037c0f0a005d053d800240b8a0be304208071410f6000b051980c2c146204df039781c8c12ca0483043c820a40dc2031502448009c1835) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f50304800320067070d0385820f40f02084102d9801440bd20a33067a8169c1462061502e0818640bda0a2702f9821ec1a9a088d036881834174e040302008350c103a04810246810540826040f0208817dc0bea0609001981794020a018f00cf80b6c190a000d805380a0405aa018700068026a014f05ef03038180c0e16070d0518826540c2e) (ReplayFast.packedGroup 0 0x1b087b0201810041a86081d024081234082a04130207810440bee))))
def a22 : List (Nat × Nat) := [(1,0xdd06a828c0c0059), (4,0x5181800b2056), (6,0x4001fc0f807803901c00de06e02f81560aa03f81f80f907403841ba0d806a03401920a3050022010c08404001fc0fa07803881700ae05202400f003c018), (12,0x14105b01d807c03801b80bc052016), (13,0x78828c0c0059), (16,0xf405a82c814809403e810407a034), (19,0x7c028c0c0059), (25,0x3c010107c83c01c20dd06c03501800a305001e00d20570290120040018), (30,0xa0030010007d02080f807002d), (35,0xa683f010007d03d01b00b803c), (37,0x33c1920af0548280118088), (46,0x28010107883001620a304001fc0fa038), (84,0x7e033010007d03d01b00b8050026811007800c), (86,0x5181e40c0059), (92,0xa303f81f40f6021), (102,0xfc078033014603d), (104,0x1500860420104072035), (111,0x25c0c105481c409e04101f00bc052026)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0xaf87068029e11de096a8006c17a40e1a070b0519833d414620615030c820f40f0208410513817cc0019
def a23 : List (Nat × Nat) := [(6,0x3e01e00e006e02f81560aa03f81f80f907403841ba0d806a028c14008003c01c40ae05202400f003c018), (83,0x5f01f80b5058028c10007d038817006a025), (87,0xbe04a01f80b5054028c10007d03881a00b803501800a404a008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<1926 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<1926 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<1926 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 9, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<1926 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<201) : outRef i%2≠0 ∧ outRef i/2<1926 ∧ newAt (outRef i/2)=i := by
  by_cases he0_2 : i<128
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<201 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<201 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<201 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<201 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<201 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<201 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<201 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<201 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<201 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<201 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<201 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<201 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<201 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<201 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<201 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<201 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<201 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<201 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<201 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<201 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<201 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<201 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<201 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<201 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<201 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<201 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<201 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<201 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<201 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<201 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 6, newAt (1920+i.val)<201 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1926) : newAt i<201 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
      · by_cases he27_29 : i<1856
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
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
