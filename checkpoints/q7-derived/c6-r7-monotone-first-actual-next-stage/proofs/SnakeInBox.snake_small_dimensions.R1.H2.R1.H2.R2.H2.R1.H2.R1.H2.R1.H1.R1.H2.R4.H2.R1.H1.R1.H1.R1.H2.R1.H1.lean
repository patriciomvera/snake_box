import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x39e4557162056917cc5e617bd268499cecf1790ecd13c44f34985260b8e03a20e903a70ea03c80ec8f853df4ead3ab027a3e082773de02763dd8ed90564ec00554eb90550eb70c183090ce43211fa47df23d48ed23c025709548e51fd87ec20087f81fbc7ee04ac128049c7e61f94126 else (if page < 2 then 0x55d13eb322d3c332253da60b93c12de8a9c2c751282a50b422a59124ba62e6cb8f1974223cf4e224089724c090d24a490c2480fa3247cfa2ba5ee8ab9aee3b1e10e8a1e987891e5c83b2028837202482e3ba88065c3ae6ab8e80001958f33195c68f19a46e93e36e69b8e53e9154c554 else 0x78b09412501e21bae6e411edc7bc1c9ef15bae2e8fb9c2e401aa46d21aeeec2ba6ee8eb9bee3f16f45a618306047ea9fa27e82e6eb8f841810a4421766de0776241d30a8829f0a7829d78602970a59e000a55df977e017705d017105b9d97764816d76415ac337d57855dccdd5659962)) else (if page < 5 then (if page < 4 then 0xbc1eec6ba7ee92b9cee433690dc936f8db187c21ef8f5a3d587b61f48f623d790ce3d48e2a192864248e33e8cf186823878e1218f904a198911243a824e43d3290c9c8288ca08b16092903a09c307cbc02efcc1b305cbbd7d10bf92ee4bf83028c092eecc072fda2a7bc5ee4223408c5 else 0x96fa74b62162e6621189962ae2e4620d8989dc58a88b818a4628ef44bcbaf20bc66f08bb1eebcba82e93b9d2e445a021df5ac56845a996985a365f6978a5e457ca1b086cd62357c561c86e264450b9454516e0c150b5456ba09e6e46dd1b648491b4483520c46d520f7d7920ebc7ef18) else (if page < 6 then 0x9a66f5abd52f46bc8af1bbb26ea2ba56e76b91a4206bc5ae96b99ad96b8a446996244d995dab290726246abdab16ab1aae6ac241a988af53bd16f34bcbef1abc26ec8baf6ea1ba52e75b9163c768f1a376869a2d688e3e7980a305636d9da8e9d9b867299d38e919b7672679d675e3a0 else 0xb1d17c35fb17c7ab22a7f543d510591938b51b5476a9c69da427d24148d8cce31cca0a27faae7ab7aadd1f2c87421caabc21c2ab11b645c5113a562959656e9c9272f959e5719c9a5769cae814bd72f5bbd56f47bc8ef1cbb2aebfba8ee96b9dee476dba4686e15b806df5b7c927249a))) else (if page < 10 then (if page < 8 then 0x7732cea71e1c8a7219c7f71eeb84b26eb80b132c9cae06c4db2e2b83b13ec9a6f66b596f4ac3ead52c8dad5ac3ab2b6c3cb22ecb96be1b4bacf1b44b0a2b376d1ec7aace6c24b2aec26b1e2c9d68fda8769f2b18afdab11b1dab14afcac89ac5abf4b1cac87ab5991964fd91a6476af2 else (if page < 9 then 0xad06d8cb51ed8bb51adadb526d8a8fe2b218ffab27b496b24b48ad88b486d24b65ad23b616d20b612d948d923338cfe3348ceed16b44ed12b456d868a6227689e627cab3ecfdab4acfab5d214685221558106052b3cdf977e61fd9b4c5ede7ab1ead7addeb2b421e467911e43b409dcd else 0x9e0277fb1fa785b212d92b12e70d9c567139c4273fb7bede099f267799e2c42b122d6198e663498c6c2cb0cad5197665cf9742c04b4aeb7b94b653794ce53191e6476ad764aead7eb5bb5624b0b56ad99b55a4a6ad86b5cb56e4adad7ad9ab55ed98909eb40ad0ad48ad12b3fb52e462)) else (if page < 12 then (if page < 11 then 0xb34ecd4b35ecd5b362cdab35acd9b36ecdca3968e3a38a8f4a3e28fcb706ccab70adc4a24a891a2428a8a2b2cbab2eedb9b2f2833b6d6811a0127ffa00e801a07a81fb27ac9fb28ade5a086da7b79aca5b6a6de4b8127939e4678d9e3a7a8b24ac919ed6da09d927639d7a75f9de677c else 0x1b886e0092c248091862117d45de1770115122c45c11682340a00261097424a057c13604bce6e02d2fe0bf26fc0bee2fb59f36ba375ad386aa7874aa96051f95a2563921e43e8e49f717dc1e336ee5b2d672162e578944c506140c4ea5208481920547f10fc43690d64314aaf2a9690c) else (if page < 13 then 0x4aed2d57f352d378d8fcf78d25b77709dc13c65dc0967dfc27eda40d87d9f187c5a08b8225ef686261877c1207f5ca127a4a351114ee10c955890e54e84a4b3204a32336ca36177e41d6ad0cff32a5aab328e20a5bcce085b6cdf6378848a18585fb178870c1be06e611585d41c3c6f5 else 0xb516d44b46ed55b552d1cb50acacb14abefb086c37ae86ba0ae72b9bae1ab08acceb50ad6aa84aba6ae8acf6a6aaafaa1bb2beb60ad62b43acc69b0b14eb89adfe9faa7ce9eba9eaa73a9ae9e0aa5ea8faa1e9e1a996a8eaa16a83a9caa69a99e9eaa79e992a56574a5d6a74d9d2a747)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x9c481626d61ac58d0935560f13548a4a0c6831571b0a117de998615c5075ddc1c28044ac31322540d37f9a3e68c7965ee17c643bc600150bab6e5e80f4150a486d05c4e2434764c6ad930565f81fccbe96d8eb485f891392fae1e4aeb2babaeaaba9b4f6d7fb4f2d7eb6b2d68b47ed1e else (if page < 16 then 0xae9cd7012158f93808c5d64c02c19c0202564eea2a64c830e63a432730165018c594e69b1211a9342869914a8879f5625f80897a3a716a1d9bf5c1656b533fa8d2a359fca7a11e0dc9790de50e596c6a17ae5c8b7268a1114fd03b27599037a1d53c229109eb0188fb4e114501b5eba4 else 0x808d2150f104340b9155d4c9043236f1ebb306945a941e4d7a90955a8090f2d00a5954992279f68bc3969e82b9e91157e47d98d7e40758fb97c6037928534863ccd8479b23c1799daeb117d53a172d7e815246f41bdd77242767e1710490971de90a5f9d5630f4c3ff0ef59e8b4b2500)) else (if page < 19 then (if page < 18 then 0x228067e0d308c46899c0785f4dd1a3a26f256903b67b803e959a8332955644368284370a943666a78d995faeaa69414380a0307d01dfd6862934c77005c4b612aa6fca8f1b8294edebca9112190de035e6f2a7a672366d3487d0245ac0dc4782a6490f34eca816e7786cf00540d08895 else 0x30c0cb03300c203480621cae74696b659a3178cd33350c7a7555d54754da9f6a7640b902afdebf76fdcbf6efdabf62fd6bf52fcebf1efc6bf16fc2befafbdbef2fb9bedce70367e546948c2c74f7c2c964f8e8112d560d0dbddfa1250b34580900212b46b80f704e262b079181da5c5) else (if page < 20 then 0xa924286907dbfe0751d71a91e731058425057f474d2db6b2a22a1c7e71d81842d627f6060e7a4a901e013019093a1568b7256e774ae9a6137b0267338b8e2813444cd131405e0139f8f492c1ee0b342c20b0c2cc0b202ce0b002d00b3c202080020b0820204081c1ff08380c903180c4 else 0x432ca330074a7c2a362c32a04b40a70558504320ff32141450d50355566a4d6572a552a8b6545561d57d06056750da13cb857580b50e8b6a2d44c0c0cb48762cb614e16080dea985a16937e7b9a9814e2069a50c2c58769894cf482cb8c322aad1402aa515367805815ee5ac83b39aca))) else (if page < 24 then (if page < 22 then 0x4dc2a78595ab84eca15381392420f018340fa24e070bdb6493f5c2059eca650dfc61e7544c189c6159343b013e75415986da5eb56d682850508b8c6dc14480995b7371a5c957194ee92c8a45650f4a8f8e99b5c6a282686339bfd2a20e80937064b2a25c6b2b4651d6f8828239e0300 else (if page < 23 then 0x7e2a2690a2424292283cf7a983870bd40d90aca11787652330614f3839d0267947e53845b41fc9f529fda8811ea701821c72647c57638b310df40bd08986491d5ca35a2e80a770ae5216dadc4c2cc877d6fc5bf96fea50d7155c1037603501b5957344dd65a6baa8a370a64ed10b9eb3 else 0x188a8f223f643c175ca4497f651e0e2934118697e52d0c4101a2169c45ad95f01ac2665e6a6d2441c44d06f979d63e9108539dc0fa806652371cab3945e6972914d8f796e91b52953c8196806411326f138796f10dd96d39b9a17103be8e1a31d5119b0e701befe7f1852cc86152c173)) else (if page < 26 then (if page < 25 then 0x426105e2df196964cde55426861f9a994c1a29250658897797a945d80461b6d968039218065f04d5953b97c85e08b88cfc7d86b9f427244055fd4c70fed21417ac3ad90ec61c94f47fe94feb756fe05d5103461d538e8071a24389188d357176c0921fde3ed45bde6163e061b4d624c7 else 0xdc0e8339c9ac644f84ec44253dd1005f7e6adc1a9ad889af9e6d1f95dc0af69b44af72a401b1556138811880891b3a1f80d39edd11cabae340501536e446152be1fa12303e45d90fedaabd113117838c51243e312356eb528d4c292cd05d4e280691e8d6ae5ab167c5ada8091b92b7d) else (if page < 27 then 0x1489c3f950148f52d03ba3cbccdc21fda9471343d570f80eb2229a9670015353304cc06a66fbaaca65088fbeb283a1ce8846a2a7d950469789bd2f6444a5915f72bad1368e89997660644a947819c98eb64e562509bc06e9dbd0c244ed2f543901ab60fdbea9f0a6a10fe5bed3dea6a2 else 0xbf8c474431139f39d553935593f1)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3bc0130210112025002a0400027033005800bc07700b80120450010046811a046810200e8066013400d02d011a00c805c04680c501a00e900200f10260007046801904640d800cc0350234067010401802400c8000001f017403900dc0a5032801d014408900e000b0230042031c087 else (if page < 2 then 0xf004b042405b0180093012806f034011a011c0a401b8049010c0fd046811a04680af00c00c4023c11a0004069017c005005011a00ac024044c0fc046801e003c01c00fc0ba0228017018c0640354062015c00c046811a046806503b80ea033403b04680bb026411a004410f01480b2 else 0x6811a017811a04680cf012011a037410500c411a046807c002404f0468044046811a046811a046811a01580e301e4076014c10700180b903500a8046811a046800a046802000d011a04180b104680020164115006c11a02fc104003801601b011a046808b030c11a0468110033809b)) else (if page < 5 then (if page < 4 then 0x46810d046811a04680e604680910468026046011a01c011a00f408000b405402f011a03dc11a046811a046805a04680fa04680a700940cb03b002204680eb01e011a046802104680e401f40c9046811a021811a046811a042811a046811a046811a046811a04680e5046811a0468095 else 0x2e004e046811a04680a901c411a046807501d011a046811a046811a03a003e042009a03fc0d104680d2046810102d409203d4097035804002880db0468073046811a0468111040c11a0388096046811a035c0f6021402800b00df04680be03ec11a046811a046811a03c811a046811a) else (if page < 6 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a03080fe046811a046811a046811a046811a046811a046811a02b411a046811a0468088046809c046811a046811a046811a04680b7030011a046811a else 0x46807a028c11a04680d9046811a0468055046811a046811a046811a046811a0468045027811a00d809d046811a005411a02040ac046811a046811a046811a01ec06b046811a001011a046811a046811a031811a046811a046811a046811a046811a046811a046811a046811a046811a))) else (if page < 10 then (if page < 8 then 0x46811a04680f4046811a046811a046811a046811a046810e046811a02b811a046802904680da046811a046811a03b411a046811a046811a046811a046811a046811a046811a046811a046811a046811a03cc0f904680610468046046811a02f411a046811a046811a046811a046811a else (if page < 9 then 0x46811a01b411a04680de046811a046811604680aa04680dc046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a04680b6046811a046811a046811a046811a046811a046811a034c0a6045c11a046811a046811a046811a046811a046811a else 0x46811a046811a046811a046811a046811a046811a046811a013011a046811a046811a046811a046811a046811a043011a046811a046811a03e011a046811a046811a042c11a046811a046811a046811a046811a046811a046811a046811a046811a04680b3046811a046811a046811a)) else (if page < 12 then (if page < 11 then 0x46811a046811a046811a039c11a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046808e046811a046811a046807f046811a01f811a008c11a046811a030411a046809f046811a046811a046811a046811a046811a046811a else 0x4680a1046811a038411a046811a046811a046811a046811a046811a046811a046811a046811a046811a038011a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a04680f004680ab046811a) else (if page < 13 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a014011a046811a046811a046811a02c011a046811a046811a04680a0046811a046811a046811a01a811a046811a else 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x46811a046811a046811a046811a046811a046811a0468083046811a046811a046811a01c811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a else (if page < 16 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a020811a046811a046811a046811a046811a046811a046811a else 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a)) else (if page < 19 then (if page < 18 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a else 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a) else (if page < 20 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a else 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a))) else (if page < 24 then (if page < 22 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a else (if page < 23 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a else 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a)) else (if page < 26 then (if page < 25 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a else 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a) else (if page < 27 then 0x46811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a046811a else 0xc11a046811a046811a046811a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x4b015806c01e00c005a02a0124b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240066d01e80b401be80b404a00dda02d0158036b407a02d015ed01e80b4057b405a02b012da02b0128037d01680ac04b2a05501a807402c01580880152a05501a807402e0158088015ac05e02d015f602f01680ae521199401a007003001480980480089402a007003001480980480089402a00d003001480980480089402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008d2039014809f480c4052027d202901380979014809c04bb80bc04e007ce037014809f7014809c00f9c05e029013de029013801f701780a404fe80d405a025d405a025002e501a80a404ba80a404a005ca02d0148096d014809400ba80b40520258c026007002000c80580280088c02600b002000c80580280088c02600b0038010006402c0088c02600b00380100064028008b202100c8056c806402e015b205700c805f901b806402f5c06e01900bd700c805c00fb806402e007dc03e01900bd902a806402bc80d40320159502a807402b2a05500c80565406a01900ad501a806402b2a01900a8016a806402a005d4032015002d500e806402ba8074032015e806402a005,0xeb70e530def0d8b0d270cf90ccc0c9e0c6f0c410c130be60bb90b550af10ac30a960a800a1c09b8095408f0088c082807fa07cc079e07710744071606e906bb068e06610634060705d905ac057e0551052404c0045c03f8039403660338030a02dd02af02810254022701f901cc019d016e013f011100e200b400870059002c0000) else (if page < 2 then (0xfc076037017de81f407a02dfa03d0168077e80f406a02df406a02d00efd01e80ec05bf407a03b01afa03b01a80b6e40f203900cf901c80a4033e407203500cf901c80d4053c80d4052019f203901b8067901b80a4033c80dc06a0299b84be6e1299b8467f81dc07e0379b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016b703b80dc02fdc06e02700bf701f80dc02ff80dc04e017ee037019805fb80dc066027fc06e03300bfe037019809e6a12f9a84b66a1299a8466680b401e00e006a0320120052680b403a00f00700350190092680b403a00f00700350190052680b403a00e006a0320120052680b403a00f00700350120052d40ea03500af501a809402bd407a03500afa0350128057a80d4066015ea03501980975019809402bd80dc06a0339784a65e1199701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ebc056027007fe02f015809e5a129968467e81b407a02d9601b007803001680a804800c9602b007803001680a804800c,0xe040dd70da80d7a0d4c0d1f0cf10cc30c960c670c390c0b0bdd0bb00b820b550b280b120afc0ae60ab80a5409f0098c092808f908cb089d08700842081407e707ba07a4078e0778076206fe069a063605d2056e053f051104e304b60488045a042d040003ea03d40370030c02a8024401e0017c014f0122010c00f600c800640000) else (0x35c0ee057023f702b811c02f7c0ae04700bf702b814c08f5509ad542335406a01d00b005502901100295406a01d00b805802a81100295206901c80b405402981080254f0a6d3c26b4f096d3c2534f08cd380dc05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e04600753426f4d097d3425b4d094d342334c06601b00b805002681280194c06601b00b80500268110019b409a04b006cd025811401b9606b026812f5813c09a04bb604f026812e92129a48466900c803401600920460220022900c803401600a00490230022900c803401600a00490220023240d2049022e481a4092047d204902381168c0c60330158090047021001b1c0ae047003e3813c08e007ce04f023801eb813c08e007ce057027811f3812408e007ae049023801f3815c0920479e049023801f3813c092047ae04f024811f140aa045002e2813408a005aa04d0228016a812408a005ca05502481171409a049022cd024811400b5409a049022df81fc07e02ffe03f017807efc07e037017ff01f80dc05ff80dc05e01ffe03f01d80bff80fc076037,0xcc20c930c650c370c090bf30bdd0b790b150ab10a9b0a850a6f0a590a4309df097b0917090108eb08d508bf08a9084507e107b307850756072806fa06e406ce066a060605a205730544051604b204830454042603f803ca039c036e0340031202e402b602870258022a01fc01ce019f01710143011400e600b70089005c002e0000))) else (if page < 5 then (if page < 4 then (0x5842936109bd8425f61096d842536108cd8010006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107081840b20518103081640a3c206102e8166040c205d02ce102e81640a3c206102f8147840c205f02cc081840be059e1030817c0bb840be05d02cef81fc0be057df02f815c09ffc0be057027ef81fc0c205ffe06102f807f0817c09e01ffe06102f813f7c0c205f02bff030817c0af840be057027ff030817c0b7840be05b027f083740c205d8103e81840bbf40ba055026ee81f40c205dfa06102e80770817409a01dfa06102e8137081740aa01dfa06102e8157081740aa04dfa06102e816f081740b604dd903c8164033b20590248067c8164092019d90308164033e40c205900ce102c8124033e40c2059024f902c8154033640aa04900ce102c8154033b205902b8067c81640ae019b20570248067081640ae019b205702a8067081640ae055ab8536ae119ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016,0xc170c010beb0bd50bbf0ba90b930b2f0acb0a670a0309d409a509760947091908ea08bb088c085d082f080007d107a307740746071806ea06bb068d065f0631060305d405a505770548051a04ec04be049004620434040603d803a9037a034c031d02ef02c1029302650237020901da01ac017e0150012200f400de00c800640000) else (0xfe07903b819ff81e40ee073f503a815406bea07d03a8157e81d40aa035fa07503280d7d40f207501afa81e40ea055f207502a80d7c81d40ca035f503e81e40ebf40f207501afd03c81d40abf40ea07301af903a81cc06b710b0dc42ab710a7dc429b710a4dc426f7109adc425f71096dc42537108cdc010007103701b00d00500185c01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187882040e2069f103881b40d3e207103781a7f81bc09e02ffe06f033813ff81bc0d604fef03881bc05fc40de04f017ff03881bc05ffc0e206f027c081f40e206dfa06d02680b7e81b40ca02ded03881b405bda0710368137881b409a02de206d03580b6d212bb403a00f007003481980c8048f206902480a7881a4092029f207103480a748194092029f206903280a7881a40ca029d206702480a7c81a40ce029f20690338127881a40ce029b0853ec214d,0xbec0bbe0b900b610b320b040ad60aa70a780a4a0a1c09ed09bf099109630935091f090908f308dd08c708b1089b0885086f0859084307df077b071706b3064f05eb05870558052904fa04cc049e04700441041303e503b70388035a032c02fd02ce02a00272025c01f801ca019c016e0140011200e400b60088005a002c00160000)) else (if page < 6 then (0x7f03d81dc0df7d0bcdf42e37d0b0df429f7d0a6df426f7d097df425b7d094df42337c07e02000fa07a03a01b00b97c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e01f40f407403601700797c07e02000fa0740360170079f40ea06d02ec081f40ea06dfa07b03a8177e81ec0ea06dfb03f81ec077f607f03d816fec0fe07b035ff03d81cc077f607d03d80efe81ec0d603bfa07b03980eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc855ef2155bc8536f2149bc84def2135bc84bef212dbc84a6f2119bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81d40b3f207903b81a6ec0f603f01e00ee072033015aec0f603c01dc0e406602b00dbdc0fe07701bfb81fc0ee057fe07702b80dff81dc0ce037fe07703980dfdc0f207702bf903b815c06fe40ee06701bfb81fc0f2077fe07903b80dff81e40ee057,0xc6f0c410c2b0c150bff0be90bd30bbd0ba70b910b7b0b650b010a9d0a3909d50971090d08df08b008820854082507f607c70799076a073c070e06e006b20684066e06580642062c0616060005ea05d405be05a80592057c051804b4045003ec0388032402f502c6026201fe01cf01a001720144011600e700b9008b005c002e0000) else (0x1820bd05c82d6f01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f505c82d412bdc0be05802bc1540a60475f02c015e0aa053023805ddc0b005782a814c08e0177782fc15e02fec05e02c015a0aa05200b3b415a08d016f682f415a02ded05e82b411bd00b805802a414c0a40447402e01600a90530290051d20b905480a6e4152089014ef02f814009f04b023803db80bc050027412808c00e6c02e014009904b0220031b00b8050026412808800c6b82dc13e097d704f826412f6e09f04c825f5016809804a8248108014d505a825402b6a09d04a80575416a09d04ada826412a015b504e826412b9c0ae04f023c1140860076602b013808d0450210019900a804c022410c0840044081e40e20618103e81c40c30207d03c8186040fa079038c0410207f038c081fc0e20618103f81e40c30207f03c81c6040fe07d030c081fc0fa0718103f81f40f37f0bedfc2f37f0b8dfc2c37f0a7dfc29b7f09bdfc26b7f097dfc25b7f094dfc2337e04001fc0f4076037017807d7e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfe07f03b817ff81ec0ee05f,0xe690e3a0de40d8e0d380d090cb30c5d0c070bd80b820b530b240af50a9f0a490a1a09eb0995093f08e9089308640835080607b007810752072306f406c5066f061905c3059405650536050704d704a80479044a041b03ec03bd03a70391037b0365034f03390323030d02f702e102cb02b5025101ed0189012500c1005d002e0000)))) else (if page < 10 then (if page < 8 then (0x3341920c5022ea83341920c5c105f02f01700b00500102000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c105e8286020c105e82e70417a0b9050e082f41720b180830417e0b9c105f82e4143820bf05c82c6020c105f82f70417e0bd050e082fc17a0b1c105f82f4173fe0c105f80fffc1820bf04fe082fc15e03fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b78083f41820bdfc05e82e81680ac04e00f3f41820bd01efe830417a09dc105e82b407bfa0c105e82b70417a0ad04ee082f416a03dfd06082f416b820bd05a82770417a0b5056fe830417a0bbc105e82ec15b820bd05d82d6020f906082e7e01720b605a02a0130038f906082e4073820b904c80e7e41820b904cfc83041720a9c105c82a4133f20c105c82d7041720b504ce082e416a0a9f906082e416f820b905b8267041720b7054e082e416e0b5c105f82e416fec0be05c02dc1640a604b5f02e016e0b2053025806dec0be05c02dc1640a601b7b02e016e0b2053025806dec0be05b82c814c09601b7b82e416e097,0xd9e0d6f0d400cea0c930c3c0be50b8e0b5e0b2e0aff0ad00aa00a710a420a1209e309b409850956092708f808c9089a086b083c080d07de07af0780075006fa06cb069c066d063e060f05e005b105820553052404f504c604960440041103e203b303840355032602f702c80299026a023b020c01dd0187013100db0085002f0000) else (if page < 9 then (0x7083741aa09dfd07083741abc20dd06a8337f41ba0db06aee836c1aa0cdfd07083741b7c20dd06d8337841ba0db06afc8364192059f906c8324133f20e106c8167e41c20d904cfc83841b20c9f906c8354133f20d906a8327e41c20d906af083641aa0c9f906c835c193f20e106c835f841b20d7064fc83641ae0d5d906b8354193c20d906b8357841be0d906bfb03781b00d706903180adbc0d806b834818c09602b7b03781b00d706902580adec0d806b834818c09602b7b03781b00d706302580adee0df06b831fdc1ae0d3063ef835c1a60c7f706c835c18fc20dd06c8357d01b80d806a8348188054dc06c03541a40c404a0153d01b80d50690310128054f406e03601aa0c404a0153d41aa0c504afa83741aa0c5f506a834c12bea0d506983176c1ae0d5069ef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf063023809db80d0066832818808c0267603701a00cd0620230099da0cd0658317a81b40cc065830811404aea06d03381960c2045012b6c19e0cb025ed833c19a0cbe806c03401920c60620123601a00c90630310110048e8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41b20c9063eb833c18e047d7064831c08f9e0c9063811f5c19e0c9063ea832418a045,0xef30ec40e950e660e370e080dd90daa0d7b0d4c0d1d0cee0cbf0c900c610c320c030bd40ba50b760b470b180ae90aba0a8b0a3509df0989093308dd08ae087f0850082107f2079c074606f0069a066b063c060d05de05af0559050304ad0457040103d2037c032602f702c80272021c01c60170011a00eb00bc008d005e002f0000) else (0x7e83d41aa075f907a83540ebf20f506a82d7f41f20f503afe83e41ea0b5fd07c83d41ab0007883b81d80e806802c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00387883bc1da0718083c41de0edf107783b41d3fc0f007783a81cc0ae0377803bc1d40e606702b80ddfc0ef075039819c0ae0377883bc19e0afff07883bc15ffe0f1077833ff01e00ed075039019806cfc07803b41d40e405601b3f01da0ea072033015806cf1076833415bfa0f107682b7f41e20ed066fc03c01d20e607203200d1e00e907303901900a80347c03a41cc0e406402a00d1f20f107482a7e41e20e9064c001c20de06e03601a00a0e106f03701b00d00500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1fc0e006f836819c09e02f7f037c1b40d606702780bdfe0df067827ffc1be0d702fff837c1ae09fdf06b833c13ffe0df06b833ffc1be0db02fff837c1b60cfff06f836c1afbe0db06b833f841be09f02fff83841be09fe106f833c13ffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833f841be0db06bfe03741b40d406602700b9fa0dd0668277f41ba0d504efe83741aa0cdfd070837413bc20dd0668277f41c20dd066f083741aa05d,0xf230ef40ec50e960e670e380e090db20d5c0d050cae0c570c280bf80bc90b730b1d0ac70a980a690a3a09e4098e0938090908da08ab085507ff07a9077a074b06f4069e064705f00599054304ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0149011a00eb00bc008d005e002f0000))) else (if page < 12 then (if page < 11 then (0x4041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f9060c041fe0fd060c001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1de0bf03fff83bc1be07fff07b83bc0fffe0f7077837ffc1f60df05fff83ec1de0dfff07d83dc1bf0007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd07682f40fbfa0ed06e81f7f41da0dd05efe83d41ba0bdfd07a83b41bbfa0fb06e82f7f81f60f2075036817407aff07e83ec1b70007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c8364172079f907482e40f3f20e906c82e7e41ea0d905cfc83d41d20b98083e41ea0e9f907b82e40f3f20f70748366020f907b83a7e41ee0f505cfc83dc1ea0d9f907b83d41d30107c83dc1ebfc0f807b83c81cc0d603b7f03e01ee0f207302d80edf00f707903981ac0b603b7f03dc1e40e606b02d80edee0d705b81dffc1ee0d705bfc83dc1ae0b7ff07c83dc0effe0f907b835ff01f00f507903901a8074fc07c03d41e40e405a01d3e01ea0f20720350168074fc07a83c81c80d405a01d3d41aa0b503afe83d416a075,0xee30eb30e830e530e230df30dc30d930d630d330d030cac0c550bfe0bcf0ba00b710b420b130ae40ab50a5e0a0709b009810952092308f408c508960840081107ba0763070d06b6065f0630060105d205a305740544051504e604b604870458042903f903a3034d02f702a102720243021401e501b60160010a00b4005e002f0000) else (0x9e01f007de01f007cf007801ef007801fe00f003c68036680b401b3403a00db403a00db401a00589004c900c8026900c80272009003c7013801e3805c00f3805c00f1c01e0078a025002c500a8016500a80168c047c00bc08ddf890c237e8bcf740b7b698b27f00a303c61828e8c087580a301651824e8c0274608ba3005ff83c41c207f0388187e41e20e103c81c40c3e20e106f81c40c205fff07083740fe06102eff83841ae07f030815fec1e20c903d81c4093f20f106481e40e2049ff070831c0fe061023f8838417e07103080fffc1c20bd03f818407bfe0e105b81fc0c2037f907882bc0f2071017fd832c15e07b02580bfc41c20ad038818405be20c905681c409202de106282b40c2045016f882bc15a07101780b7e41c20a903c8184053ea0e105481d40c2029f107082a40e2061014f8837415207102e80a7c415e0a903880bc053e20ad05481c405a029dd05682a40ba02d014d782b415202f01680a78415209903080a4033960a904c812c0520198083c4182081,0xbd40bb30b930b720b520b330b1e0afd0adc0abc0a9c0a870a660a460a270a0609e509c509a4098309620942092d091d090508ed08d508bd08a50883086e085908370822080d07f807e3079a0751070806bf0676062d05e4059b0552050904c00477042e03e5039c0353030a02c10278022f01e6019d0154010b00c2007900300000)) else (if page < 13 then (0xd604b015fb03580afd81ac097b40d602bee067023e9033809f4819c08fdc0d2067ea065022ed03281174819404ba40ca045ea069032fb02d812ed814c0977c0ba05be2061028f1028812708144093c40a204dc2051026d102681278814409f840a204fa204f024d10278137d80ec067d80cc057f80ec057c4062029e2031016e202d014f101880bf101780a7101780b7080840338404201d8403a019c202100fc201f00cdd00e80376c0b77603b9f00fce8076d80eed8077440a362031a1010d1018d1010e2021a2009a200dc401b080368803f1007c200ff004f80363c01f3c05e00f,0x71806f706d606b50694067306520631061005ef05ce05ad058c056b054a0529050804e704c604a50484046304420421040003df03be039d037d035d033c031b02fb02da02ba029a027902580238021701f701d601c101ac01970182016e015a01450130011b010700f300e000cc00b800a50092007e006b00580047003600210000) else (0x78834419bc20d1066e88334193e20d1067f0834419fa20cf064e8833c19bf60bd05df88304163820b1054e082c415b820b1057d9828eac1474e0a3a5051f08304143820a104ce0828413b820a104fef82fc13f7e09f047ef827c12f7e09f04bee82f413bba09d046ee827412bb40ba04f027012408adb05ded827eec13fb609d9f04ee802c014008e046022344163a20a1b1050e88226c411342089d1046d882368411b1a089d1047d8823e8411f1e0898f046e782bc11f9e09f047d7827c11f9a0ad046e6827411b5a09d046e4826411352099044d1821e8c10bcc0a6033f6073019fb03b81cfd81d40e7dc0ea073,0x77707550733071106ef06cd06ab0689066706450623060105df05ca05b505a0058b056905470525050304e104bf049d047b04590437041503cc03b703a2038d03780363031a030502f002db02c602b1029c02870272025d02480233021e020901f401df01bd019b017901570135011300f100cf00ba00a500840063004200210000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x7e83c41dc0e806802c00e12805401a007003501800a400b7e07f02000fe076037018409e03ebe03f010007d03a01b00c204d01e7f83d81b60d806b835412c056ec058028c11802cb005182300fa03d01ade02c014608c0166e03601aa0d206202d40a9780b005181f40da04dac05181f40da04da303f81f40f6072033019006c0339402a00d003801800bc052007f906a828c132034f1076828c0dbfe0ee06b834019e0c9047013a980cc05181b00b805002500b69c0ee06702c014606e02f014009e046ee058028c09e00fe406a0330190084022009002800c004e806082c01520a60520266e00fd060828c10007103400b3b814608d01776028c11e02ca905181fc0e206fb005182380fe071037ec035c1aa0d005182200e20510247c83a01aa0d0066832418c048df06d828c0a20499401a007003501800b40520260045c02c014603901b80d7b81600a304700bbfc1c20df051826012f0007883b81d00b005181e40e00699403e41e20e901c00c00520260045f02c014608e0174001e20ec06802c00f2069014dc02c01460880147e83c41820b005180b2300a304c01840920380100058011fc0f806b02e014609e04c00db5814609e04c025f5813c09804b824810c05700cdc02c01520a303881a7d01780b505180f4032015b0038014608003e81600aa05000cdf81fc08003f81e40dc06102b80fb841ba0d505d028c13df80f807903901780b805a828c0697807c02000fa079034016006a029b0038010007903081780a0019b803c014608003e81e40dc050f3051f5828f9c147ca0a3fb06d832fec1b60d3df06d832f7c1b60d3df06e836fc41c20d1f10688327841a20c9,0x131312bd125911e81177111410d8108f10530ffd0fb40f780f080ea40e680e390dd60d720cf40cb80c3c0be60b820b530b240ae80a9f0a2f09cc0990091f08d6089a085107e0076f073306cf0693064a05d90576053a04d7048e043803c70356030d029d022c01c80164014f013a0125011000ee00cc00aa00880066004400220000) else (if page < 16 then (0xd6067031c1476007001840bc05802801340960450106082c0146049004f8830414608101b5be2c98278138061010dbe2c9827813801e00e5f02e014609e04c00da52050018008001c00c0044001fe0fd078834019e0cd05801c3f41e20ed0430210099fe0f9060828c06db40c105f82dc1380920457b03581700a304c00dad013007402c00f007003501200800320140047f03e01e40e606b02f816e0b205302580ec036b405401d00d003c01c00d40600290120050011a809c04c025412408402a8066000d806802f41740a305002780c1ac086042015ab810c084017780218108070ce043021009dc00860420182000fd07d03d01e00ea07202f015807c8003f41f40f406d82f00f805d8003f41f40ec06d833417807c8003e41d00d506482e016a078d404302100a9980860420132d010c08401a68033415a0a90500238111f60dd05d02781380920457e83e41e20ec0680324160070c00430210081fc0bf05b00fc05f5808604200b3fc1b40c105f827012408afb06f82fc1380920457e83e41e80f106c0324170078fe07b83580f20779682d007803801a80c8048014fd07083041700b50580103f41c20d806803040c005dfd07083601aa0d006082800c1fc0f004001fc0ec07103701a00bc05001f00c3f819c08003f81d80dc05e028013c08c03e0077403601aa0cd0648220091fa0f106082f01700a00207e83841820bc05c02c0081f20e105c026412c08800c5c413805c01e008003a0140065402181080289804302100316c08604200db2010c0840247f83c41820a30177f02d810007f03b017809e03801b80bc052016f1064828c051f40be05e02ec1640aaa304b806402f6a0b005182740594c06a832418a0a303e818405b4e06b83381920c703701780a004f0076a033018a0a3,0x1474144513c7138b134f130312b7126e121711a6115d112110cb10820feb0f540ebd0e5a0de90dba0d8b0d5c0d2d0cfe0c800c1c0bb80b540b250af60ac70a710a1b09b80989094d091e08c8087f081c07e0077c072606d0066d05d6053f04e90493043d03e703830354032502f602c7028b01f401c5017c014d011100ad002f0000) else (0x1c20dd06d821810804ce106c82e014607103480a7e015008003c81d00d005801c00c005202600452019006803081540a004d02480233019006c03401700b0050026812408800c0045c01e00d105182000d0030017f803301820bd058028c11806c01652019006803081600920460044641c008003081780b00500107c83a01aa0cd0648220091f00a30308164033fa0d5068032414608c03881b405b0007f83f41b60d005182800c10007f83f41a00c105e828c14009e04902280c1fa0da06082f413c0920455c01e00ce04302100e206c034014006002ffd070837410c0840264a015006801b80d406002d014809b901980c804201780b4056022009002800c004bc03e010007903401840ae03801bd8028c0fa071036fb03581700a304c01e40ef7807e83d416a08003c81a00b00388c035c16e0a304b81600700200047f83dc14607903bf883241700a9051fe83740c205df405e02e0146034b805181e40d2049b0038010007d030816009a020f807802e01600a303400a3d81700b2053025810c08401b5c028c0f2071034f603701a00c40518230099c20df05181fc0bf780a304480b3e01ac0b805182580f2036b001fc0f206102e01600a004f0104001de0e807083601a00cf06483101400600245801c008003081780b8058e8068028c13207f030817c0917c07883b417a0a304001f40e805c01e5c02c0146019004f8833c1600a30174b815c03e01800bc05a026012803801bfa0f9060828c0692c05601d40d803501800b402a00cff078835c1a00a302380bc01ffe0f106b83401920a3017803ff41e20c105c028c080034f907883041460288003e41ec0d806a830416a0788003e41820be05802640813405a01d007e03c01c00dc06a02400bc001820bb05c02c0140040f10688304146081fd06a83041700a301a7883441600a301880be5007902480e006e03501800bc05a0290044a01500a303c812407003701800bc0112805400e006a03001680a404c008fe07b835816c0a301bfd03781b80db069032a000d8068030417a0ad051828013c060,0x17a117581702166b15fa156314ff148f142b13c71371133512c5126111c9117310e8109f102e0f980f270eeb0e950e240db30d770d3b0d0c0cd00c940c300bda0b770b3b0ae50aa90a7a0a2409b3091b08c4086107e307a7076b06ed06b1064005dd057a052404e80484042d03af0358031c02d3028a01ff0181011000c7007e0000))) else (if page < 19 then (if page < 18 then (0x46416c07601f00e006e02f014805a5c0ae03f81c406e02f013003b5819007603401780b0057028013c0920160045241ac07602f01600ae04600b5e01f007d03c81d80d005801c4001fe0fd07883a01820bc05781c0081dc0de067832818c04eb0038019808604202000fa06102c0082000ff07d03d81dc0d706781fa000f1076033c1600af0385f81fc08003f81d80e205e01f00bee20a803400e00600290120023a01b00c906303100912805401a007003701780a40117003f81f40e206e034014009a0308c026012a03801a80800320160044001c20de06e03600c1ba0d50308176f00f804001fc0f206802b81240714806401a00b005502681240114806401a00b0050027812400ff009804001e40d005802b80e006e02000c802325188417403ab003800fe07103081600ae0500106a82f01700b50590290069b80cd05e028013a0948003fc1c20dc068027c0c11804c01840ae03801b8064011fe0fd07c83a01ae0d503c5a026012a0920468052680b403e81e407803501480900297007801fc0e206c03401400616f8b2609e04e0084033b80c1056828013a09400e5a02100e804401e00e00480140060027f03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400af107703a01c20c105801c3681820bd05a827812408abf03c41de0df05782000fe07602f00fbfc1e20e106c035c140060e806c035c19e0c90440123681820ba0508248115fe0f107603a01a00b003c81a40531804c01840aa03801a80640111804c01600aa03801a8080032008c105f828c0fe03ff907b828c0fe077ff05c028c0810007703a01a00b005181c3a4146069014dc02c01460690145c01e00c105181f40d00610185801fe0df06782000c205802800831c146049023e0828c0fa071036ca01f20f105c02c01520a605202200700300148098011820bd0518274052025fd076036c1a00cf0668230099f20f505181f40eb820bd05181f407b47021008802400a00300125c11805702600dc05801f00e006002f013006402c0089482d80ec03e01c00dc04c016,0x17df176e170a1673160f15ab152d14e41466140213ab133a12d6128d122911b8114710fd10ce105d0ff90f950efe0ecc0e5b0e050dbc0d650d010cab0c620bf10b8d0b410aeb0a6f09e6095008fa08a4082607d0077a073106c1065d05ec05b00574054504ee04bf0483041f03ae037f03430291024801e501a9016d011600640000) else (0x1290420110048014006002000b4f0420110048014006002000b550420110048014006002000b190420110048014006002000b7f0420110048014006002000b65012408a043021002400a0030012c915a4124012e860f203974238b83a81cc06a03371637683900c9700b2a09e04e00780396f8b2a09e00f5bc2d3827803d6f0b2609c00e67632683080859d0c960c20216723248308085930c460ba01d64830f82e8075bb8d8a0da02d6ec36183680b5bb8d8fbb0d8bb18d3fb10d3bb08d37a78cefa70ceba68ce7930c4b888bf7880bf3878bef840bd37e0ba37d8b9f7a0b83798b7f738b4f7105602a00d806801e00b40520260125801c007f03c81840ae0500107f83841b80cf0608182000ff070837019e0a00305240a00300100038018008be03f010007d03a018409a03c016d3c0a00300100038018008d705f02e016e0b205300da580ac03e81340780300168092fc0fe04001fc0fa07603701980c805e021008803c01c009002afc0fe04001fc0f407602f00be300d505a826012a05801c0080032008d6043021009e049023ff03e81ec0cc06402100d404401e00c805402400abc03e010007d03c81a00b003500cdc01e007f03e81c40d8050017e082f81700b505802b41520a602000a2f80fc04001fc0fa06c03301900b804201e008803c01c009002a520ce03701780a004f023003a500a803400e006a02d0148023f81f40f6066032018408402201080480150007c83a01b00d505c01f40ea035fc05a02000fa074036017007803801a8090029d80dc066832818804cf807803a41cc0e406082e4132068,0x125111ed1189112510c1105d0fea0fb80f930f470f150ec90e970e650e330e010dcf0d9d0d6b0d390d070cd50cbd0ca50c8d0c750c5d0c450c2d0c150bfd0be50bcd0bb50b9d0b850b6d0b550b3d0b250aa70a4309fa09a3094c08db0884082e07ca06fe069a061c05d3053004bf045b03de031202ae024a01c1015000b900700000)) else (if page < 20 then (0xe106f835c1820bd05a82481152805401a007003701800a400f7c07e02000fe07d03a01c40d605cfd07083601ae0d006082f816009204501800814606b83240cc056024011c084006a6033011a06c02e014009a044e106e83541820bf0578248115fc0f007783a81cc0ce03f81c6500a803400c005a0290130016e208602300bc052016003dc01e008003f81c40d0050017c6013005801c006402c014bc03e010007f03c81a00ae03800cdbc2c982781393605b01fc0ec03801b80bc052016fd06082f81700b00500102000c105e02dc1600a002052019009a04201a0094044012006802800d7807c02000fe079034016006e0198003f41f20e806c0354170078b404d02100e804401e00900340140068003fc1f20ee06f02f80fc077fd070837417409e049022b3810c08402b812408fa80b404c025412408402a8067041460990147e021810807cfe04302100fd32097042005fd416a07903ae7032018e0a3f107481a664112048fd07681b68e07203501980c80420114ac0e406a0330190084022b4816807401e00e00480155302d00e803c01c009002a5605a01d00780380120055dc084022009002800c00495810804401200500180094d06d01e80bc05c02d81480957d05d01e807c03c01d80c80550c05002300c004c02000b0038018008003dc40a0030010003801800896814006002000700300112f02800c004000e0060022c2050018008001c00c0045340a00300100038018008bc814006002000700300111902800c004000e0060022fe050018008001c00c0045f40a0030010003801800897821808c02600b003801000794821808c02600b0038010007b0821808c02600b0038010007a7821808c02600b00380100079b821808c02600b0038010007a6821808c02600b00380100078c821808c02600b0038010007be821808c02600b0038010007a4821008802400a00300100059a821008802400a003001000596821008802400a0030010005,0x1670160d15a9153814a1143013cc1369130612a2124b11e71190111f10ed107c10260fcf0f450ed40e700df40d900d3a0cf10c8e0c5f0c300c010bd20ba30b740b520b300b0e0ab70a600a0909b2095b090408ad084907e5075b070406ad065605ff05a8055104fa04a3044c03e80384032002bc025801f40190012c00c800640000) else (0x7c03c010007d03c81d80e206802800d405a029b881f40aa02d00e8066fc0fe04001fc0fa076037015c08402f011007002400a0030013c015007103701b00d005001a80c005a02900cfc03c00fe07903881a00ae05001780a40337c07e02000fe07d03981b00b80559402a00d003501680a40336809c04c025412408401a8067841a00b0056827411c088bf03f810007f03b01c40bc037017dc410804401a80b403200c002ff03c01cc0de068033c19a0c605702380dc04e9602b00fa06c01800b404801daa03500e805c02c015409a019002c6013005802a80e003a01900446013005802b80e003e0190045f81fc08003f81f40ec06e01d80bf841b00d006082f41720ad049023c114060a703380fe05e028013c08c02f8003f41c20db06c035c0c1c20df06782e81380920457e83841b00d006683040c17e07f03bc10007f03b017806e02fbf03f810007f03b017809e037017cb015807203601a80cc04201e00b40520220090030014006b803c00fe07903881a009e030f804c02000f206802b80dc0400190045f01f808003e81e40d805c01a80b7b81c20d7067832411c04ebc03e010007f03e81e40d003701adc01e008003e81c40d0050016de01f007d03c81c40d005501c0066f00f804001e40d005701b8066f00f805c82000fe079034015c0331804c01600aa01d00c80580111804c01600aa035014806402d7807c01e40ec06802a80d4033dc0e106b834019e0c6047013a580ac03881b007803501680a40197104201640880240108064018008002f083541820b504e8232f00f804001e40e806802b80e3841b40d806b83401820bd05c82b412408a0307c030810c08403c7083541780b50500274119b40c206082c0138092047022810c08401772035019808402d0148094044012005001bf41c20d506803241820a003046013005702a80dc06a0198c02600b005701b80d4032014fc07c03901b80d806a831016809403a01525c0ce057021810807101f00bc04d7807c02000f206802a80d40337807c02000f207603a01a00337807c02000fe079034015c052019bc03e010007d03c81d80d0035014de01f008003e81e40d00550148066e20e603f81b80d006702300dc053fc0f807b83c81cc0b603f80de580ac03e81b006a03001680a4019e80b805a828c128034be03f01ba08003e81d00e204d01e5f01f808003e81d00d805c01680ac04b7c07e02000fe07d036016c0aa03c,0x1ba71b101ac619fa196318d91868181117ae175816e7168315ec1588151714b3144f13de135412f01299124311ed117c110b104c0fe80f6b0efa0ea40e330dcf0d5e0cfa0c890c250bc10b5d0afa0a890a0b09c2095e08c7088b083507ab072206bf06680604057a050904a5044103d0035f02ee027d021a01a9016000ef00710000)))) else (if page < 24 then (if page < 22 then (0xa403200d0058028012402a005a403200d005802b8140092007f707703781ae0d006782f814009f0275f82f80fe07e02000fe07d03981b80d803e01e5c00fe07d03881b80d005001800b7b81b60d0067831811c04eec06d834019a0c404601325c12c05702b00dc06c01f00f006002f01680aa500a803400d40600290130022f80fc04001fc0fa07303600f006b2805401a006e03501780a4011fe0fd070837c1a00c105e82481140608003f41c20df06783041700b004902280817e07f01fc0fa07303881b80ae03e8003e41c20dc06802640c10006d03041780af050027012408a0205c01e008003f81c40d804f0187002a010007903401840bc05001c00c005202600cf0026010006102b813c07003700c8022e00f107782000e206c03400373a17ec184042e806803241880880308164033fe0f1074033c182070f807802000fe07903b01c40d005802800e005fe00ae05401fc0f207102800dc05e0298c02600ae0350148080032005ddc62306102740857e07f02000fe07d037015c07602fbf03f810007f03d01b80ae03ef906a83341920c60440122fc0fe04001fc0fa06e02d815c07d2e05701b807c03001780a400f2805401a006a030014806400bfc0f0070830818207f03401800a00480200066320fe03f81f40ec06e02f00fb841b00d00608218108071036818005b29043015c08c02f014806400f7e07f01fc0fa076037017807dfa0f906082e015a0a00207c83841820b70578102000c105b82d415a0a00205f01f80dd04001f40e204d01a80cc04b5406a01f40b805802a811006a019e106e83500fa05da603841ba0cc064831410c084038814005b2805b02a010c08403400bc0520198003e41e80d805c01fc0ee057bf03f810007f038819c0bc05701f6ee31183080b404201d4a015006801b80c0052019003fb03681ae0c105c02dc16a0b00530280138092045010006d0007e83841b00d706803041600af04902280c0040f005402000fe071034014006e02f0148066580ac03881340780300168092000e106c035c1a00bd05d028012408a0305702a00fe06e03400dc06002f014806401d2805401a006e02f0148066000c105c02dc15e0a00204a015008604201a006a02d00cc001c20d806b833c140060fe07c03c01840680300140090040a703380dc05e028013c04e0079704b015c0ac03701b007c03001780b40540248c02600b003800c805801e008,0x1b7c1b181ab41a37199f192e18d8188217ea1786171516b1163415a9153814e1146313ff135b12de127a124811e5119c1105108810240fe50f740f100eba0e490de50d810cea0c860c090ba50b410aeb0aa20a4b09cd095c09200895082407c0074f0703069f05e1053c04b2044e03c3033902e2028b022701d0016000fc00640000) else (if page < 23 then (0xa603541980c906282b010c06c02801340959a0c906282180a92e05701b808e03e01800bc00f2e05701b808e03e01800bc01c007ee068033c18c08e03f81840bf2807883a419203801800a404c008f106c03241880a90440122900e906401e40a0049023006401161028013405a02901000380111902200d4052014006002000b3006102c013c07003000c805001c00c0044001fe0f607703781b60cf06301f809d6007001fc0fa06102e01600ae050fd07c83041700ad05482800fa029aa035013408403a015808802400d005001b3815c06e02f014009e04601f00c005e0269401e409203701780a404929043015c09202f014806400ffe0f1070836019e0a00307f83f41c20d706a82800c17807c01fc0f20760388160070029d604301780b0057029011804c016007002000f0007c83d81b00d505b82d40f10007083781ae0d506802e813c092046822bfc1fa0fb04f027012408abc03e010007f03e81e40b005702a80a6000f107403041700b005682340e00408c821809e04901b809803200e004001fe41c20c105e02e0160040dc06c03541a40c405a02701300920420150029d00d806a83401920880240116f00f803e81e40d006102c00d40331804c01e40c205501a80640116808403a011007803801a809002800c0040016e2086027812406e02900b002000f1904f017807c037010007c03200e9a02d007803801b80d404e02400b8052c209e02f013c07c037010007c0330007f83e41dc0d706082f817a0ad04902280fd8807203501980c805402601140840220024001b40c105b82d41600a004902280810007083701b60cf0500182fc0fe04001fc0ec06e02d80fa000ff06082f01600a004f8102f00f803e81e40e206802c00d40330007883401680b005602a00fa07901e00e006a02d01480840290006f83681ac0ce06082f01600af050024811407f02f0103e41c20d806803041520a004902280c00408003841b00d006082e01600a004902280c0040ff070836019e0c10500182000ff06082dc1520a00207f83f41ec0e106f03741820b0050024811407e0205702a00fe06e01c00dc05e0290120086500a803b80e006e030014809002e008a703380f606e02f016c0a004f0077f03e01be08003f81e40e805802780e006e02fbc03e00fe07d03c81a00b0035014ff03c00fe07d03b01c40d005e02780f80617f07e02000fa07a03a0170079f80e106e83681a80cc04e01f6000fd07083741b40c105c02dc14009e0490228081f20e106f03401820a004c8182f20c803401600a00490230023e41e20d80648310110048,0x1d6c1ce11ca51c411bd01b6d1afc1aa61a3519d1196d18e3186517f4178416fa1670161915b5155f150914981401139d131212bc123e11c0114210ec10550ff20f810f1d0e860e150da40d260cb50c1d0b930b150abe0a5a09f6098508b907fa077006d80682062b0587050a048c041b038403130289022501c2011d00ba00560000) else (0x3841a20c10518037f81f80fb05181ffe01ac0c105180d803e017d404302100fa06102ec6013007903080a4032016006d801c008003081780ae0500100067e41d2071034c001f20e106b833c1400608c03581820a304c01e406c01f0046082f417608604200b2e00f0060828c13208003c818001bf80f805e02e0146034ff07c830414603901b8066300ff07c8304146098030815c06e0089702b814607f03880dc05200eb803c01600a3043021010007f03881a00a0030bc03e010007903b0184092038014e0828c0f203901bd181fc0fa07b00f007000c004b083e41820a3027812405e02900c801fe41820a304302100f80348003e41e20ee06482c01460709702b810c084037013c07c03701800a6900c8062828c10c08403401840b0008b7c0a304e021810803500c805400de80b8051825010c08401a7c835c1700a304b02181080369703fc1e20ef051821810803e01b80c0053820b1043021005d700a304302100fc040da06082fc16e0b504c825412408aed0568218108071036d801fe0df067821810808002c01400417807083641920c2043021010007d03880a4033fe0fd07083781a00cd0500183fc1bc0d006783181600a304701c40df6006f835c19e0c9062821810808003e81c4040019b0038010007f030817009e020f907403601ae0d0064825c12808604201f40c205d02a0122d813c09804b824810c084f1058028c10c08402700baf810107b03a01b00c206082e010c08404001e00c204d01a80b65c0ae01d80dc06002f016809801dc80d4066032010806600a0030012300b404c021810807903081540110007883a019e0b005781c3280f6072033019009c04b021008ab81580a8018c6013006102a80dc06a0190045301e20ed056817009a044018c001e20e806682c015a070ff070833c18c0af02746013003801a80800320160040017fc1fa0f6077037817c07e8003fc1f40f606f02bc0fdfe0b005782a814c08e0177e83c41d00d006682c01020708003f41e20e80680334160070c405d1f907a03c41c20d806482e00f1b60d7067833418c08e0274b015807d03880c005a02400ec6413807d03080d403a0190067403401920c6044013408a005,0x190a18ce1892183c17f3178f171e16ef1698162715de156d152414ce145013ec135412e312a7124411c61170110c108e10100f9d0f470ee40e590e1d0dd40d640d1b0c9d0c050ba20b250a800a1c095e090808b207e6077507060695063e05ce059f053b04d70480043703c60370031902c3026001fc01e40181012b00c700630000))) else (if page < 26 then (if page < 25 then (0x7c828c142028f9058028c110028c105c828c072019bf03f810007f03e81cc0bc03e01bfc835c14609901b7403601ae0c9044021810804e0247c83241600a30145c01600a304001f40e206e0340037c41de0a3037d8028c11c07103780bbf01f20f507903901a80b405181f7fc1f20d806b83401460a00306b83241620a303881bc05ff20a30308164092034f9074035419a0a30440122300a304c0160070016006f882c014600d002df81fc0f1058028c10007d035817807de20a303c81a40cb1807b035c1700b7059029814605801c00d80400088c035416a0a304a816007000db005181e40e2069fd058028c11802cee05f028c05de20a303c81c40d3820a300f8036d010c08403c81d40ab0007c828c14007f02f807fe41820a303881a4093f20c906082a4147f20e8060828c051f80cc04302100c205dbf03f814608003c817809e037017ff83041600a303780ba500c1058828c0d003801b80a4011f20d5066828c13207103480a7041620a303f80e006e0350148036500a801c00dc06002f01480900119808604201f40c205d8003601aa0c105182780c000d8003601aa0cd060828c0c1aa0a304a806402b0006e03601a00c10518182000e106f036c1b00d00668283e41b00d006082e01600a0049022810c08403001026c12805b02a007c03801b80d405202600b005401b1807f83f41d00c105182600f006101c00dc01100060828c10207f034818401bfe0b0055029811c08604200ba000f907b03a01ba0d806a83140f12e06082c414607f01b80a401d1805182600b003801b808003e008fd07883b41820a3006e082d414608c0165801fe0d706082a014608002f00e006c03500c80369c0ce05181b80bc05d016009c03800d0025a021810805500c8057841b20a303c8166f00f8070836414608003f81d00b0038014f0836410c08402b0123f81f00d606082f814609e03f80db7c1ba0d806082f016e0a304f01fc0c000dc105e028c11802cfe06e83681b00d006683041780b705182780fe060,0x170316d41698165c15eb15af153f150314921463141a13aa134712f112a8125211fb11bf1141110510600ffc0fc00f840f550f190eea0ea10e4a0e010dc50d890d400ccf0c860c150bb20b420ad10a880a2409cd0991093a08d60832078d06f50691062e05bd055904e8049f046303be033302ea02ae022301da016a00e000a40000) else (0x5a02a00e806802a80f006a03001480900320089604001f80ec06803101700b405802b01460a003e810006002d0124b02000f106802f41600a303f81bc07803001780b404e024be03f01e20bd058028c11808003a018409a03cbf84001f80f107683a01820bd05182000fe07403801980c806101a80a6540aa03500e806e02b014809c04400a9703fc1e20ef06082fc14608604200dc060029fc066028c10007403081700aa04901e00b7381900a303f81a00bc05802b814009202f0046b032018e0a3024d842000fe07e03c41a00bd058028c10007603a01780b803e01e59409402a012408a04302100d003001680a404c012005001bc41c20d806b835419a0c105e82d41460a0d506082d41460990240062e014609903f81e40ef7807c02000f207603a01600530005e02e01600a304c01000692806082e416a0a303400bc0330007c83b01700b0054828c0e12807f83e41e20c105c828c0d002f00cca01fe0f906082e414606801780a40334c07882c014607d03601900c2054028012006a029012803000d7007801fc0e206c030814006002ffd07603041600a3016594051806401365012408a043021003e01900b8048014004a703a01b00d7068033819208803701780a004f024003b2010c0840308146300f905182600b0038010007c02e008e806b83541a00c90630310091650146029004f03051eee2ca828c03f4606102880a2c00ff07c83601ae0d005002000c205e02c0140041e20a300c8026c014606102880bb3810c0840308147041720b70518026500ff078833c1920c105c82c014607001680a4011820b9043021006c034fd07c83041460310146a028c13809804afe8304146031014c601c20d906082a4146019004c601820b9054828c13004900f8023841b00c104302100e206d03000b6500b4054021810806801c00b4052008f906082e4146009b0051821810807103780c6c014608604201c40de04e0176782c014607103780bb3c1920c105182640e206f0307402c01460880147883341600a30165182500a803400e005400c0049a02d014607d03c80f005a02900a5c01f20f006c035c1600a304001fc0fa0600185c01e00b005182000fe07d02800c2e00f0058028c11c080036013c0617007803841a20a304001b00610007c83d81d00dd06c03541a6078f1051807c01ff20f105b82a41460a1,0x1acf1a38195f18a01808172216a4160c158214eb14af13e313221298124211f91195113110cd10690feb0f6d0ea10e300de70db50d280c760c3a0bbc0b590b270b0f0add0aae0a0909da099e096209260881083807ef07b30777071306a2063205b40578052204bf0476041303d7039b033802c7022f01be014d00e9007800490000)) else (if page < 27 then (0x2e20fe07c82e014609904001f40dc06102f014007e03001780a401c00cfd0518264081fe0fd06f83741a00c10518182000fd06d02f81460a002000bafc0fe07803381820a304001fc0ec05e0177802c01500a304001fc0d005001c00a4048008f005402000e206e034014006e03501680a404dfc0c105182000ec06e03081780a003001780a403f7107c82e014609e030817806c02f00f805b10828c13a05a01d4001fa0da05c02dc1600a305001025006801b80d406002f01680a4011e20a304c8102520f1058028c10804401200500100059b02d807603801b80d405e02600b59505d028c13803afd06c035c1a00be058028c0c0040be058028c13e02eddc59506102e814609e021007b2616541fe0c105f80e803d930b7e0ba01d5fa2dfd9505d028c13c09cfd07883601aa0a305001836414609902cfd03681820af056828c13c09cfc07882f41600ac051823010007403081340780300127e03c41ba0d806a83041580a304782000e806001e00c00490007e03c41b00d506802f41600a304681e40d2048014ef035c17c0a004f826411de20de06c0304146060fe06702000fe07602f014009e04601f00bc01de80d806b835418e0c404b82500a97c078830414608c04001d00c203c0167883441600a301880a7a11bb41d40e607201a80cc064fc07c03041780a304c80d2b4028f901a80cc064030816808403a01100840380120054b01fa0f1076830414603c0180092000f107703401600a303e81b6000f107702c0146079034cb02000fd07883401820a303c81a4078035014f882f81460a002000f406a02e9703bc17e06e01f00c005e0260077f03e01e40e605f02e016e0b2053028c0ec036d705f02e01460368003c41d80d0058028c0fe06f017ca00d003801780a4048007be04001f80f106802c014608003f81d00de06603200f005e0060027a030414609903e81e40eb2c076830417a0a303e81b00d405a01e00e806a02e01680a6f00f807883b81a00b005182000ec05801a80a6f80f106082f414608c04001d00c203c016594094832015c0a303701a00b0055028012407c03001780a6ca02481140860420154092045009002800d820bd05180f406b0007703741b60c605c02c01460a00270102000f907a036017e0b805b825c0f1e20d1058028c0fe06f9403681820bf054028c13806801a80a40110007a03841b80d806803101700b005182800a8040b6043021005e029013c001e20e8060828c0fe06f,0x1c061b201af11a8e1a2a199f1908187117cd174217031692162115f21574150314c41454141813b213591327130f12d0127a124b11e8113710790fc70f710f280e910e210da30d5a0cf40c9e0c860be30b720b0e0ab70a1f09bc094b08b40878080707b006d7068105c2052a049f03de03510315028a021901d0014500a000570000) else (0xbcc5930b884b813809904b821810807203701a80c806102e01680a004702100f807803a01800bc05a02601280880280120070028010007f9058028c132068028010006e02d004ca01f20f006082c014608003701a00a003701a80bc05a029f9058028c132068028010005c02db883601aa0b805a028013207703a01a007803701a80c0052024fe07802f81600a30175801f20e0051826410007d0280124068020f906882c0146099034014008002d,0x57403bc033f02800210014400fb00700000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1736 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<12260 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<12260 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<12260 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<12260 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<12260 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<12260 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<12260 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<12260 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<12260 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<12260 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<12260 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<12260 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<12260 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<12260 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<12260 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<12260 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12260 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12260 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12260 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12260 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12260 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12260 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12260 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12260 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12260 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12260 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12260 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 8, refAt (1728+i.val)<12260 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1736) : refAt i<12260 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<12260, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1736) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<12260, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1736
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x891066982f1c1915008b834581a340b8a0a2903c9811b4074209bf04e581c5c0e2207d302be81c0415c60539020682224086205048009c1a2c0d1a0d6703eb81ef41afa09cb0448827340c8a001302e380cdc04aa00e9004581f1414220a7f016080a9e0ca6065d017f8091a011700e9012a81a340d160d7d04e58359c0fae001302e380cdc0f7a089104e681914198205d102df816f40b7605b901cc8173c113e09c901d180c8c05820253012880a9c17ba079503118228c079a03cf03ec808b41582035700458297c12ea0cbf00344188e0d16068d03ca81c5c0e2606e70371834920b130481055440e8e139a068b034681f5c0c8a023f0123829340cba02ff83ea8325c0f2500e9812a8004c0b8e0d7d06b381a2c0d1a07bd007481f140732089f06718272201d3068d034581f4c139607d702e380cdc112209cd0322800c401f20269007480e7405fa02ad015780b04149202e705f5808fc048e0079030a8194c05fe090b03ea827240b12092c81cec171c139a00e9034681a2c1396026903e981f5c066e0891032281b740e3a035705168353c139207db02b981254097608df037e8321c0f8e0393817d8281204ab068d0345835f413960d6703eb8004c0b8e033703de82244139a0645044b80bec0582024f012a8188c1392089f01c980e640746039d03ca81f1410ba0031007c809a40f370a1103b2c03140169062382e381a340d1609cb04e680d5c0f8a0d3701cc803f419c605cf016f83384142a01af00cd8181e19ca07c882e7c27141a35035782e3827340d1a068b05088291419c6012981c981e52011709cd0019817b40d1a068b04e581f141a6e03b1007e801e20027068b03468359c0fae07bd06be8272c112209cd0322816fc0b7a05bb02dc80e84113e09c90195804a40dd206ed037581f64045a024701918093c04a20357032f8004c0f2a0c7703ed8071c159209ed04e380d441ade006906618173c12ea05ed0019827bc170a007d043c8022c158505cf81298093c0d16068d03ec801040bf20ac1002c8024c00d60d7e8034c170c0b8a0cc102e88255412a2094b04b1825140b9e093d049b825a4126a05cd04a182b2c153e062304b54004e0d16068d03eb8197c139a064504e582244065606e903ec808b4048e0253012780bec0dda03a102e1816f40b7205d5060d800fc020e06050303818240bfa05f906b980164012a09ef03e281d9400c2006903e4806bc140202df045d822240c4e079b00098281a06af068b034681ef4139a0d6703eb819141afa09cb044880e84113e09c90195804a40dd207d901168091c04a6024f019181bb40d7606dd02e1816f40b7205d503e982c1410760357060d800fc020e0c7905368181c0bf20059004a827bc051e0035042d40d5e0d1a068b03e9804a40d7607bd036e82c140afa0ae3038380e841afa09cb02df816ec0dce06e103ca80d5c01f200fd03e280df4178603f881abc1a2c0d1a079503de835f4139603a1044f827341ace07d70322822441392032b009481ba40fb2022d012380c8c0fa606bb036e82c14107609ed01a8831dc0fb6057d057181c1c08d202510375816fc0b7606e7037080d5c07f20c0503f4828cc0d96037d03e240d5e0d16068d03ca80944064609c9037481f64045a06eb037680cac1122064502e1816fc0b7a05bb02dc817540dce06e301ef822cc070e07c50450800c414660b850498817b400820a7a814ec1c1c0d1a068b03e982724112205bf02dd8184c0c1a0653032c82f8c0faa07c703ca81274180200fd0459828cc0f890129834581a341ace07d70094818840cbe03448094c1a2c0d1a0d6703eb835f4139607bd01d08227c1392032b0448827340c8a06dd046080bec0646026106c083624045a0345009481e5418ee07db00e382b2406ae09ed0501821e40c6e01b7007d807c403e602df02be80a7411120d0b040b4280e035602c5018380b8c021a00fd01fd427b60d16068d03ca827240dce06e301c480e1411fb08a3045082ad210f305c502e1833040ba20a9f04a181734126a068b034681e540b7e05bd069a825cc0b9209c701a8835bc0eaf096703fa8172c1ada0b8a8348c1a340d1609cb04e480984031207c903b28071c045a0323017d80cac0c8a05c302de816e40baa01f1016f80b8c0c1e06090319818dc04ea0d7f0550822e2031301af00c482d9a06af068d03458353c08d2046505fc820c2068b068b034681ef4074206dd03e9811a4184d0129834581a341ace07d703de80e84113e09c904e6819141afa09cb04488230404c2025306c480cac049e022d06c580d140f26035706c681d940f9207c500838096405f605bf02de834d412e605c90499824e4127e05c502e1816ec0b720717038a81c4c0e2201af043c8319414ea07c7009f804f412e20893008b804540d2200fd01d98280405c602c301638358412b6097504af8235c15fa0ac100948251c0faa07db04b7825340d3a096d05c38255a0d23068d034580d140f260d8d03de827341ace07d706be8272c0742089f04e480cac0c8a089104608093c1b12022d06c581f14020e003f01298098405f606dd037381b8c0dc20b4701f980dec1b06088902968182405be0757004c801a400b10357834681a2c0f8a07bd04e6800fc1ace07d706be8272c0742089f04e480cac0dba081301d5815f407f60d8301e480d1e0c1208fc81a2c36340d1a068b03de827341ace07d706be8272c0742089f04e480cac0c8a089104608093c1b12022d06c581d940f9207c50083800fc1b020253017d81b740dce06e103488311408da0a97002c827bc06b2035701a280d1c184e01af04f680eac07f6037b01e4822241406009484f6c0bec0d1a068b04e5806bc14ea025302df816f40b7605b904f6803d400d20d61004c8363e0bf209748613c1a2c0d1a07bd02df816ec184d09ed834681a2c139602fb05008271c006a025302df816f41a6a097302e181714198205d104aa825441296096302dd816e40baa01af017180b0c058e0d6104ae825d4128605f904f6817341b1d) (ReplayFast.packedGroup 2 0x213051480e84113e09c90116819141afa09cb007480c8c0cbe032b010680814112205c302de816e40baa0a6d048e82ad418ee08b9008681f6c036e081702be81a4205ff01c305014095601f209cd001881a2c0d1a09c90195822440c8a05c302de816e40baa06bb037481bac105e07d9051982e14123a0c4d045c403a60d16068d03eb8197c0656))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5c50109828a40742089f04e4820bc0cbe0d7d04e580cac0c8a022d06b880e62105f068d034581e4c0396082f02e7c1bd40fa90399834581a340f7a05c504e68359c0fae) (ReplayFast.packedGroup 0 0xe66139a089b06b381f5c042a))))
def a0 : List (Nat × Nat) := [(9,0xa304c81a008002d), (52,0x595051827807401e), (69,0xfc07403041680a304c81e00c0048), (116,0xb803c01820a303f81f40c2030), (148,0x1820b904c8218108036), (196,0xb003800fe07d030815c0aa050), (298,0x17e09603f81d00c1058828c13207d03b01c40cc064030812006a02d), (334,0x12e09603f81be0dd06c03401820ae056028c0fa071030014405a029), (339,0x2e00f0060828c13208604202000e206c03401800a2030), (383,0x2fc17c07f03f01820b8058028010007f03e81b80d806102d810005e02d), (418,0x3e41a00b005182640c0040), (419,0x9702b80fe07101b80bc04c021), (427,0x2f00f8060828c13208003f81f40d0035), (457,0x17107e037410007d03a01c409a03c), (460,0x6082c014609904302100ec069030810007802f), (462,0x5e01f80f807803041460990340180078035), (465,0x5c01e00c1051826410007f03c81b00d0060), (708,0x7083740fa05d), (743,0xd1064821810804e), (771,0xc105a828c1320860420150090018), (785,0x3f81f00be05c028c0ec036), (840,0x17107f03f01f20e005c028c13207103601840b805702800f005e029), (939,0x5be2d3964c14609e02d00e803c01c), (946,0x2680b403b81d007803801b80d404e024), (973,0xbc04d01f00b404001f40f207403400f007003701a80a404e024), (1047,0x3a014609903f81840be048), (1084,0x17107c82e014609904b81840bc05a01d00d805e01c), (1150,0x5f81fc0f907b830417e0a303f81f40dc05e), (1270,0x5f81fc0f906082e014609603e81b80bc036), (1555,0xf906c03401700b005182800c0040), (1735,0xb28092045021810802f009003c014004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64506be8272c1122001303dc81bac01ea008b02e38084c066e019b011f8225c054d019b834681a2c0f7a0d6706be8272c0fae0891000981ee40dd600f504438022c076207c5013a81f1c0b8e0269019b8273404260713038880bec058202df038e80d5c073a01af06a78066c139207c903c9826fc113e090103d1409d60d1a068b04e58171c04d207d7019b8273404260891032281964047e02fb016080b7c0366039c807ac1a2c0d1a07b9038a81c440dca06e103b880db401c30697026b4022e0d16068d03de8359c139a07d70322835f4139603a1044f82724011600e901298093c04c20323017d8197c0656001303dc81bac112205bf02de834d412e605c90499824e4127e0cc102e8817140b8605b9038b81c540e26071102ea81b94110e03b101d680ee40f8a0aed04b8803d40b0a07c9023280d4c07c60d850116809d406a200e105368041c007e028f018380b14058602c7054f825bc1ac2095b04a18330c12be05cd04a3824d4129a039904dc825b400ce0957004c81b140c1205fd03fa806dc03e1039983228083406b30039002e40d460d16068d04e4808b40646065f04e580cac0742089104e6816fc0b760795063b827b406a207db036482b240d22062d00db821e204eb068b034681ef41ace09cd03eb819141afa09cb01d08227c1392008b00748094c038e01cb03ed81f5418ee0275030181a7417c50275834581a340f7a03a1044f82724011601c703ed831dc039607d500e88359c0fae001303dc81bac1afa09cb044880cac139a0645007480bec110e03b103e2816140f92046501a980f8c1b0a022d057680ee4075a025b032f82ff40dba05bf02dd835140d92047703e3821cc036605f5035780b7c05c60153013a80c0408320399031b40d4e0d16068d03de80e84113e09c9000981ee40dd608170451835f413960d6703eb822440656008b04e68191401d202fb044380ec40f8a058503e482bb4077203ad01278096c0646065f036e816fc0b7607150388817dc0f8e04d70439806cc0ea205f5035781aa405be02e300a98222404d20275048380b1c0a7e089b06b0822841986074d055a8071c039601d103ed81f5418ee0637020c81b241a0e035302c180d620c6f068b034681f540b86071302ea810a4174604090506417de0d16068d03de80e84113e09c9000981ee40dd608170451835f413960d6703eb822440656008b04e68191401d202fb044380ec40f8a058503e480ee4075a024f019182ff4187205f70444809a40a7e08a1036880b1c1ac20cc3034780c14161a06368347c27340dba05bf02dd81a340d1601c700e5807440fb607d50379811dc0d920d07036a81a3c0f850477823b810ac082f0417040141b460d16068d04e480c24061601cb031bc08b4193505f7834581a340f7a03a1044f82724002607b903758205c11460d7d04e58359c0fae089101958022c139a0645007480bec110e03b103e2816140f9203b901d680c8c0cbe06dd02df816f41a6a09730660817440b8a05c302dd816e405be02e700db806ac058e0965054f835840b9609430661824ec0b9a0941049a8234c12c2094904a7825640d8a07f703fa83134189209a70301817f40bee07d90636825d4151a0ab5001b8361c0f29058580d7811a604ee02de807ac1a340d1607bd000981ee4076207c501dc80eb41afa09cb04438359c139a07d7032280e84113e09c90045803a404ba0323017d80cac0dd60891036e816fc0b76046902be8205c114600f5037e80d14098201d1052b81b5c022607d5036481e4c137e022b024881f6c0ffe0ac502368147e15460ab48236c1a340d1609cb038b81c4418d50345834681a2c139601bf023d80b7c04ee07c88089c1a2c0d1a07d7032f827240b7e05bb038a81c4c03a20a57036b81f5413e206c9011581d6c0922091900af403d60d16068d03de8004c0f7206eb02be8205c08d203b103e280eb41afa09cb04438359c139a07d7032280e84113e09c90045803a404b602fb032f80cac112206dd038981c440f8e087300d9817d40d5e06a9016f8054411120269013b814e40f92089b007a81e4c0992011302c2834140f3a06d10390403d60d16068d03de82734002607b901d680ee40742089f04e4835f413960d6703eb80cac110e06450045803a405f6089103e3806cc05c602c706b08330c05be088902be811a4076207c50134814e41136027703e48197c04b606eb0439817d402a206af040b8093c0dba0c4502008341c08e20d048045c1a2c0d1a07bd01d08004c0f7206eb06b381f5c1afa09cb044881f4c068a06fd05a381abc10e50013834581a341ace07d703de827340dba05c502df816ec0e2e071300098226c04260215051481e4c137e03a102368227c1392008b007a81f4c0afa0701025c812ec0a7607cb02068103c0e0e0445045081e040a2e07ff024e80fe611660c00807ac022c0d16068d06b381f5c1afa09cb03de81714139a00130109828a40742089f04e480cac042a07930236826fc041a0205044d822440c8a06dd032f803a4105e02fb01918098401ea08a1029e8147c0a7208890282803f407e603f903748228c11d607d8828fc1a340d1609cb02e1816f40b7205d502be8147c01f602e30484807c20c670633031b822da0a7b068b03468171404260a2900d7806cc10b607c88282c1a340d1609cb016f8249c035e025583e38318c0f9100fb807c803f4109100f5832f81a340d1609cb0195817141452089102e1816f40b7205d5029d814f40afa0889027d81f24035e0a75016f827ec05d201f1007a803ec058a0d328045c1a2c0d1a0d6703eb835f4139607bd02e28273400260213051480e84113e09c90195808540f26046d044d819140e2e071103e28022c01d202fb012a822840a76053d05d6822240a0a085b861c81f1a04ab068b034681ef4139a0013044d8359c0fae021502e28084c145203a1044f827241afa008b041781914139600e9012880c8c0f8a00f9019580834040a025501cc836141aee08a3064c80c120733068b034680e640f79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33704488004c0f2e0b1d04968069c0b120915017e80b7c149202a78687803d20337068b034681ef40fa606df03eb80cdc1122001303cb817140bce06450076808fc048e06190329819740faa07930045808b41392089f058e8069c177a045f015580ab40f920029066e8303a0117068d034581f640dd20c988009c1a2c0d1a07bd04e68359c0fae) (ReplayFast.packedGroup 1 0x1a8c0d4c0e9e09c901a8830f406af022f03ea40d4e0d16068d03eb80cdc048e061b038c40d460b8e068d03458272c04d207bd03e981b7c0fae))))
def a1 : List (Nat × Nat) := [(9,0x28c132040), (69,0x19e0c105181c40de02e), (112,0x7e03c01da0ea07202b411a06c), (122,0x3f01e00bc058028c0d802c), (125,0x1e80b805181f407a02d), (137,0xa703f81e00e106f82fc1740b005182700c2049), (205,0x170078028c0fa0790340180080029), (298,0xf9074028c1100860420150098048), (314,0xfc07c03c01820a304c8134078035), (339,0xfc07803041600a303600f406a02c), (418,0x5f01f80e106e83341460800360184078035), (424,0x2e00fc07c03c01820b0054828c10c08403e81e40e206c0340180080035), (425,0xb803c014607d03c81b80d8068), (427,0x19c08604201c40de02f), (428,0x128034019407003501800a404c008), (460,0x9401c40ca03801a80a404c008), (508,0x3f81ba0da06c034019a0c105b82d414609e04902280fe060), (523,0x3e81bc0dc06d834819e0cd), (564,0x17c07e02000fa06c02e0154078035), (566,0x1f80f907a83501680a3), (571,0x3e81bc0db06b835419e0cd), (642,0x17c07e03e41d00a304402000e806c030812007802d), (655,0x17e08003f81f20f406c02e00fe07d03701780ae03e), (670,0x5182640fa07103481840ba029), (706,0x17c07e02000fa06c0308154078035), (793,0x3901a80cc064030816808403a011008402400a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24504de833440aaa05530037801b4043e0b4f0139802bc0f8e0627034a8003c06b50419834581a340fae05c700d180cbc1392089f03de80d340fa60579036f8084c0026079702df816ec076a039701c781e640f2a041901fb80f5407b603cb01ec81f6413a60cdd001f824b4013a0a18820cc1a2c0d1a07d703de8171c0346032f04e48227c072e079903228004c0f2e05e701c781e54069a03b503e981b7c0af2035100778084c0e2e0713035d81a940d5a06e901f2830ec180607d90127810640f8e021f0122808bc046207d5058e8126c172a04250427810fc0a310419834581a340f7a07d702e38084c0026079700d180cbc1392089f01cb81e640bce00ef01c781e541876024f015681ba40fb2034d01da81ab4180606bb032281f4c0dbe057901a880cdc09060a5505dd824b4034e045103ea81f6c045e0289012280a8c044609c502a940d460d1a068b03e98194c0cb207d503e38091e0906092a80d1c0d340d16068d03de81f5c0b8e0213000981e5c0dce06e101a881f14076a01a3015580ab405820247037481bb40fb20799066e8179c01da089f01be8203c13920cab03e4827ac0696019901a9c186400510247834581a340f7a07d702e38084c06a207c500d180ab40582034d03aa8190c083203b503e9815e40dbe001303cb8277c0f5a035303ca803bc048e0241055c818540c32065d00d38235418110419834581a340fae0621035d80d4c048101a381a681a2c0d1a07bd01a881f14076a07d302bc81b7c0fae05c701098004c0f2e06e50371810640d4e06af035d81c040dfa0c0304ef81eb40f2607c7032181e540346021f06438276c049e09c9066e8307a083305c7034681a2c00260797020c81f2403320419034581a340f7a07c501da81f4c0af205c7000981e5c0dce06e1030d803bc0bfa0853061580de4090e0caa830dc1a2c0d1a07bd03e280ed40af206df000981e5c0dce06e101bd80fcc10a606ed007681e620bfb0419034581a340f7a07c501da81f4c0af206df02e38004c0f2e06e70370803bc071e085303ca80de4147e0cab03ed81b2c097f0451025e410660d1a068b03e281ef40fa606df02e38004c0f2e080f03d48114c071e07db051f81e5206a3068b034681ef4069a07d302bc81b7c0fae05c701098004c0f2e06e70371803ac06a2041900d3812fc142e02a103e48288408fa045303c9812f40fb608db051f80a2c13920795042a81cfc0b07038d01c1412fe0d1a068b000981e5c0b8e041900d380d4401d607bd03e981b7c069a07d7010980aac055a02c103aa811ec097e0ca7030c81974005207930006815ce144207c8825fc1bb40d16068d03eb81d540c8607d302bc81b7c047e0241010f81f1c090604bd03a7808ac1392049b03ea411ee0d1a068b05454106606a2068b034681ef4069a07d302bc81b7c0fae05c701098004c0f2e05c5052a81eac0f5204bb061581f1c0f920d7b032c8285c0332026f000682a1c0576039d8087805c206a305c7034681a2c00260797007581ef40fa606df01a681f5c04260713038881b8c0dc20621035381abc0d6a06bb038081bdc0dfa0c5303c98132c0faa07c703218087c0ff601a3064a83224006202c101278096400a60a170150804fc06ca039103e48047c0f2a07db014182d641391034d834581a340f7a07d702e38084c0026079704e582244066e0351017d80b04069a07d3020c81f1404d2091506068068c0f260701023d80e74110e03ef016f816241855039d834581a340f7a05c701a880bec069a07d701098272c066e02c1012780e74083207c503e98004c0f2e091506068068c0f260701023d8160c01d60269051681f6c0dbe089102e2803d407ee0a4902b981624150e04bf0329817de092607d482c1c1a340d1607d303eb8272c066e089101ee80fa401ea0c2b02c48292208f7068d034580d340fa605c7000981e5c06a202c103eb8272c066e07bd0109810640f8a091500d181e4c0e0200eb0134828b40fb60a1703e483034049e039d02e281c540e26089f04e482a1c148a065303a581e541a4607d5035080f340e9a04e30523410660d16068d03de81f5c0b8e021304e580cdc06a202c1012780e74069a07d3000981e5c0b8a0715038981b9c0dc60353023d8227c1086041904e48283c122a0a1105228284c0f920c0d00d180a140f2a07db03c982a1c070e03cd03808194c0e9604e303ea81a84148d047b834581a340f7a07d702e38084c1396033701a880b04049e039d01a681f4c1122001303cb816fc0b7a05bb02dc803bc072e0cdd01bf80e3c1482079903ec803d40f2a07c902f381914147e09fd002981f6c0066045304ba811ec07d203c901e9827cc1aa60c2b0357828ba08f7068b034681ef40dbe03f702b9836120833068b034681ef40fae05c701098272c066e035101608093c073a034d03e981b7c0026079702e2816fc0b76071703888227c0e3e084304e480ecc141e0a1303e481f6c13fe0453020c8276c03460793054381c040cb204bf0232c11ec0f8d0419834681a2c0fa6045302df816ec0f2a0d2301f181fa407430471046f40e760b8e068d03458004c0f2e07bd038b81c440dd206ed037581f640f320a8f02e0829cc0f8a0cdd044f81c7c139203df05098348c0fb5034d81a880b04049a05c7034581a340fae09cb019b81ef40426001303cb81c5c0e22019f059381f1406da089f038f80d34139203df04ed8188c1a46028503f340db60d1a068b000981e5c0f7a05c701098067c164e07c5031c80cdc0dce06e1007780e5c06fe0a41014f81e640f92050302f38246c06f1034d834681a2c0f2e07d702e38067c164e07c5031c80cdc1086082b00768283c0052029f03e480d340a060a0681a9c1a340d16001303cb81ef4045607d50045808b419ba0bc48115c1a340d16022b0117830f413910351834581a340fae07bd04e5822440b8e021301a980d44112e061f064e4084e0d1a068b0109831540dda079881a8c1a2c0d1a07d703de8272c112205c700cd81e640dda084301cb80d440f89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43f04de817f6058202448265c1c4c0e2206b503808132c1929043f834681a2c0f8a07d302e381c5c0e220273028382d640fb601910144c0a240545006f834581a340fae05c700d180cbc139207bd01a681f4c0af206df01fb80f540fb2063f02dd816fc079603d904e980f6c083207c501a88004c0f2e089f007780cdc0426009d005d8093c0122) (ReplayFast.packedGroup 1 0xdf09df01fb81e5407aa03cb01ec81f6413a6063f0300801bc0c2a055d025e81abc0e0204cb060181e4c0bce080a830ac1a2c0d1a07d701a88155c0aaa))))
def a2 : List (Nat × Nat) := [(55,0x4001fe0fd07c03c01c20c105e02d01600a3050024811408604201f00f207103701a00c004f02000e006a019), (209,0x1f00f005182000c0040), (265,0xc105181e40e2069), (277,0x1820b005181c40de04f), (291,0x8003fc1fa0e10678334140060), (324,0x17807c01e40e806802c015c070037), (422,0xfc07c03c0146040), (424,0x8003fc1fa0a305001c40c0051), (425,0x8c02600b005101c0064028008), (438,0x17808c03e01720a303e81c40c2040), (462,0x15406a01d00b805802a8134092014), (464,0x4001c20de06d83601aa060), (524,0x1f00f005a828c0c0040), (543,0x17807f83f41f00f505a028c14006803000e006e019), (562,0x1c20dd06a821810804c), (573,0x4a01500a303400d405a019), (607,0x8003841b80d906b8340140060), (613,0x7c03c01c20d1058028c0d0028), (697,0x1fa0e106803241820a004302100c0054), (705,0x7b03041720b7059029812c036), (763,0x1c20df06b821810804e), (766,0xbc83c00e206e03601a00a0030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f01ca81e54073607c5000981e5c0f3205e7035681aec0fae063f038981c44114e08c9044b81f240fb609cb04638132418ce08690122408fe0d1a068b000981e5c0f7a06ed03cc8179c0d6e07d3058e8118408d608a503e4408be0d16068d03de81bb40dd605c1003780e940582024f004e80e540f2a03eb01d481e640dd206bb03eb818fc00260797011682f8c0c1a0a97046082bdc06660223010f8272c0fa60ab903e3814c40337048302a9403be0d16068d03de81bb40dd605c1003780e940582009d01ca81e540f3206e903eb803bc13920acf030682f8a01df006f029b81a2c0d1a07bd037681bac0b8203a501608093c0752001303cb8066c0c72019f00774066e0d16068d03de81bb40f3206bb035b81f4c1856019b025d835ec139500ef8037814dc0a56068b034681ef40dda079901ca81e54007e06eb02e080e940582024f00fb8017c073607c501f28004c0f2e05e7035d81adc0fae063f00158007c0fb60c69032f80cf4112e0a9706b9832ec13960231025882e5200df068b034681f5c0026079703de8171c0426034d00378197c067a063900cf803bc0c3e06e9037681bac0fb2079902e0803b4047e03e5016080ab403ee024f0150827ac048209c90117808c4109e07d505df82e520583068d03458004c0f2e079902f381ef419ba0ca0811fc1a340d16001303cb8171c0f7a00ef037681e6401da05e7037481f6400de019f031c81f5c067a065f010981b9c0dc6089f04e482b3c15a209eb053b81e54050a024d062c81f6a01df068d03458004c0f2e05c700378067c0c7207bd03eb8084c0b7e05bd02dd816e407f60419007780e340f2a02c104e480f5407b203cb03ec8129c199e023f01268093c0052002b066e8006c0f8a000704ba408fe0d16068d03eb80fec0f7a02c104e480f540fb2063f01ec8106407d203e701978171c00de033d032f80d340426001302df816ec0eaa0a43011f821d4137a021f03e380ddc0f6e0b4f03e640dde0d1a068b03e381e5c0b7e0627034a8123406b6083d02a9810cc06ee09cf03e44129e198205d102e28170c197e0d5a821fc179c1ad102c1834581a3407f607bd020c80e340f2a001303cb8171c00de019f03eb80cf40cbe034d01098276c05820755032182f820833068d03458004c0f2e05c700378067c0c7207d7019e8197c0f7a0213037381b8c113e082b0421827240c8a00ed020c40fee065e068d03458004c0f2e05c700378067c0fae033d032f81ef40426043f044f80fec108609c906c281b6401da0ad1014181fca087f032f034681a2c0026079702e3801bc033e063903eb80cf40cbe034d03de8084c0b7e05bb037381b9401de043f02b680fdc0d4606df036d81b640e720b4f031f81e2c1156050702548129c03de07d5013081466045602408283c1a2c0d1a07d7031f8171c067a065f02838090417c203508283c171c033e02c1013080a840e36084f0181815aa087f068b034681f5c0b8e0213037381b8c13920d8504f582b44049a0283014080a140f2a07db0659821440705032f834581a340f7a043f01ee8141c07da032e8283c10fc0d16068d03eb81ef4069a03bb02e08190c0b8e006f019e8197c042605bf02dd8141c04820be10115827240faa04b382598129c10c5050782e381a340d16001303cb81ef4076a07c5007580eec0b82019f02df816ec0582024f023d80e440f2a085904ed81f6c139204cb82578129410c5043f82e381a340d16001303cb80d340f7a03b503e2803ac0fae03bb02e08190c00de019f031c80cf40cbe0213037381b8c113e082b04e48106617c2024d0160800ac054209db01e2c1e2407030285042040cbe0b8e068d03458004c0f2e034d03de80ed40f8a00eb03eb80eec0b82064300378067c067a065f010982784065e09c906c282f8415a2024f0141811ec066f039103ca40cbe069a068b034681ef413c205c7000981e5c076a07c5007581f5c077605c1032180efc078a006f00cf818e4067a065f0109816fc0b76032f02a182d3c1af20629019b80904049a02c101278094c04a2029f0150811ec0d02026d058d81e54050e038103c48032c019a035d030181a64011d038182e08190c0d1a068b03cb8170c0b7a05b902ea827a400560c6100038208c0bca021d03ac40cde0c52068b034681f5c0b8e0213038b81c4c0456022d011881f54172a069b042780d740542038101608146410ea0afa8197c1a2c0d1a07d703de80d34077605c1032180ed40f8a03c5000981e5c0b8e006f00cf80cf40cbe021301978090417c20351061e40cbe0b8e068d03458004c0f2e00eb03de80b04049e02a1023d8213c1636056b00d1c276c0f29006f81a68171c0d16068d03eb81ef40b7e05bb03e981b7c0af201a301978272400de07d5037b824ac09360867024381edc1af2033701fb815740a8e03518118815a2066f0711038b810640d1a068b03e981ef40dbe07d702e38068c065e09c9003781f54163a034d02bc824ac087a07c503e4809bc0a0e05bf037b8219c0b76048703db8004c0f2e01a7024d8227c066e0213038a81a940d5a06ed037580fac18060799053981f4400be0b4f051c818a40f12035c8037c1a340d16041903e281f5c069a07bd03e981b7c0af205c700d180cbc13920351000981e5c113e00ef019b8084c0dce06e3003781aec0c3e06ad037481bb407d603e5060181f640f3203a70539808bc055a024f0122826f4043e07c7024182eec0aaa0553039f81564087e03828037c1a340d16041903e281f5c069a07bd03e981b7c0af205c700d180cbc139203510109808ac00de03c101dd817040c86055d037e82ffc099607c700188087c00f206158128809120abb068b034681f5c0f7a034d01dd817040c86041903e281f4c0dbe057902e38068c065e09c901a88084c0026079702df816ec15d204bb025e82eec087a0b1903e381f24109e021f02fe828da00df068b034681ef40fae022b020c81f140b8e001303cb8068c065e09c9044f803bc066e034d03e9815e40dbe021302df816ec00dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f01178272401de0619032f8194c047e07d48077c1a2c0d1a022f04e481ef40dda06eb02e0801bc074a02c101278017c072a079501cd81f1400260797007781f4c065e0461022d81f24143e07da8197c1a340d1607d30375817040d7606b703eb818fc163a0ab90430403be0d16068d01178272401de07bd037681bac0b82006f01d280b04049e) (ReplayFast.packedGroup 1 0x117c18340ca60659032e82a440faa07c703c981e5408ce0c2b025d81c1c090a049d03f481fca01df068b034681ef40dd605c10376801bc0fae03a501cd80b040f8a))))
def a3 : List (Nat × Nat) := [(55,0x7c03c0146040), (119,0x3c01720b105181a008002f), (205,0x8003f41e80ec070833417807c), (209,0x5e01f00b6043021010007f03c81a00b0019), (279,0x10007c83841a00c105c02b81500a3050026012408a04302100fe07103701a00c005101800bc052019), (352,0x12805c82a014606802000e005e02d), (411,0x1820b90548218108036), (424,0x10007f83e81bc0be03f01c40de02f), (443,0x8003f41d80d005e02e41460a004e82600f804c), (448,0x1700b2053025810c08403f81e40ee036), (482,0x5c02c814c0a304302100fe07903b80d8032017), (543,0x12803400dc06a03001780b4052019), (595,0x2ca82e814609e), (601,0x7f83f41be0cf06082f412408a), (613,0x7f83f41be0d706082f412408a), (652,0x5c01e00c1058028c100071034014009e030), (778,0x9683c00e206e03601a00a0030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1303cb820ac113e07db003781ef40b8a0335019980cac0fa60abd04e581b7c031e0d6b023a82cb40faa032f067781c04184d0537844f81a2c0d1a07db00378004c0f2e07bd02e2816fc0b76071503898071c03a601d703e982af40faa06df02be82d1c156206f701fa812f409c60c2703678119c0fd20ced0686408be0d16068d03ed82284052207e68089c1a2c0d1a07d70116803bc0c7e006f000981e5c0f7a05bf02de816ec0b72023f01268097404c20253012c808bc0f320c7d063f831cc073e06b502f581e4c0a0e063900ce82f44027e0893008981e54091a0d2301e780f340f1208a301e38129c005a0aff05bd825d20a4f05dd00474044e0d1a068b000981e5c00de0c7303c9831fc0f7a079901cf831f40d6a050700ce81f5c06660639044f81aa40d4205eb011681c540e2605370293815f408b60b4701fa8204c022601f300e581f54146a036f02714044e0d16068d03eb8272c112207150388806e40366083d0260813540772011280edc0b8c03b603068293c1a2c0d1a07d703de801bc0f32039f063e817ac18fe06b5028380ccc00260797063981e4c033a053704e5822440c72089f035481a841886022d038a81c4c0e2206e300f6807bc11a207250422806e4039601d103e481f1c107a07d502128115c14d204d501b78244407ea07c5029381d0c088e07890398414de0d1a068b000981e5c0c7207bd041281d0c114e07c900148115c09ea000f021a814c61096052b823e807b20a0f068d034581f4c08b60c268117c1a2c0d1a07bd003781f5c0c7e00ef011f8093c0026079701178335c113d023f834581a340fae0be1046080ccc065607d304e58116c137a0ca30668408be0d16068d03eb808b401de063f00378004c0f2e07bd01268093c04a6022f04e582094047e0a8f021f80e7c0f7204a9862981aac1565023f834681a2c0026079703de8209401ce057502f3816fc0b7a05bb02dc81b9c0dc60795024680e54124603cf01e681e24114603c7025382b0412ea0abf000383114005e09e903c9818740c7201a506b5829640fa5022f812c8094c0d1a068b000981e5c0bce07d70116803bc0c7e006f03de817140b7e05bd02dd816e40dce06e30448808bc0fa60abd036f815f408b60a8903ea81804047e079501ca8248c079e03cd04ef82c7c102608a3025382b040d5e0701037e82ffc12ea07c704398269c022200330518804f2047f0601034581a340f7a006f03e9815f40dbe025301278004c0f2e05e7007781f5c0c7e05bf02de816ec0b7200e3001f82a3c17c6005d01cf82c8407ea03f3040981abc0dfa03d304398129c00660975000d82cea045f068b034681f5c0656024f01268004c0f2e05e70116803bc00de07bd031c808fc104a00e70117800ac0f12048d06c582a3c18a6039f035582d940f71048d834681a2c0919022f834581a340f7a0575000981e5c033a022f03c981ee418a60c4501dd81aac151e03df84ef81e52047f068d03458004c0f2e063903eb80cac0f7a08910127803bc0c7e006f02df816f40b7605b9037381b8c047e07b9007a80eb4077203bd01d881f1401ce03df00ce81e4c188a0a8f055f81d9c0f2a097501ca8248c079e0d5281efc1a340d16001303cb8039c049a05e703de800ac00520789066380f7c091b079501ca82f2a07bf000700018039c049e02fb02f3800fc0036005d05ed802ac05cd023f834681a2c00260797031c81f5c065607bd04488093c04c202fb0077801bc045e03df011f81f240e4a01af05a3803f405be05850444810660f8a0bcd01d9832aa07bf068b034681ef4074a039f0160408fe049e024d034681a2c0026079702f381f5c045a00ef031f801bc0f7a023f062280f7c01c60d8b001480fee0f8a03eb8616813ec179903df834681a2c0f2602590129809340026079702f381ef40b7e05bd02dd816e40f2a0d2305e58228c078e03cf01e681e24158204a701a6c00b406970aff04ba408fe08ae024f012681a340d16001303cb8179c0f7a06e7037082a3c14e60795069182f2c0f8a05110428813ec119e00ed01f1814fa045f068d03458004c0f2e07bd037381b8c0dc2019500cf80684033a07c903c983114151e0a7303ca81f14072a092302888233c07c608188077c1a2c0d1a07d7031f801bc0026079703de81c540e2206e7037181b840d7606ad037681bac0f3205c102f3803bc113e09c90116808bc0cbe0639019980904152e024d01308093c04b20795053981f14104a09cb044881354047e07db049182f2c07be078901be8233c1956034b03e4806540059023f831c81a340d1601c700c6807cc037201af00d9820f40f8e0b7d05e8408be0d16068d03eb803bc113e09c901168004c0f2e07bd037681e640bce06eb02e081aec0d6e063f0037817140b7e05bb037381b840fa6057d011782af4069a0601011f80cbc15720c2b025d823041076025d01278057c14e6011f03e281f6c13fe037d046780f960d960caa8197c1a340d160467022d811ac0fb601d30677408fe0d16068d03eb818fc01de089f04e4808b40f7a06ed03cc8004c0f2e06e901a6818041522079502e281f4c045e0abd02f381a940d6e006f011f8118408ce045b023581f240fb607e701978074c023e08a1031480f3c093a035d009f81e2411f1034d82e281a340d1607d3000981e5c01de089f04e481ef4045e0abd038981c540dd207d701168138c0dda079902f381a940d76063f003781f54047e046102338116c08d607c9067681f6c084a049d01978038c151e0a91000f8017c1501032f834581a34113e09c903de81bac0b8206ed03cc81ba40026079703ca81f9c0fe6052301ef8228c078e084902538344c08f5023f811781a2c0d1a07bd003781f4c0afa07d700778227c1392022d0375817040dda0799035d81adc0c7e001303cb816fc15720a89025d823040fb6083b024e80c8c049e072b0547829cc13da0bd68117c1a2c0d1a07bd003781f4c0afa07d700778227c1392022d037681e640dd206bb035b818fc0026079702df816ec045d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5bd02dc81754048207a701918093404b201c700e981f4c157a07d5036f8063c0dee0c2702308119c0f92013d057e8045c143e0a3b053d82f5a021b001300378044c045e089f034581a340fb607d70116803bc0c7e079703de81e540a6e032f012081e9c04c2010d03f981b6407ea057d03e9818e417e9032f807781a2c0d1a07d701168044c0a6e) (ReplayFast.packedGroup 1 0x138e08ce09d3067681b5407a60475827181092065f068b03468044c0fb6001303cb80434003e01070037808bc01de082b044f81f5c045a063f03de817140b86))))
def a4 : List (Nat × Nat) := [(119,0x1e00b105181a008002f), (134,0xf005c028c0fe068028010006c02f), (137,0x78035c14607f034014008002f), (237,0x2fc17c07f03f01c208003f81f40f406e036018407c03c), (279,0x3e41ac0b805182600fe077), (287,0x5c01f20f006b83041600a303f81a00a0030), (407,0xf005c028c10007f034014008002f), (421,0x16502900c8049022810c08403401600a004900a8048014006), (422,0x2ca05202300c804c024811408604201a00b005002480800320160090028010006), (495,0x10006082f01600a00430210080036), (498,0xdd06a028c130095), (501,0x1f20d505c02d414608604200d0032015), (509,0xf906a82e014608604200d0032015), (524,0x1e80d406082f41700a304c0218108034), (570,0x7f03c01d40e606f034019e0c605702380dc04e), (582,0x1f20d7060828c12c036), (596,0xfd07c83041700b0056828c08002c), (625,0x1fc0fd07c83c01d40e607083781ba0d906b034019e0c105f82e814609204501b809c049), (643,0xf906b83401700b005182800c0040), (659,0x12e05701b808e03e01800bc04c007), (661,0x2c00fd06e835410006102e01600a0020), (664,0x16007e83741aa08003081600a0020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c906c28228c066601c703a7808bc0f4e0305032280c8c195a024904488272a0043068d03458004c0f2e010d031c81f5c0cbe07bd007781f640dd2006f02df816f40b7605b9038a81c4c045209c906c280ccc079a03c901e981e54094e0ccf020480e7c188a074f03c98067408e6024d012c810d4027e0743007180084112607c5063e8310c005a06a1035482bfc0e820c1504ba827c40c8608d702ee8269c0be607c701bd82e1c1165037b834681a2c0f8a0013037381b8419be052d01bd411ce0d16068d03eb808fc049206450448832b413950435834681a2c0f2e079300ce8333c0c7205bf02de816ec0b72024d012c81cc40052001b01a5410260d1a068b000981e5c01de07d903de81ba404520d8501e980f24094e0ccf01e681e54021a07d704e480ccc0cbe006f02df816f40b7605b903cc8191401c60d75011f8093c153a0975001b800cc0f8a082503dc80916139603b10448803d20453010d034581a340f7a00ef03ec81ba400de07d7000981e5c0b7e05bd02dd816e4113e07eb01ea82f9c193e039f01cd835740f3207c50322809140d8e04a701148115c0f9208a7002f81df4065f0a9d04ba408a6048a04a5034581a340fae07bd00378227c073e07990322803bc0fb206e5037181ba41722069d03ea815bc07aa06a301fb8004c072a05bf06ae82ec4073607c5030181a9c193e07eb03cb82f9c187a010d031c8197c0452032f01998072c047e0d75012e80984049e09a7001b800c4176a0aef031783042048b068b034681f5c0f7a006f044f80e7c0f32064502b7803bc0fb206e901ea81b940dc60b91035180fdc073607c506ae8327c0fd6001303cb82f9c021a05bf02dd8218c048a09cb01d68225c0b8203358127829ca065f068b034681ef400de00ef03ec804340dd20c3d01ea835740dca06e305c881a8c0d4e0603034e8004c113e039502df82ec40ade03f703eb80e7c0f320645011481f54193e050d03f581e5c17ce0b930378809140a86070d04e58112c06760ada8122c1a2c0d1a07d703cc819140b7e05bb043181b241396088d04748225a046306f102df816ec0d9e07c08114c14340ade06e902df816ec092a04c10367808a4172606f103e0408a6092a068b034681f540a1a07d7032f8072c047e05af012e8111c0b52015e8086c1a2c0d1a07bd007781f640dd2006f037281b8c0fa606df01148116c021a0b910353831a2021b068b034681ef400de07d302be808a40dbe045b0544803bc021a07d9037481f5c0026079702e2816fc0b760715038981b940dc609c906c2827c4157a03c903a980dc40bd206a703508309c16420a990549831f4074a039b04e581dc40f8a032b0018835d2045300ef008681a2c0d1a006f03ec81ef40fa60ab103ca81ba40fae001303cb816fc0b7a05bb02dc81f6c045204610233811ac0f9207930676817a4046207d505cc8022c13920d85045180f2407a604a701228272c104a0a1f00a1804f415fa0d108122c1a2c0d1a09c903c981f5c0b8605bd02dc817541122032b012480c8c04b20ae50563804f4027e0afd016180456022e01150092c04940eb10231834681a2c0026079703e9801bc0452046703c9817a408c207c9023581f6c01de010d03ec81ef415620795037481f5c0456011f009f8050c04b20a1f03e282094073609cb044f822441392032b0124408a60d16068d03de81f4c0dbe00ef03ec81ba400de07d7038a81c4c0452089f0613827240d4e06f704f881d020453068b034681f6c01de010d003781f640f7a07d3055881e540afa06e903eb81c540e2606e5037180e7c0f3206450114808c40d4e0b9103a0827c413910231834581a340f7a07d7007781f640dd2006f03e9815f415620795008681f6c073e07990322808a40faa022b01cd81f140dbe001303cb812e409760707011880fdc1b0a0c5106ae835e40d9e055b06a68272c0b820891053c408c60d16068d03ed81f5403aa07bd0374816fc0b7603dd01ea82c8c13910229834681a2c0fa606df03ec81ba40fae05bf02dd8022c0d3a06f7058e81ce4097204bb04e480f2407ae03d304e9820ec052207a701958272a021b068b034681ef400de07d302be81b7c0fb206e903eb816fc0b7606210329819640cba07d503e381e4c0d3a0467039c8309c097203dd0242811cc15c100ef803781a2c0d1a07d7000981e5c0f7a00ef0086818840cbe0653032c819740fa607d503e381e4c0dbe057d06398311408ce0a890613830bc0fb6039b01ca81f240f8a0795050f8044e00be0a8e8086c03bc00de068b034681f5c0026079703de816fc021a09c9044f815bc0fd60c9f01d280e7c0736039503cc81f14151e005f00a28044c0fb6050d0114808ac046207d502558159c07ce03d905d88091417e207d28122c1a2c0d1a07db03cb8229c0f92045702238100c081207930120c0674027d0229834581a34022607db000981e5c0f7a006f008682724113e039f03f581e64151e024f002f80e6c0f8a03a5064f803bc0fae063f02df81c4c0e2202410122808a4139609bd06688087c0f8e032f019e8229c184607c90299814bc09920489037d80ff4086a0869000782312065f068d034581f4c0dbe0221824a8075e0dfa0bba8089c1a340d16001303cb81ef400de010d04e48227c073e07eb03cc82a3c049e005f01cd81f14074a0c9f02b7803bc0fae063f04648287c0fa607c9036f81184163a0c2f03ea81f1c045602410122808a4043e022106688272a021b006f034681a2c0026079703de8044c0fb6010d01d280e7c072a079903ca800fc151e0107000f80a441101010d834581a34022607db03eb808b401de006f000981e5c0f7a05c5044f820ac021a032f019a80ccc065607d3055e8272c031e01d7029b81c040dee0cee829bc1a2c0d1a07bd04128004c0f2e018f03e981b7c105605bf02dd8309c08c2046703e4833bc143e0ae700a1812f409c708d9042f4075e0d16068d03de81f4c0dbe081304f08227c0fb6006f02df816ec0e2a071300e98075c0faa06f706138138c0979) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24901d280e6c072a07c503ca8232400be024d023d8225c13960c5303aa81a7c0666025985c8827220493068b034681f5c045207990322800840fb6010d032f81ef401de07d90374801bc0026089f04e4836141146033300e3808bc17c207a70191832641aed0229834581a34004207db03eb804340cbe07bd007781f640dd2006f000980e7c113e) (ReplayFast.packedGroup 1 0x77c011412e90021803781a2c0d1a07d7000981e5c0f7a06e50371803bc0fb206e90086800840fb6022903cc8179c0c8a))))
def a5 : List (Nat × Nat) := [(16,0x78028c0d0040), (119,0x165012408a043021006e0290138048014004), (137,0x46415006801b80bc052019), (138,0x3901a80ae055024811c08a0420110048014006), (146,0x3901a80c8057024811c084022009002800c004), (235,0x3fc1fa0e106f0334140060), (272,0x3fc1fa0e106b8334140060), (280,0xfb06e82f414609e), (288,0x14806401a00c20500248118032008), (290,0x3f01e00c105a82c015a0a304302100e202c), (300,0xb005782a814c08e04302100fc02e), (407,0x16502500a8049022810c08403400dc06002900c8048014004), (410,0x5c415006801a80b4052019), (538,0xb28171064028c1300680308140070037), (625,0xa403f41c20dd064021810806802c0154092008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20d010281914042605c3038a81c440baa09cb044880cec03e203d7015382bb4081207c7026b806cc05c602c30163826e408460775020dc1abc0835042382dc817540dca003102f98016c19ea0082820dc17d40d520b4300a8410260d1a068b03c981bec081103d5815381a2c0d1a07d704e580cec112203d5016f81024186502a7834581a340fae09cb0448803e4054d0409834581a340fae065f03c981c540e26074904368100c080e06a103ea827c40e9a03d980e581d7207af068b034681f5c13960891032f81e4c08ba06e50371814340a82088901ea80d3c0faa01cb01eb806cc0f8e074904368101c0d420a5b060f40f5e0d16068d03eb8272c06760bb5016f803e40b4a00f481eac1a2c0d1a07d704e580cec112203d503c9407c604ae068b034681f5c1396033b03de82244036202fb003780084188e0793011481174073607c501d48084c17e609c9028681504111201f101eac1abc0d6a06fb03b98141410e600f480f8c1a2c0d1a07bd03eb801bc00420bf30623808a40f26045d04e48088c042603a902868150404ae09cb019d8004c074a079706218179c073607c500d880934114e07c901ca81e5411920261012e818e40cbe06e5037180d3c0faa03d502588125403e201b303e381d2410da040703508057c0c020c1e81eac1a2c0d1a07d700378008417e607bd062381e4c0452045d012b8004c072a079501d281e5c188605e700d8809341192039b03e28229c0f9209c902868084c0752054101a78088c13960889019d8224404b602fb031c817140b7e05bb038a81c4c0e2203d5020681ac40d4206a903b980b7c05ce01b900db806cc107a07c7026a8108c07ae042f0215822f408360a2503db8159c0ad6059f027040f5e0d1a068b03e481e5c0896043903c48238207ab068b034681f5c1396089103e48197c0f26045d021682df40f0a043302008112c0f8e00f5043982ecc13e903cb82168113a069f04ab02018090e089e042d020a4088e0d1a068b011181e4a0363068b034681f5c04ae065f003781ef400420c4703c9808a408ba0bf3062181914036209cb0448803a40676024304e48088e045607d5025581bd4115a0403035082ee20363068d0345803bc036209c88077c1a340d16001303cb8095c0c7207d7032f81ef400de039503ca80e9400420bf306218179c042600ef0611406c60d16068d03de81f5c00de002105f98310c0c8a0257007480ccc00260797031c8197c188e0793011481174072a079501cd81f14075203a506228179c0b8a05bf02dd80f540dea08ad035881a840d52074d06298090c0062021f0111821a40f8e03cb044581f24032a08a700068017c03ea034f002d807b4007e084b00d883614144a03dd01ad40f560d16068d03de81f5c00de002105f98310c0c8a0257007480ccc00260797031c8197c188e0793011481174072a079501cd81f14075203a506228179c0e2a071303ea827c4045601cb056f81d6c137a0cd100188087c0f8e06fb01e580f540ea6086903e48065410de08a681eac00fc020e005b004e81fc400e6009881e5c1a340d1607c7000981ef40b7e05bb036f8120c09820491024b8218c0aaa03f701bb81ed204af006f034681a2c0fae07bd00108311c0f260229022e80e540f2a03a905f98310c0c8a05bf02dd81f4c0dbe07010544812ec18d207d5024c827240ca6022b012b80dec139609f9054c8288414aa08a303ec81e04007e08e7020382d8206f7068b034681f5c06560c8c812bc1a2c0d1a006f03de80ea40fa607d700108311c0f260229022e81b7c151207d5038a81c0418d2071304e4827c40eb6022b0329812ec092e049901ca81e54073607c501d28311417e60c4303228004c0f2e05e702df816ec04ba024f01298057c17c60407054c8103c049206a10018830d40e810229834581a340f7a006f01ca81e54073607c501d480e940026079703eb8008417e60c4302f38311c0f2607db000f808a40646024d012d8095c11920a1f03e981f240dbe04670380830bc144204b9025d81f1c1396047f02388196406f60b1d024f81ffc04920aa7020a40dee0d16068d03ca81f5c0b8a05bf02dd827240522083b01958278c0fb20d77034e828920453068b034681f6c0f7a006f01ca81e54074a001303cb81f5c00420bf306218179c045209c9040280a4406f608c901998071c06220a6d03ec836141aee03d7004580c1206f7068b034681ef400de039503ca80a4400260797000f80e6c0f8a03a901d281f5c00420bf3062181914188e07930109816fc0b7607d3036f8119c0e0204b9025d815040e0e037b05108121c0a9607c901fb82b8403160a390451823fc0fb1037b81cd80ea40d16068d03eb8272c08da032b06178322c0cb207c68114c1a2c0d1a07db03de801bc072a079501cd81f14075203a503eb80084188e0793062282fcc18860645000981e5c0bce06e50371808a40fa606df023381c04163a04b9025d81f540ffe0d7b024f8194c082a040f0350809240062037b002d800fc183d037b834681a2c0f2e005f00ab8287c16fa0aa68124c1a2c0d1a07d704e5822440fa606df03dc8200401e90229834581a340f7a006f01ca81e5400260797000f80e6c0f8a03a503eb80084188e0793062282fcc1886064502f3816fc0b7a05bb02dc8197c0c7208c901758017c01b600ef04e582244067602430115830f40faa003f06b181bd400b60037001881ee401ea0d0f01dc80eb40b0a0d6103e4825d40bf2099b04c4817d4080a07490439403be00be068b034681ef400de039503ca80e6c0f8a03a901d281f5c00420c4703c98311417e60c4303228004c0f2e05e702df816f40b7605b90077800fc00b60037001881ee418a603bb0355817d407ee099b01ec80f2c0bf2010d8253825d201df005f034581a340f7a006f01ca81e54073607c501d480e940fae0021062381e4c188a0bf30621819140026079702f3816fc0b7a05bb02dc81b940dc607d901ea82e441aba06a3030181a7c07ee099b062980ebc0bda00310253803bc00b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5bd02dd816e40e2a0713037281b8c006205f3002d8269c008a003f030181f641b0a037101e480f4c13e204a7037a8100c12ea0415008d829aa03e3068d03458004c00de07bd01d28095c0f2e07d7001082fcc188605e701cd81f140362024d045381f24072a0795046480944049e0261012e8096c05f60639032f8311c0f260229022e80ea4188a) (ReplayFast.packedGroup 1 0x9460bce039b03e280934114e07c900f8803bc1392040903e38093c0c72065f03c981174072a07950622819140b7e))))
def a6 : List (Nat × Nat) := [(119,0x3fc1fa0f005c82c0146040), (134,0x2e814609e049022810c084009002800c004), (216,0x2e00f005c82c0146040), (248,0x1f80f005c82c0146040), (273,0x1fe0e806c035c1820b005181c40de048), (276,0x1e00d605c82c0146040), (289,0x7b03d41d00de06c035c1aa0d006483180ac048), (292,0x4001f80f006c03401820b005182780c002c), (296,0x1710a703e41e00e806b83041720b0051826010c084038818409004001c00b4052019), (299,0x1e00b9058028c0c0040), (339,0x3f01e00c1058028c07a035), (423,0x7f83d81ea0e806c035c1aa0d006783240ac048), (445,0x5c01f20f006c035c1600a303f81f40c0030), (485,0xf607a83781b00d706a831818a056), (490,0x17c0a703f81f80f907803a01ae0d506082c014607f03a0184090035), (492,0x5381dc0ce058028c0fe06e030814009e046), (516,0x14e07f03e41e00e806b835419a0b005181fc0c2048), (525,0xa603a01b00d5066032411a06c02e014009a048)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6eb02e081ba40fb206b3035d801bc00420c4703c982fcc00260797044880ea41226040d012d809840f0a07c900ca81c9200ef068b034681f5c0362065f03de803bc0dd605c1037481f640d6606bb003780084188e0793010982fcc00260797037381b840afa0467020680f5c1392033301d2814e400ee09cb044882224122602fb012f8096c0a0a0785007c803f40f920781023680df4032a01af01ff8004402e10077803781a2c0d1a07bd03eb8008404260bf302be8311c0f260467007781acc0d76040d01eb82724074a0539000981e5c03620639032f81bac0b8206e903ec831141886020d0102819140bce05c302dc8209409ee04f5027c8039c006207c903c080654114e000d01ff8017c01720175012681f9402e6005b00588334c00ee068900208087416da0ba881d2c1a2c0d1a07d700d88197c0f7a00ef0375817040dd207d9035681aec00de0021062381e4c188a0bf30621819140026079702f380e940736039503e281e540062003f002d8017c049e08a700748334c0f92086904e540f5e0362068b034681ef401de06eb02e081ba40fb2006f03eb80084188e0793062282fcc18860645000981e5c0bce0213044f81fac17ce039b001f81f140062005b002f8055c114e0c2303e481e14139501b1807781acc0d7606b7034681a2c0fae07bd003780084188e079305f981f4c08ce040f00d88272418d20b1d03ff406c601de06bb034581a340f7a06eb02e081f4c0fae006f00108311c0f260467055c82fcc0d66040d035b815f4097206e903ec8311418860645000981e5c0bce01b101d280e6c072a07c503ca800c4186e003f002d8055c0112009d05198306c01f2060d04e58091609060aa680d8c03bc0d6e068b034681ef400de07d302be81aec0fae0021062381e4c08ce04bb025c81c1c0d660bf3020781034042605bf02dd81c5c0e26089f029d814e411420445021881ffc0a2e0781024e82c1c180208b30236403be0d1a068b03eb81ef400de0021062381e4c01de07d3023380f5a01df068d03458004c0f2e006f03de81f5c00420bf3062180914139608250073803bc113e09c902f38311c0f26065f031c806c410fa045d02378118c0fb607c904688097603ea08a680d8c1a2c0d1a00ef044f827240fae0333000981e5c0c72065f00d8801bc0f7a002105f98310c048a09cb0412800c401ce057502f38311c0f260213029c813dc09ea04f903e480654001a08a703f2807d407820b4701f98234403de06b103ed8072c18e90245834581a3401de089f04e481f5c00de07bd001082fcc1886064501d480f5c01d2068d03458004c0f2e00ef01d480f5c0c7207d7032f806c4113e09c9003781ef400420bf30621819140bce0c4703c981c540e26025b012e80914032a018d03e481f6c0f0a0409047381f1c080605f303ea827c407b3075b04d340f5e01de068d034581f5c0f7a006f00108311c0f2605bf02dd81f4c0dbe057d0191c1c04163d0245807780ea40d16068d03de81f5c113e09c9012b801bc00420c4703c982fcc064608e7012280f560d620375835c810320647068d03458004c0f2e063903eb8197c04c2025b012f80bec01de089f04e480cac0f7a089100d88008400de0bf3062180834040a0c4703c98170c0b7a05b902ea81e140f920781053e806bc0e4a03ff00f982d1c155601cf044382094121d0257834681a2c0456022d004581f52048b068b034681f5c0cbe025d00778227c139207bd003780084188e0793038a81c4c048a0403020381f5413e203d88122c1a340d16001303cb818e40fae065f013080c8c01de089f04e4801bc0f7a07db01178071c11a20ab502be8228c07e901b1834581a3401de089f04e481f5c0042006f03de82fcc1886020d0102819140026079702f38311c0f2605c302de816e40baa01f1007380914139608910195803d404ae0873037d80ea406ea086d035881a84184e074d031c803a40646024d00d881f6c045e018d00e38298400520917018640dd601de068d0345801bc048a09cb01d481f5c0f7a0021062381e4c112200f5012b821cc0df607b901d88227c1392032b05f98310c0c8a0213000981e5c0f92046d029c80fc40afa0c27032f803a4032a037481d4c1a2c0d1a07d7044f827240656006f03de8008417e60c4303228311c0f26001303cb821f408de046303e981f240cbe00e901bac09840e490257834581a340fae00ef044f8272400de024504e580cac0f7207bd001082fcc18860645062381e4c00260797034b81f1c0cb20c8b01308095c10fa046f023181c940f910257834581a3401de089f04e481f5c0656006f03de8008417e60c43032281f1c0cb20c8b012d81aa40d5e06ab04488311c0f260c270206806cc04a3041b03c0409160d16068d03dc812a40f79022983558314a03e3068b034681ee40fae07c50412809120363024d003781a340d1607d703de80084188e0793022e81ee401de001303cb82fcc188605e7038a81c4401ce01b1037a822b4080606b103548105415660c2703ba8229c17820b7d026b406c60d1a068b000981e5c00de07bd03eb8008417e60c4300738094c049a0c4703c9811740f7200ef044f827240bce0715038981c440dca06e303ea827c40eb601b1060a8314c0eea0c0305e08135c0df601f1069182f8c06ea06a303508309c0f4608a703e4407c60d1a068b04e58097405f6006f03eb81ef400420c4703c98117401de089f04e48084c17e603e301f0814e41112046d01ea8309a0363068b034681f5401de089f04e481c540e2607d704f881d6c0ca6006f03de8008417e60c4303228004c0f2e05e70355817d40d5e09a7031c8309a01df068d03458004c0f2e006f03de81f5c00420bf306218179c188e0793010980e940752039b03e2808a408ba025700d880c8c049a08a703e4807c401de04f504e481504066608a1012881ee418a603bb035581aa40d3e03f7045681d341146077b03ea409460d1a068b003781f5c00420bf303de8311c0452025700d880974002603a503cb809441885) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3103ed8016c00be0be4803bc01dc036200ef035981a340d16001303cb801bc0f7a07d7001082fcc188605e7062381e4c042603a5007e8272c0aea08250073805cc04bf07c9012dc118c13b10173819981a340d160797031c8197c0f2601950453807d411a201ef03ed8072c08ba0c74807ec0e940362068b034681f5c06660077032f81ef401de) (ReplayFast.packedGroup 0 0x77837581f640b8201b1003b82724113e07eb05f380f5c0736003f020681f1408ba))))
def a7 : List (Nat × Nat) := [(59,0x7c83c01d00d006483041620ae054028c130088043021009004001800a4032008), (119,0x7802c0146040), (185,0x1f20e8070028c13008803f81c40c205502400e006a008), (248,0x3e41e00c1058028c06802c), (276,0xfd058028c14202c), (290,0x5301fa0e106e832418a08604201c40a002d), (296,0x14c07403601980c9062828c11a06c02e014009a048), (299,0x1820b005181fc0e206f), (301,0x8003f41f20e806a8324170078), (302,0xb082600c205501c00d4032008), (303,0x2000fd07c83a01920b804302100f0054), (401,0x8003841b00c906082e01600a004902280c0040), (442,0x3a01b00c90620284110048), (490,0x1d00d80648310142048), (492,0x2e20ee058028c0a004f0180080018008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167004e802ec0f0a0bc9005a8030c0e62002b020a807740f050239834581a340faa065100d8801bc18de089f03de80e6c0f8a079103c681fac007e050d022e8130c073e09cb03818207c0c7a001303cb831ec0ae20639065c808e4006200f9002d8017c013a00bb03f882f24059205410444802d40186073101d2800aa05930269040a82fda0473068d03458227c0f7a039b03e2801bc0f22078d03f5800fc0a1a045d026180e7c13960703040f818f400260797063d815c40c720cb903778324c0f8e01b3011c81504033e0269016f80bdc0ee608a70014817d40f9200a703f882d7c06750239834681a2c139607bd003781bbc192607c700d981ee4113e039b03e281e440f1a07eb001f8143408ba04c301cf81c0c103e063d000981e5c18f60571031c832e40b7e05bb02368222405be02f7019d8343c0ee60be5039881aac0d26078901fb81ddc0f6d01b1834681a2c113e07bd01cd81f1400de079103c681fac007e050d022e8130c073e0703040f818f400260797063d815c40c720cb90377816fc0b7a0d3504b98170c0b8a0cc102e88255412a2094b04b1816ec0b7202eb017680bc4132e0be504538016c179205f506268317c0f920031007f8300c0f720c93044680eb40f8e0d6104ae817c412ea0943000d817340e620bf704c3824d40a8200ef820381fd4095e02428056c1a2c0d1a07bd0037827240f22078d031e81c0c00260797044f831ec0ae20639065c81bbc0b7e05bb032f803bc015a07eb01cf80e6c0986003f03e2806c4047a0c4f0623808e4047602c900ca806340f9207db046381434103e09cb02a082224069e03a501768265c00b605f500188300c0eea07b901ee813a4166503a5834581a340faa09cb000981e5c031a07db00ca81f2400de04c303c681c0c197207bd037780cec192607490018803e4080e005b016f8059c06db01d900af40cee0d1a068b04e58004c0f2e06390037832e40f7a06ef03e3806cc05be077302fa8267c083502f7834681a2c00260797031c801bc197207bd03778017c1336005b02fa800c405970773069e40b2600de01b1011e81a340d1609c9044f81ef4015a039b03e281e440f1a07eb001f80e54073e00ef032f818f40e06001303cb831ec0ae20639065c81bbc059207db000f82f9405d6005f006d807d400b6003103998324c139607c700d98211403e606df02d980714098207d505568136401ae00d302d3827520593006f00d88313c0d16068d04e4802b4098600ef03de815c40a1a05410164813e4111209ca8164c01bc0e06068b034681ef413920791040f806c4047a089f005680e6c0f8a078d03f5800fc073e065f031e8004c0f2e0c7b031c832e4059202eb002f8266c00b605f5001881ee4180603bd069e40b260d16068d04e4803bc00de01b10627802b4098607bd02b8814340a82070303c88207c0f1a020d0102808ec04720c47011e8227c073607c503f5800fc073e065f000981e5c18f60639065c81bbc0b8605c506608174412aa095104a58258c0b7e05bd02dd816e40baa0be504538308c0052002b060c81f241396000300038006c069e09750442827dc0592024f068781dcc01e606ab06ac80fda0593068b034681f540f7a006f04e481e440c7a001303cb8227c18f60571065c81bbc05da02f704cb8016c02be05f50018812c4180603dd03ba813a40acd024f834681a2c139605c302de816e40baa02df0173806ac117602c9016581d620363068b0346827240026079701278067c0361024f834681a2c002607970037832e4139207bd03c8802b4113e0cd9031c8197c0f1a063d038181fac00be0be503ed8207c0fe205f502868093c05da039b03e28130c01de0c7b02b881bbc1846054104e58222411220773019d831c405ce0ad901158088c0b5a08ef03ea406c60d1a068b000981e5c0f7a00ad03f58227c18f6006f03c88336400be0cb9031c800ac0036039b03e2800a4000606ef032f81e340c7a070305f281f6c103e07f1062f83134013a01f7001f8130c073e00ef02e1816f40b7205d502d0816d4067a05ab056e807b4044606610067c024c011e0647045d402b60d16068d03de8004c0f2e089f063d801bc0f220639065c81b9c0dc205c7062780cf4033e00ad03e28337406fe005f0156800a4053e09c501bc830b4036100ad834681a2c0026079702e38067c067a006f062781ef40f22078d031e8227c18f60639065c81b9c0dc600fd0014800ac0f1202fb015680224013a036d014f80a84139600ad0055802a4109e0d3100678160c0f2900cf834581a340f7a006f03c881e340c7a0703000981e5c113e0c7b02b881bbc019e00cb01d382f2406c204f2817dc1a340d16001303cb81ef4113e0c7b0037832e40b8e019f031c8313c01fa0029019e81e440c7a06ef017d800fc151e043f002e816440e660c9300558272c0f8e037d814f80cde057e0844817dc1a340d16001303cb81ef4113e0c7b02e38067c00de0cb9031c8313c01fa002b03c4800a4067a0791031e81bbc0dce06e303ca80e340722038301608014c109e073306498029c015602a104e581f1c05fa089103bc403be00de078d034581a340f7a001303cb8227c18f60791031c832e40dde06e703718068401de05c7062780cf404c200fd0453800ac0f920789022f811540fb60a4b03ca80e340706084f015080ab4057e0391016081ccc192608f104e5409860b8e068b034681ef400260797044f831ec00de0791065c81b9c0dc207c501c78337406fe0795002f80ab414960029014f81f6c138a045501bc806c6002207c8807ec171c0d16068d03de801bc0f22063d000981e5c113e0c7b03778017c05560b4104e581ccc0582043f019b403be0d1a068b000981e5c0342065f03de801bc0f22078d031e8227c18f60cb9037781fac073e039b022e8119c08c6003f03e281f6c0f920be5002f807d4151e005b011e800c40e4a007783998272a00df068d03458004c0f2e07bd03eb801bc00420bf306238310c0f2605e703228311401de06bb035981ba400ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98d0069407760d1a068b03de801bc0dde0c9303e381f540ca204db063781e44007e063d000981e5c0c720cb902de816e40baa06e500b3802740fe20bc90049831340be200ff033e8019c136601c105894030e0d16068d03ea8194400de0c6f03e281ef40f22078d001f81c0c103e063d000981e5c113e0c7b031c832e4006200f9002d8017c02ae) (ReplayFast.packedGroup 0 0x2860e6200a1010c819c40ce6))))
def a8 : List (Nat × Nat) := [(55,0x3c0146040), (59,0x7883041600a304302100f802c), (80,0x5a02300e805b028c13008603c01c00d206403080e006e035013009404001600a8038010007), (86,0x1920a303f01c40c2040), (97,0x1fe0ef07403601ae0d506703241680a805182040fa074030810006e02d), (103,0x9702b80dc05a02100c005e0260110078038012007002800c004), (119,0x5be2c983fc1ec0f507403601ae0d50680324138056024011c03c01c), (126,0x2320ff07c028c0d006102c010006a029), (216,0x2fa0ff07c83bc1ae0c905181840a0040), (238,0x9483fc1de0ce05181ec0c204001b80b005200e), (284,0x7f83f01f20ef06b83381920a304001b00c2040), (295,0x2f80fc05182000e806c03301900c203c00f007000c004), (304,0x3fc1f00d9064828c10006802c0100068020), (356,0x9a046016809803e81e40c203f01e00e006e035014809003200d), (357,0xbe03c41820b0051823010007d03a018406a02c), (379,0xbe04641500a304001f40e8061028010007003501800a404c00e), (381,0x12807f83e0146071030810006a029), (411,0xbc838010007d030816009a020), (438,0x29c0ce03701840ba059028013c08c00e), (446,0x7c038010007d03c81d00d006102c0134070020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bb02dc81dfc09d608f5060b81fc41346005b05e482eac0066010904ba8058e07ee06d90034404e60d16068d03de801bc0f22078d031e81c0c113e001303cb832e40dde005f04cd83374182e00d384e0822a20197006f034681a2c0026079702e280654033e07c905148130c118d00bf834581a340f7a006f02b881bbc0cae065103e381fbc0fa90093803781a2c0d1a07bd037781ccc0f1a003103c8801cc007e0703040f818f400260797044f831ec0c720cb9004980e7c0f7e005b060b81fc201270073003781a2c0d1a07bd037781ccc0e060791040f81e340c7a001303cb8227c18f60639065c8171c012600fd021f8229c0fe207c902fa8305c0be607c7024482df408410093834581a340f7a006f03c881e3400e6003f037781ccc0e06081f031e8004c0f2e089f063d815c40c720cb902e1816f40b7205d504e081cf404120217045482b4c18de04db060b813340faa099b04928268c16d607c70464800ac18320bab00018001c003608bb044280704028e09f700b1401ce00de068b034681ef40dde0733038181e44103e078d031e8004c0f2e089f063d818e4197206e7037181e540fd6038d01c78144c0b8e07c501c18067c10a2005f007e832c4138208a903ea8305c00e3065104cd4019e00de0703034581a340f7a09c903c88207c015a078d031e8004c0f2e089f063d818e4197206ef037381b8c1396006702e38067c00e2079501c680e3c0a2607c501c18214405d600fd04e0822a415a6076303ea81944133605f503b98028200e3068d03458272c0b8e0339000981e5c033e006f038181ef40f22081f03c6815c4113e06390377801cc072e00d300388196c0cae065103e381f5415a604ab020181364138204250479813bc04c206a1020f8104a00e3006f038181e340d16068d03de81e44103e089f003980e5c01a6037f001f8272c0b8e0339000981e5c033e063d063d815c40c720cb9037781b9c0dc200710696802fc19ba026b01338017c0fe20379062b81f2200e3068b034681ef4113e039701bf801bc0f22078d001f8004c0f2e05c700cf8272c0e06081f031e831ec0c720cb9037381b8418de04db026c81f5400e2026b013380de40f920c2d001482dac00be009b02fa8016c0126006b060a401c60d16068d0037813640faa07bd044f80e5c06fe079103c6800fc139605c7019c8004c0f2e019f03818207c0c7a0c7b031c832e40dde07170388821ec13820217045481d8c01960139016f801c4192600c303938142c08aa01b08061c18e400520b6b002f801d200e3006f03b18171c0d1a068b000981e5c197207bd044f831ec072e0791001f818f410f60c5b026d831bc0e2a071103e38134c037a0bc900498030c00e201dd82fa83052037b068d03458004c0f2e006f065c8170c0b7a05b902ea81b840136009d04d1800ac00b6001b04ee406c60d16068d03de801bc0f22078d001f818f400260797044f831ec0ae20cb903778324c0f4606b101fb80f6c1792009d04d1801d600ea005a809cc1a2c0d1a07bd044f80dfc00de05710377816fc0b7601af00dc806cc0f9207c7022a80ff40f46076f0358810ac07ee07b70082c0d24119900cb82e381a2c0d1a07bd003781e440c7a001303cb8227c18f60cb900654034e0d16068d03de801bc0f22003f04e58171c0672001303cb8067c0c7a089f063d818e4197206ef0134802fc10f604d904e08082418b608a903ea81d8c0ca200d300828032e05e200cb05e4404160d1a068b04e58004c0f2e06390037832e405be02f700db800a400560c1900038006c049d0073834581a340f7a006f03c881e34007e09cb02e380ce40026079700cf81c0c0f8a0269005f81364196a0072805fc171c0d16068d03de801bc0f22063d000981e5c113e0c7b02b8832e40dde04ed069680d8410f50073834681a2c0f8a09cb02e380ce40026079700cf801bc0e0607bd03c88207c0f1a063d044f831ec0c720cb903778034c00e60bc9017880ac41346071d02fa82704115207630050401ce0d1a068b000981e5c0c72006f03c681c0c0f7a0791040f8272c0f8a00d3026d831bc0b8e0269001f80ce4033e063d044f831ec197200cb0061817d400e60d3d0049800c4013600bf01644030e1336099d0061401ce0d1a068b04e58171c0f8a0269019c801bc0f7a05f5069e801cc014100cb817580bf40187002b0065833820143068d03458272c0b8e07c5013480ce40026079700cf801bc0f1a0639065c81ef40e2202df02c2834f4037201b303e4800c40f8e045503f280ff4001e0a1a8033c1a340d1609cb003781c0c0f7a09c903c88207c015a078d031e8004c0f2e089f063d815c40c720cb903778170c0b7a05b902ea81b940fd6039f01cd8130c08ba0bd50286800fc0f8a04eb0569831bc09b6076303ea8194403620239019c806f40a82046d04448030c192607c7006980b8403ba00a1066c8016c0136099b033582f24012600ff033e82d8c00ce001b04c48086c02720673010c4034e0d16068d03de801bc0f22063d02b88004c0f2e0cb903778343c0ee606ab02fa80fdc13460cf28050c1a2c0d1a07bd000981e5c00de0cb904e481fac17ca07b9022e814340986057102a0802b415a607d5032881bbc17aa04db06378227c073607c503c881e34007e039501cf81c0c103e063d063d818e40b7e05bd02dd816e403ba0cd9002d800dc014200d305e48037c134605f5060180f74077203ad007781e240036077704ba81b241ac204af0166815aa01df0c2500174034e0d16068d03de801bc0f22078d001f81c0c103e063d02dc817540dca00ff00698024c0cfa00668069c1a2c0d1a07bd003781e44020a00ff03778324c0f8e07b903c6800fc0e06081f031e8004c0f2e089f063d818e4197205bf02de834d412e605c302e2833040ba2095504a88252c12c605bb02dc8268c0bea05f1060180ee4075a0d6104ae825d41286001b02e681cc4132a09350077402860cd6068d03458004c0f2e06390037832e40b8605bd02dc81754043609af000d80284005d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x78d031e81c0c00260797044f831ec0ae20639065c81bbc0b7e05bd02dd816e4103e00670399801cc007e00bf00658024c0f8a082501bf80e5c0b8e0139001583064003601b104e083374013a07f1062f8305c12ea04ef026d82f241756010900b1406c60d16068d03de801bc0f22003f037781ccc0c7a001303cb8227c18f60571065c816fc0b7a) (ReplayFast.packedGroup 1 0x73802f80ab41192002b03ca81fe40f12038d01c18213c05410067805681a2c0d1a07bd0037827240f22))))
def a9 : List (Nat × Nat) := [(51,0x1ae0c905181f80c2040), (56,0x8c818409e0300100038018008), (57,0x12907f83e01e20c105c82c814c0a304c021810807903401840b005701c0080032008), (58,0x2500a801e80e006002d014809801a008), (80,0x17c07e03e01ae0c905a028c11806c0308100078038), (95,0x7f83f41a00a303801840a2040), (97,0x2a013006102c013c07a03801800b405202600c805001c008), (101,0x7f83f41ae0c905181840b2040), (105,0x7f83c41d80d005801e40d2029), (119,0x136094046016c0a804c00f807003701a80a404c02000c805801a008), (130,0x3701aa0cd05e02d414009d), (238,0xc105a828c05800d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89f063d801bc0ae207910155807d401b60311031c8041c050609db015282704189e0d01056980c3c0faa0651038d820d40b4602d904f1801cc1395013582e381a2c0d1a07bd0037815c40dde001303cb80f440aca079506968276a00cf089f034681a2c0026079703de81e24026a079501c68019a026b01bd034681a2c0026079702e38067c0092033103de8227c18f6006f02b881e44055601f500b280c440c7205c302ea8041c050609db000f80a9413820c4f062d8340415a6030f03ea81a0c0ca20161038d820d414b6067b016c816a40ce609bb04e5804d4042e00728033c1a340d16001303cb8171c033e07bd0037815c4113e0049037781b9c0dc6079501c780e44070607c503cc815841a5a00fc8024c1a340d16001303cb818e400de0cb903de81bbc1392089f03c88019c0f26065b00ce80124189a0c8300488017c03ea02ab04cd804e40c7e063b031e81f140e660c93040d8272c0f8e05c705a080ce4036609c100f982b4c039a07d48048c1a2c0d1a07bd000981e5c113e0c7b0037832e40dce06e30015830640f120cc703ca806c417f50049834681a2c00260797003381e4c033a065b03de82724113e0c7b0037815c40f220639065c81bbc0b7e05bd02dd816e4009200910014800ac02c605c700de802b40f8a037f01cb804e40f320145010b82bfc12ea006903158129c038306d90594406f60d1a068b000981e5c0f12089f03de81b9c0dc6001b000e81e540fb601b181c68144c07050163834681a2c0026079703de81fac104a00ff800d802b20123068b034681ef400de09c903c881bbc00920733031d8019c0f26001303cb8227c18f60cb9002f804e40f8a009100b1800c40fd6039f061a402460d1a068b04e48227c0f7a006f03c88019c0f26005f009c81f140556024d00a181bbc00920733031d8004c0f2e019d032d831ec0c720cb902e1817540f32081b01c88171c0f2a007305a082f44027a013f004880cf4053e08d5050b80a8404c6026d03ed8213c050e00ff0115818040496099b010f8087418be0b30807fc1a340d16006703c98224c03ea07bd0037827240f2206ef0399818ec0026079700ce8196c0ae2089f031c832e40b7e05bb03ea81be409b20895041082da4172a099b01ee80f9c0f6e0c1702f980dda0123068d03458019c0f26065b000981e5c033a006f065c8050c0c7209c90024801cc027e0893009e807d40f7a0791037781ccc0c76057102e2816ec0e2a009103ea81be409b204ef060b81334133607c7030182084084e0af5021281f6c083a049b00e481ff201230073034581a34113e07bd03cc80e440f2a0143004d801bc0f2206ef0399818ec0f260571000981e5c197205bf02de816ec0b720601046b8266c18be0c1702f9825d40f8e0069037f803fc00c204ef06378136c01210073803781a2c0d1a07bd040d8171c0f2206ef0399818ec0ae2001303cb832e413820c4f064a82b4c0d6a07d5027581804182e099a8024c1a2c0d1a09c9044f81ef413960073002481e540fd6039100b181e620093068d034582724113e07bd003781e4400ce079304e5801cc00be013903e280aac05d6001303cb806740cb60571031c832e40dde01b1040d8171c16820339013482704189e0c5b01038325415a606b5035481f5409d60773030081d8c1a7a02df031d806dc13360c5f012780124169101b1834681a2c1392089f03de801bc0f22006703c9801cc00be013903e28036c0172065b000981e5c18f60639065c81bbc0c7a003f00b180e7c072a073b066c8202400b60c470105800dc15a607d503008266c0bea077305a481a340d1607c504e48170c0b7e05bd02dd816e40baa00ad04ba826c400d2009f007f8358c016600d5000f809940a1e029880b1c1a340d1609c9044f81ef400de0791003381e4c00be013903e28004c0f2e019d02e38085c01f90139834681a2c0026079703de80e6c072e0cdd02e38085c0f310073834681a2c00260797003381e4c033a07bd04e48227c18f6006f03c8818e4197206e70370800a40056078900398006c015a07c501cd80dfc072e05c703cc80ce4042e063d001f821ec04d6026701bc830b40f9100ad8660817440b8a05c302df816f40b7605b9034681a2c000e09750034818ac0c4a04a7035f81b14179e09590049c24d4129e05cd04a482b5a00e7068d03458004c0f2e006703c9806740cb609c9044f801bc197207bd038981c440dce06e303ca81fac071a038f01c880e0c0b8e07c503cc8144c042e0b4103ed8131c055a02b7017d804fc15a609d08033c1a2c0d1a07bd000981e5c1392089f063d801bc0ae20791031c832e40dde070303c6818f4015a006703ed80634012609cb0095827040986036100398171c1926033903e3823540cae01b303ca80e3c0f8a00fd0566809a41682002900158298410f602fd015680afc0006001d00218014c03e60039005380714049e07d5026c834ba0257068d03458024c1396001303cb806340f7a006f03c881e340c7a070302b8818e4197206ef02df816f40b7605b9044e813ac15a60c6f03b181f540c02065100e2804e40136016504cd8057c189a0c5f0096804ac12ea016305e4803fc00d30069036181afc1ac10163803781a2c0d1a07bd03778317c189a05f500fa80bac1396089f000981e5c0c72079503fc81fac071e01f302e381f140c5e00fd013481dcc18b6024e809cc1a340d16001303cb8063400de070303de8227c18f60571031c832e40dce06e30464800ac0f2a07f903f581e24071a038f01c18171c0f8a0ba704278157c04d207c9015280afc03de01f3036f806fc017f045f02604024e0d1a068b000981e5c031a07bd003781e440f1a063d03818227c18f60571031c832e40dde0733005f801cc0efe04eb0569831bc0ec60c17026781f540c020b6b00e28266c133a092504d28057c1192002b00be81e540ff207eb01c78171c0f8a08230670401ce0d1a068b000981e5c031a006f03c681ef4113e0c7b03c8818e4197206e7037182704098603610160801cc0b8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79702e38067c0092033103de8227c18f6006f01818072c054207d504e08313c15a50067834681a2c0026079702e38067c0092033103de8227c18f6006f03c8807d400be0639065c8019c00e6079501c780e440f8a0799031e803f405f6021704e081e4c15a6012b03ea81f6c0ca20c1304cd401ce0d1a068b000981e5c0b8e019f002480cc40f7a) (ReplayFast.packedGroup 0 0x257040b007ec04fc0f250073834681a2c0026))))
def a10 : List (Nat × Nat) := [(36,0x5181f80c2040), (51,0x8c83fc1f00a3030817808000e), (52,0x2ca828c07401e), (57,0x5e01fe0f805181840be040), (72,0x4601fe0a302c010004001f), (73,0x36216fc184042), (86,0x14603500f006402a006), (95,0x8003841bc0dc06a83401920a0), (126,0x148064021810806802c014008c008), (127,0x28c06e03500f006402e015), (149,0x5201d20d9063821810806802c014008c008), (154,0x17807f83e017e0a304001fc0b0040), (156,0x4a01720b5051812408002f), (222,0xff051810002e007), (224,0x4001fe0c105e02c013e040)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bb02dc80f34079e07d902538087c0bea0c5f011e825d417a20041062280162043f006f034681a2c0f7a07c503778086c0af6001301cd8337c076205c100438068c139603b7040d81904124207c7037f8017c0f2e0639065c8020400f20763042b813ac19b604c3002c81e4c011a065b04cd4086e0d1a068b03e28068c139600d9003e8019c0556014300438017c0092001303cb801bc197207bd037781c5c0e2205c704ed81e54071e071f01d880eac076e03b302e08086c109a024b01e681f640c76021f039a81aa417a2023c8125c1a2c0d1a079502e381b9c0dc6092301c381ec40c45023d803781a340d1605c1049081f1c0dfe07bd02df816f41a6a097302e181714198205d104aa825441296096302dd80f34079e07e903ec82bcc0ec6007f003c8299c00c20c4d011cc355c0fe9021f834681a2c00de005f02e3817040436084d03c9801f400260797065c8050c0cb6013f002480aac01b209db03ca8021c0c7207bd0377816fc0b7a05bb02dc803b41426005d03ed8178c1a4603cd01e781f64094e0975062f808760102008d04cd4086e0d1a068b000981e5c00de0cb903cc8190403c700ed00294068e01b2007d01558012400de068d03458004c0f2e07bd00f181f14103a082501c78068a03c7006f034581a340f7a06ef03998036400fa02ab00a18017c0092001303cb832e408f601df042682f4403d6081b0262832a403c501eb834681a2c00260797002f801bc0f7a06ef0399811ec009202ab003e8036403be084d03c9832e40286065b009f8224c17a2057700fa818e40b7e05bb02e38276c142e0915007580a7c13ce0795013981f6c1a4603c701e7807ac07e6079f035181ae4115601ed00f781f3c039601d1038780866085207d480f5c1a340d1607c9000981e5c0f7a05bf02dd80ed4077e0863023c810ac14e2043680f1c1a340d16006f042681e4c0cb607bd037781ccc0aee00d9003e807d4010e001303cb818e40dc606e101b280d8c039206b503548343c07760d31027581644152a01ed02c7820f203bf068d03458004c0f2e07bd01cf80e44034701a302e3407260d16068d03de801bc0dde06e3037080d94035306b101f940366010e005f002481a2c0d1a07bd003781bbc0026079702e281b8c0dc20581019980cc4065a0a2904e58206c0e6608250654800c401b20a7301cf8131419b60365069881ac4078207a0806cc03640cb6068b034681ef40b8a00490198828a4065a09cb0412801bc103606ef0399800c419520333040881604010e001303cb818e4197209c10610813ac171e099b069881f1c190600f10034806a4036305f902fd82eba0353068d03458004c0f2e006f065c816fc0b7a05bb02dc802b412ea01638088825e201b3068b034681ef40b8a00490198828a4065a09cb0412801bc103606ef0399800c40ff2001303cb8038c19520333040880554010e005f031c832e40b7e05bd02dd816e40f2604c3062281efc171e047b002d81d8c182e0d3103e3819d4007e00450078803dc0cae082904cd81f54190600ad0034825d412f20669010c826dc0352014703af401f600be0049034581a340f7a006f03778004c0f2e05c500cf8067414520793062280364065a09cb03998209408f6068b034681ef40026079700cf80684031a07db02e2828a400de057b00ce81e4c0986014503ca8206c00be0049006c80cb413960ca900718311419720825037781ccc0062005b001f807a403ca070300aa8021c0b7205d50372808f4184204eb03b18133c099a075f003e81f1c1a62067f00a8803c40cea0669010c8086c00c900d9834581a340f7a001303cb8067c0342018d03ed817141452006f02bd806740f2604c300a281e5400920d0106228206c032a07c9003380c440c7201c90450803640a82081900b1813f409ea01eb00ef8272c00e603070163801a403620403020381f5402ca01e300af406c60d1a068b02e28004c0f2e019f0514806540f9201a10037806740f2604c303de815ec009201c904508150409ea09cb040c81f1409fa070300aa80bac0dde01b102074078e0d1a068b03e28004c0f2e00e3005c8017c00de0cb902df816f40b7605b90305817ec015a0975001b8016c039b00c50058407260d16068d03de8004c0f2e019f00d0806340fb605c50514801bc0af6019d03c98130c028a07950024834040e06006700b280c440dde06e50371807240faa01cb032882944060a07d9045180dcc0d42060306654072600de068b034681ef40b8a001303cb8067c1452081b00d0806340fb6057b00ce81e4c0986014503ca8038c00920d01038183114032a07c900338036c00be0311065c81bbc0b7e05bd02dd816e410520403031e8041c007e09e3020a80c140616005b006a81e240032001b00e88192c089a00690216825d40a72003700e2c0e6c0f890163803781a2c0d1a05c5000981e5c033e0a2900ce81e4c0986070303de815ec031a07db00ca81f24034201f500aa80bac00920639037781504103204fd027a81f141396016305da81f54080608ad00d8c10540d52078501654058e0d1a068b02e28004c0f2e019f0514806540f9201a10037806740f2604c303de815ec0a8204f504e5820640f8a04fd040d806340fb6014503ca8038c00920d0103818311402ca00b9002f832e40dde01d900f1806cc0f8e0c9303a4800c40c8200f902018101c00b600af03ea8057c150a05ff005640516072a012b8288814ea00e7006f034681a2c0026079703148320c1671006780fa8026c00be0049034681a2c00260797031c801bc197207bd03778227c0f220c7b00338206c0fd6039f01cd833640c7a003f008382f240f8a09c1002d800c40e660c9304e581f1c065a01b3003982114176a018d00d0806740faa07db03c9822b40df206a103b0401ce0dde05b7045a4019e0d16068d03de801bc0ae207910155807d402860049000981e5c0c720cb902e380cc4033e007300338180c0c1a0601038d807cc0faa06df0382816dc0b620ad3026c82254084a04c104e0816a40255) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36503ec832dc15ee06a101b9813ac07a607630253801e418be0974802cc1a340d1607c503de8086c0736006f02bd8206c00be06ef000981e5c00b203f5035181b6419020739054781fca00b3006f034581a340f7a021b040d81f140dde057b000980e6c19be03b102e081904076603b701d58068c1396007d00a18021c00be0797065c816fc0b7a) (ReplayFast.packedGroup 0 0x1660c82092103e381bfc00b2079500718014c00ba04c5001f801141a02))))
def a11 : List (Nat × Nat) := [(44,0x2e012c09404642000f907883041740b805802b01540a6052028c12408a04302100fe07d034018408003c01a00b405202400c8048014008), (51,0x11907f828c0c2040), (57,0x8c828c0bc04001f00dc04001f), (62,0x11905181840b2040), (108,0x11905182040c2040), (149,0x8003e41d00d806b82e016e078), (162,0x8003e41d00d806b830416e078), (177,0x119042013409202400a0030010005), (209,0x4641fa0a30340184080024), (212,0x4001820bc05c02c0112040), (216,0x3c41600a3043021001e007), (226,0x1f20c105c8218108034), (228,0x4001d00bc05c02a4146040), (230,0x2680b403b81d007003701a809c048014), (239,0x17805c82a414608003f81a00b0040), (241,0x12805401e40d00300148090032008), (245,0x8c83f41f00a30340184080035), (268,0x6f03401940c6047021810804e), (269,0x8c83e01460680308100068024), (270,0x12c08c82b00a003c01800bc05a0270120080018008), (284,0x326164c17409e04e00e803c01c), (293,0x1fc0f805f02e0146036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x795069180f3c078e096700a18172c18be093b04cd82504011a00830078803dc04e70a9f06b6809b61286026b86aa81fd20107006f04e081a2c0d1a07bd0377834c4010601c9811d813aa0163006f034581a340f7a081d02bd827040dde072900e48336c1a1e0d308039c01b400de068b034681ef4103a0049002c827040af60d01040d8036400fa006700fa8021c0622001303cb818e40dde01ef036f81c14168e03f506878228c1a560d310182813ac1142087d029d401b60d16068d03de801bc0092005904e0815ec1a02081b006c801f400ce01f5005c8017c0622001303cb818e4197206ef0660817440b7e05bd02dd816e418f6039f01cd80e540f8a07950036820a4196e07d500e5807bc03e600f300188190400b6004500398272c016202658003802b4197e09748058c1a2c0d1a07bd036f81f1400de09c102bd83404016203050451803041a5200b68058c1a340d1607c5045080a6c052200c503ed802c408b6024d827c8150200e7007d00fa803640d16068d03de801bc0dde0cb7000981e5c0c720049041481f54039601f3007981f1400ce0311065c806dc035600f901268228c00e60307005680b640fc9024d834681a2c002607970037832e40f7a06ef02e1816fc0b7a05bb02dc817540e720d5d03018266c189a0c5f04ba822ec045b062b0253403ce0d16068d03de801bc0dde073306498310200db068b034681ef4072a079501cd81f14073e001303cb831ec00de0049002c827040af60d01040d8036400fa01f5006d8017c05d60639065c81bbc0c7a0107001f8016c006e003103dc81ccc192609cb03e38195c0366084500f98073c00da0d0f0446803cc0eea0d3d03b18028c043f02e300d1c0c0401a900f3834581a340f7a0d0f003781c1413960049002c827041a0200d9003380c4405d6001303cb818e4197206ef02fa80d9c13360b830275817e417b6023b00ed401b60092007d00fa803640d1a068b03de801bc0dde0c9303e38195c00260797031c81ccc139601b300f98070c039e084503dc8019c062202eb065c8170c0b7a05b902ea81dc40eda05f503498266c170605f9045d82f6c01e601da802cc036400fa01f5002f801240d1a068b000981e5c0c7207bd003781bbc00b2006d040d8087c0062073306498272c0f8e065700d9807cc039607d504148068c073e039505524068e00de068b034681ef400da081b03778012400fa01f5006c80164043e0031064981f1c0cae001303cb818e40e6609cb00d9807cc039607d50414818f4108a01c703ed8116c0dbe07b9001b8039c0af60067002f80bac19720b47040980fd41a1e01a300a181e54007e0aeb039d816440a720b4b02c9834f2043f006f034581a340f7a006d02bd81bbc002607c501cd8337c049a021f036c80f840fe5021f834581a34049a0795003681f140f7a082504e5801bc0dde057b000980e6c19be021f011e8206c076205c1032080164006603ab004d801240f2e0639065c816fc0b7a05bb02dc80fd4151a08a300a180f3c009604a704ba817e4158200970637808b400d60bd506648266a049b006d034681a2c0f8a07bd04128272c00de06ef02bd8004c07360cdf010f808f4103603b102e08190400b2003301d980eac110e024d004d8021c00be004903cb832e40b7e05bd02dd816e40dc606e100718041c007e0a8f039d821341a02036503c981ac40d6a065b01fa82bdc19b604ed03b180dbc15e20ac10130c0184049f0d6104ba408f60d16068d03de80e6c00de057b006c801f400ce01f500248004c0f2e0639037781f6410520cb703ea8072c03de01f3036f82ac4035e01b303ca81f240f8e04fb0230814fc19ce0804810fc01bc0d16068d03de801b4103607c50377815ec0026039b066f80ec40b820641002c800cc006a03ab04128272c01b2007d0033807d400be0311002481e5c0c720cb902e1816f40b7205d500768068c0fb20829065b81f54039601ef036f82ac40b2a03f503ca8015411460047054e8317418f2075880d1c1a340d16001303cb801bc0f7a081b0076815ec00be0cb9037781b8c0dc201a301fa81ac40db207f3001f8223c151d01a3834681a2c00260797003781ef4103600ed02bd8036c00be0311065c816fc0b7a05bb02dc8228c02860795001f80a0c0e7600d106808006400360a5f0034825d20287068b034681ef41146006f02bd8206c0136005f000981e5c197205bf02de816ec0b7203cd01e78129c12ea0041056081cec1a01006d802c8036400fa006701558050c01360049034681a2c00260797031c801bc197207bd0377816fc0b7a05bb02dc81c5c0e2206e303708171c13b6079500d181f14071e081d038f8092c17fa03b101d580ecc114603e301e680f3c0b8207e903ec81cbc094e063b003681e64197a078d01b181e4c16e2013d02ed825d40bf205e3010dc209c1335006d834581a340fb205c1031d8272c0b8e07bd003781bbc0026079702df816f40b7605b9038a81c44141e003303e4825d40bf2004105608025c1a1202370690801b40faa04d300f5c128c08ed01a382e38036400fa02ab034681a2c0026079700f58245413950059806c801f40556068d03458004c0f2e01a304e5801640436091502e34086e00b2068d03458068c139600d9003e80aac049a014300438017c0092001303cb818e400de0cb903de81bbc0b7e05bd02dd816e40dc606e1040d815ec01ce021b031e8347c00a6005d00ef82134098a003f03c9807241a02036503ca8196c1a1e06b1009e8204c07ea03cf0253825d418be011104cd81f1c011a0c93004082bdc1735021b803781a2c0d1a07bd02bd8206c00b201a304e58036400fa00670155807d400be031100248004c0f2e06390377820a4196e07d500e5807bc03e606df00d7806cc0f9207c702308324c08f601df02628165407ea0d01047e814ea00b3068d03458068c1396024d00438017c0092001303cb801bc197207bd0377816fc0b7a05bb02dc81b940dc606e103e28086c1036057b01cd8337c076203ab01db801640b81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10701fa81b640fe5008383208282200e7006f034581a340f7a057b002c827040dde007303108197c0cae07ed0275401ce00be006f034581a340f7a081b0036820740062001303cb8039c0c820cb90043801640162005b02bd801240c7206ef02df816f41a6a097302e4833040ba205c502e1801cc038e01cb00e181f6c0faa0829037c8073c007e) (ReplayFast.packedGroup 0 0xb18276813ac0f8e07d5026e81d8c09a20083066f8221c00f2004d0047802361146))))
def a12 : List (Nat × Nat) := [(44,0x11905181a00c2040), (54,0x2320f905c828c0c2040), (57,0x4641fa0f9051818408002d), (65,0x9602b00fa06c01a80b405200c), (70,0x2000c105c02c014609803f810007e02f), (88,0x4b825810007883a01a00c105c02c014609804302100fe07d03801b80d204e026010006002f01680a401c00c), (121,0xa3030817408002c), (161,0x8c83e417e0ba05b828c0fe04001c00c005e004), (209,0x26c0b603f81ec0be03e01c00dc064026), (228,0x8003c41d80e806802c00da069), (245,0x1f40db06b835419e0cd), (269,0x12e08c82b80a003e01800bc05a026012808001c008), (271,0xbe04d81f80b604001fc0fa06c02f817007c03c01c00dc064026), (278,0x2ca828c13c03b), (286,0x2320f905e82d414607d03c018408002e), (294,0x8003f41f20f607403600f0075), (295,0x5d028c138092045021810803a009002800c004), (304,0x1740a304e024811408604200bc05a02b009002800c004), (306,0x377028c12408a043021006a01900a8048014006), (309,0xbf459304f027003c01c), (310,0xc4459304f027003c01c), (313,0x1bb8c42593061028c13c05a02100e803c01c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb182e18171412a6094f04a4825840b7e05bd069a825cc0b920933049c824fc12b608d304af82504128e093b04a68172c12ae06c10042c1b1413c90073803781a340d16005900358171c001e084703c981c0c0f7a06ef044c8082400da0c5b06278270401b20067018880bac009205bf02de834d412e605c90499824e4127e05c502e181c5c0e2a0713038881b7c0afe03f3040980fd41a0204eb04438228c0ec6036903918076c15f204d303ed80b14058602c704b88116412de095b04b68257c128e094d04ab8018e09220c288007c01b400d605c7003780164138200d9003e80aac03ea0155006d801240d1a068b000981e5c0c7207bd0377831ec001e07db00e380a04054a0269013381f140f92038f01cb81e540f32001f010b8278c0f260829065b81c0c0f0a07ff00f78117c0829000f834581a340f7a001303cb831ec00da00590037801ac0b8e0c4f04e08036400fa00670155807d4017203110024818e40dde0717038881b9c0dc6006303b18089c010a07c7037f813c409d60c6f02bf80fa400e6079501c880e3c0f3207c5010b8323c04d2079300068003c054a050905be81f24050a045501c1834fc0829007382e380a0c054a02dd016b807b406160107065b4018e0d16068d03de8004c0f2e0c7b00368016400de006b02e38316c138200d9003e80aac03ea00b90175801240c720073037f802c4071e039703ca81e6405060217015281e4c04ce0b7d03e48018c08aa04150201807860faa01ab80e5805960ca201ee8031c012400d605c7034581a340f7a02eb005c80aac00fa00d9002c801bc18b6006d000981e5c18f600b101c781e540506007306278270400ce03110377815fc116a0d0105cd8059400c60cb700f08294a02cb006f034581a340f7a057f036f81bfc0b7e05bb038a81c4c037201af03e48114c0982049302488137c13fe0ae1034a8289a016305c7034681a2c0f8a00f9013482bb4054a02e70141809fc0ed20795005a80e44006207988031c1a2c0d1a07bd00378012400b209c106808004c0f2e0c7b0036801ac0b8e0c5b06278036400fa006700fa8036c0136005f018880bac0c720cb903778170c0b720a49041a81f140faa038f01cb820a4174a079503cc82e84020e003f01418082415820095002d8035406160063001981a1c1751007380368016400de006b02e38313c138200d9003e807d402aa005f0175801240d1a068b000981e5c0c7207bd037781c540e2207c7032b806cc108a05f3041a829240e0a057f00a881f540f8a04eb0414804e409a6079302cc81164080604148036c016400de006b02e38313c138200d9003e80aac03ea0155002f80bac0092068d03458004c0f2e063903de81bbc0e660c9300798272c0f8e06570422807cc106a070502bf8071c0faa04eb03ed820a40ec6006d063d801cc054a007f818080ba200e7068d034581ef400de06ef064981f1c0e6609cb01348099c0f8a07c9060a804e408a6041b03c9401b600de068b034681ef400260797031c81bbc0e6609cb00fa8036400fa0c9303e3821140afe005900358171c189e09c10382813ac0ec6004900798195c03e601c703ed81b7c0f7202eb044c8211c07e60b4b007681e4c110e03b10050401ae00de005904e08036400fa01f50175801240d1a068b000981e5c0c7207bd0377815ec00da006b03dc81ccc192600f304e581f1c0cae084500f981b7c0e0a0b4700e380744110e03b103ed81f1408b604c1003981d8c105a0585048381f2200e7068d03458272c00de07bd02bd8206c138206ef039b813ac0a720a05027e811b200d700d9003e807d40d1a068b000981e5c0c72006f00398272c00d60705037f823c200d7068d0345801cc1396006f03de8206c0c82006d02bd80164138200d9004380bac0dde00b1003f81cdc09d60215011d81e4c02ca006b0018803e41242058503e381f2416fa07cb063181ac419f90165806c801f403ea068d03458004c0f2e0639003781674108a072500f681f1c16fa01b9034b820f200ff068d0345801cc1396006d006c801f403ea001303cb818e40f7a006f0377801fc09a2036903e382d1c1089007f803781d8c0d1a068b00398272c0f7a081b0320801b40092005904e0815ec1a0200d900338021c00be031101758004c0f2e0cb903778170c0b7e05bd02dd816e40baa06e30370801ac01ce0031007c8020c14ce007f05768313418be016500308018c00d2097500208016c109a036503c981ac404160211017f822da02cb068d0345801bc0ec602eb00398036400d609cb007c816140f92008703de8206c010606050320800c400fe006d0024801641382057b0680801f403ea0165000981e5c0c7206ef041481f54039601ef00f980584168e046100d5819fc120e0d190046c0b1c05cd006b834681a2c00e609cb003781ef4103606410036815ec00b2008703778004c0f8a0cdf044380eac0766006b003c8299c00fe0c4d0046808f418b6029a8046c16fc0b7a0d3504b9825940b96093b04a081a340d16007304e5801b40f7a006f0024801641382057b06808036400ce0311017581bbc0b8605c506608174412aa095104a58258c00c2095d04698250c12c205cd04a4824d4129e07f5036281b6405fe09588035c1a340d16007304e5801bc0f7a081b0320801b40092005904e0815ec1a02009b03778004c009a066b001980a640c0a0c4d02f7801ac0536008d004c40a6e00da068b034681ef400de06ef02bd8004c19be07c500248016413820d01040d8036400ce031102e1816f40b7205d50414808f40faa029b01048072c123d0299834581a340f7a07c50036801bc0dde057b00098337c076603ab00398272c110e081b03208012400b209c106808019c010e031103cb818e41972099b003d8180c04c20829011e81ce40faa029b045180a1e03960ab48130c16fc0b7a05bb02dc81a340d1605f90130402c60d1a068b00398272c00de07bd040d8190400da0049002c827040af60d01004d8021c0dde00130309818340cbe0657065b819440161) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f500aa80c4405d60049034681a2c00260797031c81ef40dde000f044c8211c01da07930381801cc108a07c700d581f541052023b007d808f40fb601c7014080a661062091d013fc0b640549023d82018331201f705c7038b81c440d1a068b007d81f22047705c7038b81c440d1a078505be803ee04ce01af01528142c106200fb010ac0c0405c9) (ReplayFast.packedGroup 1 0x3ee0f26010f03e4401ce0dfe0b8c8007c01b400d605c7003780164138200d9003e8019c0556))))
def a13 : List (Nat × Nat) := [(7,0x2320fc05181f40c2040), (49,0x8003841b60d806b834019a0a0), (53,0x11907c828c0c2040), (54,0x119051818408002c), (57,0x4001fa0f10740334160070), (63,0x2f80fc04001fc0fa07703a01b00be05c), (66,0x2de164c1b609c), (70,0x17c07e02000fe07d03a01b007803b), (88,0x6ec05d028c0b403a), (125,0x1a80c8043021009a045), (178,0xb0038010006102f016009e020), (213,0xb0038010007f030816009e020), (240,0x2c00e0067021810808003f81840b0020), (266,0x2f80fc04001fc0fa07703a017c0b803c), (286,0x74035c1aa0d00678324188048), (304,0x5d028c13802f01680ac01e004), (319,0x2f00f804001f40f607903b01740b0038), (323,0x17e07f01fc0fa076037018409e03e), (332,0xbf05e02c00fe07c038010007f03e81e40ec06102f016007002f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c2806cc01bc0d16068d03de81bbc18be0c4d031e8003c0092001303cb818e4197205c302df816f40b7605b902ea831ec072a039f01cd81e540f8a0a8f001f819cc013200ef002d819fc0bc2066b04ba81d6400d2028d016780c3a00af01f7010180be40d16068d03ea81944009201cb000981e5c0c72006f065c81ef40dde05c302de816e40baa08a30036806b402c2015f006c8015c021601070081803ec0e660c9304e581f1c028e0121031e826840bea09d700a78305418060123009682a140f8a088703c981f6c15de00e7005080e7c1a450121834581a340f2a006f03de81e6410360391044f8092a00af006f002481a2c0d1a07d503de8228c035a00d9015f81bbc00260797039c81a8400ae0799040d81cd410d601de802bc1a2c0d1a07bd00248228c00de06ef039c81a7c0d4206a30628835740faa01ad006c819440396020300368057c02c201f7010080be400b2000f000981e5c0c720cb902e281c5c0e2a071303888070c13420ca903208272c0f720c93007981d44182a0c0303e381d8c09ce0b9d03e28221c075a0cf900a38052407ea00e705768229c05c6066f0134825c4058e0a29005880e7c072a096d03ca825bc0242004700978335400ad01c3800781a2c0d1a07bd003781bbc0026079702e2816fc0b7a05bb02dc8313418be014b04ba8048c0bc2013103c982fdc036b04c30514406b618de014d811b8314201b3006f04e081a2c0d1a07bd037781f54009208a300368080c00b2065100e58003c00260797031c832e40b7e05bd02dd816e402c2015f0339803640f8e0c93007d81ce41aba06a1064a8190413420c4d062f804c412ea014b8116801a20263068d034581e5c0b8a012302f0804b40262079305fb81f6c081e045d0514403ee0d16068d03de801bc0dde00490451801b40ca2000f000981e5c0c720cb902e2816fc0b7a05bb02dc8042c020e0103031d81e5400d209a1062f825d4024605e1009681e4c0fb6078d069182fdc072a0a28806cc1a2c0d1a07bd003781bbc009208a3003681944028e0149006c81ce402160107008181e5401f6079901c88226201f702f9002481a340d16001303cb818e400de0cb903de81bbc0b8605bd02dc817540c7a0b6f04d081ccc0bea05f100a78272c182a0c0303e28221c19f20aed0333822da01b3006f04e080be40092068d03458004c0f2e0639065c81ef40dde0717038a81c4c0e2206a1034f8325416de07b90399803cc0ea20c1506018272c0ec607c5044380eb419f202e305768199c058e0971069c802c200db0603030081ce200b3068b034681f540ca2004900e58004c0f2e06390037832e40f7a06ef02e28170c0b7a05b902ea81a9c0d6a0705038181bfc1a12079303e3806740356020300368270400b20c9504518085c1a76073905148180417b2010b0081805841342007d80a38275a00db01ff010181a340d16006f037f81f1c0e060793035381f5400260797065c81ef40dde0cc102e8817140b7e05bd02dd816e411ae013d0088825d4197e006903158129c0d7e06c5051281804101a006b80b08019e029a09a0802cc1a340d16001303cb818e40092006f038281c0c0f26019d00d580c840dfe07c703de81bbc1a1206b500e58003c197205c504e083254042e020b0108828a400b209cb003581f1401ce0067066381cc200d7068d0345801bc0dfe07c7000981e5c0e06079300ce818e40092070500d581ef40dde06b504e0832540b8a02170514801641396057b0105807e4064202f9068481abc0d72065100e5832e40b8605bd02dc8175407360c15044f80fcc16de05f3011383174110e03b102fd82be4149d0067834681a2c0026079700ce8003c009206390037832e40b8605bd02dc8175401ce073100148000c015a08b900de80c1a00b30651000781a340d16001303cb818e400de0cb903de81bbc0e66082505b78039c190605fb001dc02b40051000f802481a340d16001303cb818e400de01f5003e80364001e0705037c80782001f006d034681a2c00de07bd0377801641382006b02e38313c001e09cb02bb801cc0f8e05f3032b801241a020c5b006c801f400ce02ab00fa8055401360087002f80c4400260797031c832e409d607630267803ec035601ef0497807b40faa01d100e78070c0fb6084b00da806b4105207c9031d8266c0c0605f900a581e4c042e08470103804e40f320c7b03e280e440f2a0283008380a94061604ff013180a6c0aae03af01df80f041a62007b001d80982053705c302de816e40baa027d816880b54116d014b80378171c189e09c1034581a340f7a0577037781f54174a082902758133c0ec6007303e38340418b6001303cb81e3408060455010b803b4041204290207810540d620b7f011d8052c1146029b013e80a9405870683018540a6e0c7605c302de816e40baa08b7051180184150500fb834681a2c00de07bd0377801641382006b02e38313c001e09cb02bb801cc0f8e0657039e801241a0200d9003e8019c03ea008701888004c0f2e0639038a81c4c0dbe00fb03c981e34047608a3039181f6c08b2029b00f980c1410960283026081e54092602c181e68137a0537068d034581e4c08b201cb00e881f5409820403023e81e040829023b834581a340f7a006f02bb81bbc07ee09e101bf80f041a5607c4807dc016400de006b02e38313c0d16068d03de81bbc1382000f04e5815dc0e7a004906808036400ce0311010b8211c0f320c9501c881a840f2a0283007d81f6c038e072305298228c0e7100fb834681a2c001e09cb03de8016400d605c704238085c0f32039703e28036400fa001303cb831ec0556004901c881e54050602a5013781f2408fa06df00378313c0dde09c102bb81cf41a02006701888114c098201d102488294c060a08a306bc4003e00da00590037801ac0b8e0c4f04e08036400fa01f500aa801240d1a068b000981e5c0c7207bd03778003c0aee007303e38195c0366084502f98089c03e606df038280544038e01d1027581f6c0a9e04c1022c8114c01f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60100b08296c00ae01fb00fb807f40642005900078004c0f2e06390037832e40f7a06ef02df816f40b7605b9031e826840bea0c4d062f803bc01f60c7b006c8171c033e0bf700148178412ea00ad003481f14071e0c1503ca80184007e0098807dc1a2c0d1a07bd003781bbc113e03f50182815ec0b8e02830125403be0d16068d03de81ac40db2) (ReplayFast.packedGroup 0 0x91844f80244005200ad01cb81f120133068b034681f540ca2004900e58080c046e))))
def a14 : List (Nat × Nat) := [(7,0x8c828c0c2040), (29,0x46014609802c00e006a02000f0064010006), (43,0x58419c0a3040018408003f), (44,0x1a20ce05182000c2040), (51,0x1610280134096045018008001c008), (53,0x1610a703380dc05e028013c09a045018008001c008), (54,0xbe058028c09e00f), (62,0x13c09a04b02100e804401e0090034014006), (72,0x4601fe0c1054828c13008604201600800380100064010006), (76,0x16106702f8146080030810005e029), (108,0x5f826c12e09403e41720a304001b80c205e025811c08003e01780a401c00d), (144,0xbe051810006c028), (152,0x8c03a01a00a304c02200c204f02380a401a007), (165,0x2ca828c13c01e), (166,0x1dc0be05181fc0de04f), (214,0x1e20be05181fc0de04f), (218,0x3c41d20c90610218108078), (225,0x1a00a304f02200c204f023810005200d), (285,0x2580fd06802f81460a003c81a4080029), (318,0xfb03f81ec0e4066032016808402200f007002400a), (352,0xfe07783a81cc0ce06082fc16e06e), (353,0x17e07f02000fe07603a81cc0dc03e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a9020081dd40ec601ec8080c1a2c0d1a07bd036f801bc0dde0c9303e381ccc139605bf02de816ec0b7205f5062f817c41806077503b9825d417b603dd03b1801a4029602e300808125c05e2035d034c82f4a01af068b034681ef400de00490005815ec00260797063d80e6c0f8a013900ce81e4c09860d010007832e4119207db045381f2408ae039f01ca8026400b207d503288072c0c7206ef02fd8006c008a002f00b080f741a1e017f007781d24081e041503e381a840d520401039c8041c0c7a01df007981dd40ec601ed00fa80bb401ba0d3d0052c029401ad01f580078004c0d1a068b03cb801bc1972063903de831ec005e009906128016c05e600ab069e407b6133e015080efc00c40be601c383f88016a02ff05fb04c78057a02c3068b034681f540bf6006f03c98130c0026000f03cb832e40f7a0c7b01cd81f14114e07c9022b80e7c0af600990328818e402c2017f00188016c0fe2099302f9803bc0e9207c680bfc1a340d160793000981e5c00de0cb903de81bbc107207710207817d4080e09a880b0c1a340d160793000981e5c00de0cb903de81bbc0c8a064102758324c01e6083903b881d8c0f8e040f020d8101c13150139800781a340d16001303cb818e400de0cb9007fc00a400560c19007f4002e0d16068d00098003c0f7a0797063d801bc197208c903ed80264006a005903ea81944009201cb031c81bbc0b7e05bd02dd816e40dce06e102e38067c0e3608350141800a400560c19036f815fc01e601bf000d81904015a07c501bf80fdc11460139022c81304092a049700a5825d418be0009000581f2406f20503015282c44064a099d03ec822c40eb50139834581a340f7a039702e38026400260797063d8012400de0713038881e4c042e0bdf026380c94055a0d01009c8053e0f220304804cc1a2c0d1a07bd000981e5c18f6000f031c801bc19720799040d81e340722039702e381e4c0f2a07c500cf8329401230731002bc03fc005100358007801240d1a068b000981e5c0c72006f065c81ef4057e009103ec800ec006a0799040d81e340b8e079300cf8015c18f6039101cb832940e62002903ca803fc0f890057803781a2c0d1a07bd040d8171c0dde001303cb8226413b600d8801ac02440076068b034681ef400de079103ec8015c04020321017c801640faa065100248072c00260797031c832e40dde0717038a81c4c0e2206e503718026401b20035059a831bc046a023300d68052c0ea6075b01b880f240d42014f04d0832a40c8209cb05fe81ee4192600f303b881dd418f203bd01dc835340f8e076305ce820b412e202e30316819bc12de02c704b6802c2029f068d03458004c0f2e006f065c81ef40dde05bf02de816ec0b720c5f00e1825d40036004504c8400ee0d16068d03ec81ef400de06ef01e983572006b0717002480c8403960305018381a1412e201f9034681a2c00260797031c81ef400de06ef02df816f41a6a09730660817440b8a05c3038a81c4c0e2200d9007182cd4051e0283001d828a40f8a082502bd8272c19be0c5d016280b1c076203ab01d9825bc153e00b102e08250c12da064102e6800d4044a093500a4c299c0fe900d9800981a2c0d1a07bd03ca80f340fe5003b834681a2c0026000f03cb801bc197208a703e4807fc0ca2004900e5818e40f7a05c5046482cd40506029503ed828a408ae057b029d827040986079300ce800ec027d0099834581a340f7a006f004881e440fb2005700fb8080c057e032103ea81944009201cb006c8042c079a03e901ee81e540132039f01cd81f14029e03d300a44053e0d16068d03de801bc0dde001303cb831bc1a02075304e0811ec0ee10149834681a2c00260797002481f5403960057031c802440fb207bd03288080c01b2010b01e681e54166a03c9025380c84057e006f03c880fa40132039b03e280e7c18f601f70007832e40b7e05bd02dd816e4060a015f0305817ec12ea00ad009ac00dc025f0b1500174042e0d16068d03ea81ef400de06ef0036806b402bd00d9834581a340f7a006f004881e4400ae0203010080c8405f2005903ea81944009201cb000981e5c0c720cb9037781c5c0e2a071303888036400da01ad039c8357402c20305018381a840d3e0665033d819dc0d0a01c304b88268412de0ca903208272c0f720c93007981dd418060887016380eb40f8e0b9d068a802c40207066f04b6403660d16068d03de8004c0f2e0c7b0037802440f2207d9002b80afc06420059002481f540396000f031c832e40b7e03cd01e980fa40f2a0bb1059a823240fb6009901cd81f14114e07c9022b8036401de003b03c98130c1a020415018280a54089200fb8216815020077000f034681a2c00260797031c801bc1972019d0091800ea01df040704e14036600de068b034681ef40a6a0283068080c1201330049034581a340f7a006f03778004c0f2e05c700cf80a0c13b603050637834b20123005700ff807ec03ee020300fe80afc0642068b034681f540ca2004900e58004c0f2e06390037832e40f7a0601052d808dc02c20091004c818f4134200ef006c80e340b8e079500cf804d4187d00ef803781a2c0d1a07bd03778004c0f2e063903ea8180419720651019080afc03fe005701018012403960a5b0048802640c7a09a1062f808dc03f601f7002c8003c0b8a089f018280c1c0cee06850077828a40af608a10117805fc01f600e3001f82f4c0e76036f01e9814ec113a01c3022e81634067d00fb831e8170c0b7a05b902ea81a340d160795014b80f34158209b08077c072c0d1a068b03cb81b9c0dc60bf7061f80f1201330049011b819440396000f034681a2c00260797031c801bc197207bd0377816fc0b7a05bb02dc81b9c0dc6081b03c68171c0f26019f0091804d4060a0c3f014281e54079e038d01e382264070a04a703c480d3201230203002481a2c0d1a07d503288072c14b6032100078004c0f2e06390037832e40f7a009903cc8206c0f1a012102e381e4c01ca0c3f00cf8048c0121) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7bd000981e5c18f6065100248072c0c72006f065c826640fe2005b001f803340192014e8080c1a340d16001303cb8003c00de0cb9031c81ef418f6000b01cd81f1401ae00ad001781e240092057b009c806740f2604c30680823240fb608a703e48115c01320035002c81f540ca201cb03778324c01e607c705da80404124a015f00778103c082a) (ReplayFast.packedGroup 1 0xc983288072c0dde05bf02de816ec0b72010100188032418be05f304ba81f1c00d2074900788027c080e00b700a7c05ac02bd00c9804c81a2c0d1a))))
def a15 : List (Nat × Nat) := [(5,0x7c03381720a30400184080037), (26,0x2c20ce05182000c2040), (29,0x51827c08002e), (43,0x8c028c13005801c00dc06a02000f006402e008), (72,0x11805182600c205802480e006e0350100078032008), (76,0xb90518184080028), (82,0x26c0b603a80f807003701a809802c015), (100,0x7c83c41d00d706a834019c0c906082e41680a8051821810808003f81b80c204f024010007003701a80c005201e00b805001c006), (107,0x6702e4146080030810006e007), (108,0x1700af0518278080036), (119,0xd7067031c146047), (125,0x10007c83d81d00d806a834c18a078), (127,0x2300a304c016007003701a8080032008), (129,0x71637683900ea045), (133,0x14e06702f814607f02f014008c040), (151,0x25011805402600ee03801b80c00520240100064028008), (154,0x4a02300a804c01dc07003701a80c005202000c8050010005), (156,0x28c0c205802000e006e035), (164,0x2df164c2580ac04f02700fa06c01800b404801e), (167,0x9a83380dc05e028013c08c00e), (191,0x33810c06e02f014009e0460130058010007), (225,0x2a00a003801800a404c0240100038018008), (239,0x54014009a03801a80c005a029013008001c008), (246,0x3300d805c02801340880300100038018008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78905f480ecc0756089f002482ff4001605bf02dd81c5c0e260b7d000a800d4057e071b049780744039e07db023b8100c08aa08b304558111c0d36028501ae81fa40a35003583c68171c0df2029f067082704108e0283011e820da002b006f037c81a2c0d1a07bd02df816ec0dbe057f052b802fa0017000f002481a340d16001303cb818e400de0cb903de81bbc0faa01cb032880164006a000b044f800540f8a081d04e58048403fe05c705f48067c0e360835001481b7c0afe01bf00d9806dc035e03f503e381f24185a0203022f82df419ce04c103b78081e0dae0709025a4080e0d1a068b03e481f14179a050302e381e4c108e029f015b82bfc11ae0c9080ffc1a340d16001503e28002c0026079700ff80806033e019480ffc04840d1a068b0005801bc0f7a0015040e8272c0f8a003503ea81944009201cb00078004c0f2e0639065c807cc005201af01f581f22032b006f034581a340f7a057b000981e5c032a019d03e4805860f2604c303e5404860d1a068b000a81f140016003503ea8012400260797031c81ef400de06ef00908206c0af600e3007681e5403ce01ab00b081b7c07e901e7834681a2c032a018d00d081f240fb6016d828882d4a02c3068b03468004c0f2e006f03de80484103600e303ca80f340fb2000b0377800540af60cdf01f0803b4103a09cb03e2800d40faa065100248072c0c720cb900d5807cc036601af03e381f2409f6046105c4814e419ce079304e0833bc0fb50121834681a2c0016006f03de80054103a09cb03e28227c006a07d50328801240396001303cb818e40b8e0be900cf81c6c106a00e5036f806cc035e0795012581f1c0f9203cf0397802ce08a60ce6800ac01bc0d1a068b000981e5c0f7a05c5000a8039c01d6081b0514400560d16068d03de80124024208a3000a8002c113e005903ea8072c001e001303cb818e400de0cb90377817140b7e05bd02dd816e4114e0029001781f24031a019f00d0806740f1207db051481e4c1796081b02bd8130c0036053b0680814e40f9608a1027e813d4060a09cb018c80c7402c2081301f98343c015e00b3001b82234013e024e80b0c01bc0d16068d02e28004c0f2e019f0514806740f2604c303de81aac0d6203e1060181e1415a90121800a8002c00b2068b034681f540ca2004900e58003c002607970037832e40f7a06ef02e2801b4035a012103a1823240272016103ed8067c0342019d018f828a40f26015f02bd8130c01de03f503588103a0243000f034681a2c00260797031c801bc197206e7037181e540712012103c4805ae01ce002e80b0c002c113e0049034581a340faa01cb03de801bc0dde001303cb817140e86013900cf80684033a0a2903c9815ec098603f5029d81a8c11420a51039c400560016089f034581a340faa065100248072c001e001303cb818e400de0cb903de81bbc0b8a00150003805840e62002b03c980634033e01a103c681f6c1452057b0261814ec1a020145045081e540f1e07d9001d805ac080e016d01fa81a8c0e71016d834581a340faa05bf02de816ec0b7208a301e481e94094e05fb04ba405ae0d16068d000981ef40f2e00150007801bc1972063900b0800ac033e018d03ed806840b8a0a2902bd81cc40f2604c300a2816fc009207d500e581e540f1a000b044f814ec1142078f001d82ec40fb2000d03e4814e409ea09cb027e801640dde07490207810540f8e06b1035081aa4085a03f501f981d040ee6044d0451833e4064e08b080b0c1a340d16001303cb8001c002a000b044f800d40faa065100248072c0c72006f03de81b9c0dc6078900128032403560139005681b7c0afe079501c4817ec003a05e1054680e14114607db03ec814541a81000b801a81a2c0d1a07d50328801240396000f000981e5c0c72006f065c81ef40dde0c7b004c8002c0f2a038d01ca80e3c0722006d00d68171c0f8a019f041a800a4005600f3000381904006200c900568177c0bc200d784868016a01930cc102e8816fc0b7a05bb02dc81a340d160cbf06664002e0d16068d03de8004c0f2e0c7b0007818e400de0cb90660817440b7e05bd02dd816e40016039b03e28035c01920cbf000c82e5c12e900c9806b81a2c0d1a07bd0037801240016057b000981e5c18f6039b03e2804e4033a0793026183404033e000f065c823240fb608a703e48115c073e0099002c81f54039606390377817140b7e05bd02dd816e4015a002f03c4803240c0a0603030581d6c0c02006d02b2800ec114603e701ee8052c12ea003700b58100411ce040d03548058403ce08dd00b6807d40856044305128150403fb0627021780d6a03eb04570225814940875016d834681a2c0f9205bf025b81c240d820b4480b0c01bc0016068d03458004c0f2e07bd063d80e6c0f8a013900ce81e4c0986000f065c823240fb608a703e48115c009207d500e580264073e057b06808035c015a06390017803240c0a060b0377801b40eb605650451816f40b7605b902df818040076014b04ba800dc02d6040104738180c07ba07d901e48058407ce0035002c82ed413e604c10220810ec09fa04f504e5803e4120a07e103b18072202d7097f04bb8016c019b00cd01824058600760035002c81a2c0d1a07d500248004c0f2e063903de801bc0dde05c502df816ec0f7200f3041c81dc4176a0a6f05a881244144900c9834681a2c0026079703de8002c073607c5006b802b400de004902bd831ec0272019d03c98130c1a02000f065c823240fb608a703e48115c0132005903ea81944039606ef02df816f40b7605b90064818440c8a063d0320813ac007600f303b18052c12ea003700b08057c01de040f0350820e407ba073880b0c1a340d1607bd003781bbc192607c703c98004c0f2e0cb900b6825f40836040106018103407ba0101835081ce20193000f000981a340d1607970037832e40c7207bd063d8002c073607c5006b802b4005e004902bd804e4033a0793026183404114e07c901cf823240fb60099002c803240fa9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x793042380a7c05fa02b7017282bfc027e02c702f08093a002b068d034581f140026079702e38067c00de0cb90007818e400520c2d05e68140c005607bd040e8272c036e001503c98211c053e02b7057f804fc0bc20c90800ac1a340d16006f03de82074139601b303e3806e40f8a001303cb8171c033e0cb90007818e400520c2d05e68140c0056) (ReplayFast.packedGroup 1 0x486071608c903f4807ac0fb50059837381b8c0d1a068b014180e02006b068d03458272c0b8e05bf02de816ec0b72))))
def a16 : List (Nat × Nat) := [(5,0xce05182000c2040), (10,0x7c03541700a304001840ba0540280100070034), (26,0x1f80f806402e81700a304e02000fe07402e01600a003c01c005c02a008), (44,0x1700a304b01fc0f2077), (89,0x1e20e106b835419a0c105e82d41460a0), (100,0xa300f806402e004), (102,0x2fc0fe04001fc0dc05e01f00dc04e017), (107,0x19c0a803701780a004f02300e0060029013009001c008), (128,0xbe058028c11202e), (144,0x4601f40f606a833c19a0c105c02dc1640a604e026012c092045021810806101c00dc032008), (176,0x2000f907883541700b504302100f0048), (181,0x11804c00d405202000c8058028008), (182,0x8003e41b00d706a82dc16a078), (202,0x7c82e016a0a303c01840b2040), (243,0x10007c82dc16a0a303c01840b2019), (250,0x3e41bc0dc06b83541a40c405c82580ac054), (254,0x7a83701aa0d305e028013a08c), (256,0x7c82e016a0a30308164080019), (259,0x3f81be0d6069833817e05e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x403011e814ec1a0208ad029c81d24080206b10354813f409ea07c701f98272c0cae0d0f00d98004419f20775017980bd4064e0763004c80542004b068b034681ef400de06ef0005820a40006081b031e81be4001e001303cb818e4197205bf02de816ec0b720c7b01ca80e7c0736079503e282e7c1192003f009c81f240fb601a100ce81e4c09860403011e822b40e92040103e38195c004a00a10687820e4007a05f300ef803c400b60c8302fc801a4015a097f04ba400960d1a068b000981e5c0f7a0c7b000180e540f2a039b03e2804e4033a079300378002c0df2000f065c82e7c0f9204c3046481f6c0806074903e38195c034208ad035481a84047a04010024815ec1a02019f0377820a41036003f008380e7c0c7a04fd02a08143411420025018d8057401ba00df01828016c03b20b770018813740eea008f03b18028e0c0a01508012c1a2c0d1a0795000981e5c00de0cb903de81bbc0b7e05bd02dd816e401a200d50012800640036009f0051801a400b60d6504ba402860d1a068b000981e5c0f7a0c7b000180e540f2a039b03e2804e4033a079300378002c0df2000f065c82e7c0f9204c3046481f6c0806074903e38195c034208ad0354808f40802004902bd83404033e06ef04148206c007e010701cf818f40c7200110399803cc1a7a077504e580bc405e602f5017c80c9c0ec60151004c818140a820243004782edc17490099834581a340f2a010702e1816f40b7205d502868228414be0ab5006882cac039e001b04eb400460d1a068b03e2818f4002607970037832e4006201df002d8320c0bf200bb0056802ba0007006f000581be40d16068d03de81bbc1052000f00248004c0f2e0639065c81b9c0dc605c700cf8000c18f600990014800ac0c7a07890008804840272000703ca80324071a038f01c8802b40706001d02ef80a140fb600a9043d83384039609c106278085c05fa02af01f680fbc1a1e04eb03c9808ec0ec6045506a380282015305c7034681a2c002607970037832e40f7a02690054802ac1396005b02bb80ab401120d2b01504072e0d16068d03de801bc0dde0829031e8171c0df2001303cb832e410f60ce104e08085c055a0793002d8100c08aa0031041c8103a0243068d03458004c0f2e05c700cf801bc1972000f031c81ef400060c7b001480044185a002b03c481bbc00160829004c818f40df20049038b81c4c0dce06e103e280e3c072e037f01bc81e540a0608c9001f81f6c10f609c106278085c15a6079305058100c08aa023d004ac10b408910011834581a340f7a006f03778002c10520003004c818f40026079702e38067c001e0cb9031c831ec005600290024816fc0b7a05bb02dc81c5c0e2206e7037081f24174e0b3f000880024071e039701bf80de401920795013880a0c020e003f000d8142c19c2087b04ba815dc0e6602b104e08313c00d20ba50680801ee00c200948001c171c001e068d03458004c0f2e006f065c81ef40b7e071703888000c0f920ba7059f8207417d209cb01d98099c0fbe0015828582f32000705c7034581a340f7a006f03778002c1052000f000981e5c0c720cb902dd81b9c0dc2000305d382cfc119e081d01db80eac076203b304e58170404ce01af031d800540f8e0cf1032b817cc044e092703c980d0405de099703c68352c00f60033013040056001e068d03458004c0f2e006f065c8171c00060b3f000581be40f7a06ef000a82704108e089903c9803b407fa0121011e81e54016708c903ed40056113e0049003781a2c0d1a07bd00078004c0f2e0cb902e38000c167e081d05fe8272c0dc206e705d38233c033e06ef0005820a401660015032d832f40f2600ed050782134024202ad0075c23940f2900b3844f8171c0092068d03458004c0f2e06390037832e40e2e071303ed80a041496051d03f3400560b8e0267034581a340f7a03b301d5801bc0dde001303cb816fc0b7606e300f5822ac002a0725015f8276c05520795014282a6a002b006f034581a34016607bc8001c1a340d16001303cb8171c033e000b0007801240c72006f065c81ef40dde00150075804e40052002b000381e2401920059041b802b40bc2000303e38324c039602a1015b80ab408f6084d043881e4a039706f9034681a2c13820847009fc1e4c014f0b7d011e4000e0d1a068b000981e5c0b8e019f0007801bc197206390075800ac005200070064802b40bc205df03de81bbc0016082902fc804e40f120837002480164113e024b04518000c0df205c302de816e40baa0657009f818f4014e09c1041f8211c18b6020903c9821340806045500ef8103c0e66083903548272c07c607750134822e41a020cf701854029e0d16068d03de801bc0dde000b0414818f40cae001303cb8171c033e0cb90007818e401d6002900158001c019200ad02fc80a8405fa02ad04ce8347c0bea05f300558029c1a79013f82e381a340d16001303cb801bc197207bd037781e34113207930072c2c0c05410015844f81a340d16001303cb8171c033e006f000581be40f7a06ef0414801240c720cb902df816f40b7605b9038a81c440f8a081d05f48272c17fa03ab01d880ecc0b82063b000a803b401ca0cbd03c6822640f2a024b03c98228c07c607e901e780f34094e072f00f581f1c036605f301138134c1a4208770088825d40bf2092904d1800d616f2013e800ac1a2c0d1a07bd03e2801bc103a0be901d881704076603ab01db8227c00920bfd04e58004c0f2e05c700cf8002c001e0639065c816fc0b7607170389800a400560c2d03c482f340a060059015280bf4124e07c7009081e540a3608c903ed807ac116604ad00df81e4c0cb60015001a406fe080601b9822a8111a0243004902e381a340d16001303cb8067c001e006f065c818e400560789002c81ef40f8a081d05f480ecc0756089f05fe816fc0b7607170389804840a3a01eb0459822ac0fd20629034d806de095a035c8090c003c0d1a068b000981e5c00de0cb903de816fc0b7606e70371804840709) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1044480b920143006f034581a340f7a057b040d8004c0f2e0cb9017680c9c1356073b00638340406150099834681a2c07f5003d80128000c0d1a068b0009808040f2d0011834581a340026000f03cb801bc19720795046481f6c004a07bd0001815ec1036000b037c81bbc10520049031c804e4114e019f00d0806740f92019503c9821340986) (ReplayFast.packedGroup 0 0x2861832001b004c81f240fbe0a630004806bc179a097505ed801a400c2))))
def a17 : List (Nat × Nat) := [(1,0xf805182000c2040), (8,0x5b028c10006102000e006a026), (10,0x7e03e01e40e406a02e014609404302100e8034), (18,0xb905182000c2040), (26,0x52025c0c805701b80d0058028012407c0300178038010007), (30,0x16a0a304001840b2040), (61,0x12e05701b807c03b01800bc05a026), (74,0xf607a83601ae0d5063031412c056), (76,0x3e41aa0b805180d0032015), (80,0x4601fc0fc07c82e81700a304e026012408a043021010007f03e81840b004001f00f007003701a00c005e02d013008003201700a8048014008), (81,0xa603300d805c028013408800f), (83,0x1d00d706a834019e0cd06482180a8048), (89,0x2300d604c021810806101c00dc032008), (114,0x7c032010007903b01a00b00500248118070008), (117,0x2500b6054021810806801c00bc052008), (159,0x1d00d706a834019e0cd04302100a8048), (219,0x6b833c17c0a004f825811c01e), (220,0x7b03781ae0d5064831812c056), (223,0x7b03781ae0d5067832412c056)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f701bf81f14004a003b0687831ec0e0a0cb902e1816fc0b7a05bb02dc817540dca0733065480ebc0776003103ee8129c13a60975025e8317c08a2083b03ed8064c143a001f01488021c0172018505b68060c01020079005b81a240c92066d033c8003e137200648001c1a2c0d1a07bd003781bbc0026079702e280124000607f9019880cb4145209cb040d820940032000f001f801140e7200250351834a400c1000f800c81a340d1607bd003781bbc00920003019982044065a09cb02e280cc41452001303cb81fe4103600e30412804e4033a0793026182e3c0f8e07bf060b81d8c188a000f065c823240fb608a703e4807a403ca07330018832a40c7201df002d801b402ae07d5006a8054200330049034581a340b8a00030198828a40026079703de801bc0ff2081b007180cb413960825009c80684001e0cb9045381f2409ea058100ce81e4c098605410450820440dde033303df8305c119207db00a28340401960bd5062281ccc00620ca9031c816fc0b7a05bb02dc81c540e2608a3000880094005e0019001e801a412ea009f001f80dbc00b604df04bf803560802023c804fc01bc0d16068d03de81bbc0092000301968272c0e6605c50198828a4104a001303cb832e40ff2081b0654800c401c6013900ce81e4c188a01a10007823240fb60581026180514114e07c9027a81504114208a300088009400c200f7001e818e4005e001903d980f74019605bf02de834d412e605c902e1833040ba2095504a88252c12c60717038a81f64007603c904b3825740b960943049d817341282093503fa81b0409160d6d02ab8025e05a605448030c003c0026068d034581e5c00de0cb9031c81ef4000607f902e28012406620a29040d8038c005e032d04e582094027201a100ce81e4c114e07c9027a81ecc07360811037780ccc0f7e0c450399800c419520d310044802f400970b37002d400f60d16068d02e28012400060331051481ef400260797003781fe4103600e301968272c104a013900d0806740f26000f065c8229c0f9204f503d980e6c102206ef019981efc0e6600310654803c4013e07af069840096198205d102df816f40b7605b9034681a2c04c9001180718006c008a000b80688001601ba005a8001c003c0092068d03458004c0f2e06390037832e40f7a06ef02df816f41a6a097302e181714198205d104aa82544129609630005820a40006081b02bd818f4004a001100738038c0f8a081d066f81e54007a09cb01db80eac076203b302e080014009601c700e781f6c17960d23006a80d540f1208a301e6817e4005a009903e481f7c035e0a3b05e681fd41112093502e68250c12ba006101638025c05e202e48025c00140d16068d03de8004c0f2e006f00018206c002200e703e2815ec0dde0025066f80ec40b8203ab040e8272c007a00e303ca8227c00160829031e8003c00920639065c816fc0b7a05bb02dc81b9c0dc6004b0190807dc01e60099001681e24091a038904f681f6c079e0d01000e8129c138204c50674403ce03f602f9034581a340f7a001303cb801bc0006081b00088039c0f8a057b03778009419be03b301db82074139600e303ca8002c1052063d037c801240b7e06e7037181f240fbe00f300d782f341112082d016f8348410ae04eb047681484158208a301c34012e0d16068d03de8004c0f2e006f00018206c002200e703e2815ec0dde0025066f80ecc0756081d04e5800f401c60795000581be40c7205bf02dd8012c0f9201af00f9820c40cb60657036f8295c0f2607c705978119c1851004b834581a340f7a001303cb801bc0006081b00088039c0f8a057b03778009419be03b301d5800f401c6079500768002c0df2000f031c832e40b7e05bb037381b8c0132002d03c480e2407c2015d03f4400160d16068d03de8004c0f2e006f00018206c002200e703e2815ec0dde0025066f80ec40b8203b301d580edc103a09cb001e8038c0f2a00ed000581be41052000f0024818e4197205bf02dd81b9c0dc6004b0020803540fb601c70002800b40f12038901f081fa401e6010d00aec057403de065b00b0405760b7e05bb052b8048608e20461026040436113e006f034581a340f7a081b031e815ec0dde032100fc833ec13d900f382df81a2c0d1a07bd00378000c1036001303cb8004401c60795007381f140af606ef00128337c076605bb037381b8c1972000f001e818e4000a002d03c480e240fd203e100248228c01aa07db00e381f9c045e03ab01db820741396089f000581be40f9207df00d782f34111205230675807cc10620657052b821fc09810005803781a2c0d1a07bd00018206c0026079700088038c004a00d503f381f6c01ce07c502bd81bbc19be03b301db820741396089f0005820a400920cc102e8816fc0b7a05bb02dc802640f9207df000280024035e0bcd04ba822240a420cbf00348340417b60b0b0564403560d1a068b000981e5c00de07bd00018206c002200e703e2815ec0dde0025066f80eac007a00e303ca8003c0c720cb902df816f40b7605b905e581e2406aa002d02538031e013209750050c00240f910011803781a2c0d1a07bd00018206c0dde000b0414802840f2a003f00084028600de068b034681ef40006057b000981e5c0142018d00cf80684033a07db00a28130c0f2500a180128000c001e068d03458004c0f2e06390037832e40052002b0663802ac027200a103e2402ae0d1a068b000981e5c0f1207bd02df816f40b7605b9037381b8c07120bcb01e780f1c0fb604a7000e825d4015a00090054c02640f9100a1834681a2c002607970007801bc19720639001581e240052002503de8000c0af606ef02df816f40b7605b9037381b8c11920139000d81f6c19be0099028880eac0f92038b000480f3c0219001180128227c0d16068d03de801bc0dde000b04148000c1036063d02bd8003c0092001303cb818e4197205bf02de816ec0b7207950083800440f8a081d066f8272c076e03ab01d880ecc0b82003d0014802840055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ef036f80fdc07ea037f03e28343c0e0a001303cb816fc0b760311018a80186143a007900c9829720093068b034681ef400de000303e9815fc0dde06df01fb80fd406fe07c506878004c0f2e0c7b0382832e40ec6085702758270406c207e1023d80b6c05ae003d818980c320033068d03458004c0f2e07bd000181f4c0dbe006f0377815fc07ea) (ReplayFast.packedGroup 0 0xcb006f000181f4c0afe))))
def a18 : List (Nat × Nat) := [(1,0x28c0c2040), (2,0x9b82a00700300148098048008), (5,0x5b02a00ec03e01c00dc060029013009002c008), (7,0x2a80e406a033019008403a01700ac04400a), (8,0x2d815007601f00dc0600290120064010007), (12,0x1fa0be05181fc0cc04001b80b8052006), (18,0xa301a806402a006), (30,0x9483f810007f03d01d80dc05e), (36,0x3f817c0a303f81f40ec06e036817808003001680a4048014), (37,0x26812805a02a007803801b80d4060029012005c028008), (48,0x4b02300e1068030417a0b904c024811e08a03601800ae03c01b80d406002d012006402800c), (50,0xbf830417c0a3047821810806c02b810006e030016809002800c), (75,0x7f03ec1e40ea06d02e80fe05b), (80,0x1a8086042006402a005), (84,0xf905c028c10c08402a00d0032015), (85,0xf905c02dc14604001b007802e015), (99,0xb280f905c028c12408a043021006801900a8048014006), (144,0x8003e41c20de06d83541a00a0)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68b034681ef400de000303e9815fc0dde06df01fb80fd406fe07c506878004c0f2e0c7b0382832e40b7e05bd02dd816e40032079503fc80e54072205c7005b8013c018209cb0062809a408f607b9064980eb40f8e00cb017e80c94055602b7006a81f6c17de00470029800e401ee00430020825d41a3a014b003482b24058e08cb008dc162405c900f7834581a340f7a000303e981b7c00de06ef02bf80fd40f2a039503c8800ec180d0047834681a2c0026079703de8000c0fa606df003781bbc0afe03f5000c81e54072a05c701fb8013c06fe07c501c881fe4018200c5023d81ee4075a0c9303e38272c019602b7006a81f6c032202ab007b831ec197206170023802d60bbe002a8027c1a2c0d1a07bd000181f4c0dbe006f0377815fc07ea001903ca80e540b8e07f901fb80dfc0f8a001303cb831ec0e0a004f010480134041e0737010b81e4c016a011b04e58153414420c2b03e4809bc0219011b800c8013c0d16068d03de8000c0fa606df003781bbc0afe03f503ca80e540b8e020900268083c0e0a0737005a81d8c1a5a07f901fb80dfc0f8a0d0f000981e5c18f605510134804341a860c2b02b181c1c0d9e058905fe82414004a000d002081f240fb2003b039c835341a91010d82e381a340d16000303e98004c0f2e01a70605402d600de0763034581a340f7a000303e981b7c0dde057f01fa81e54072a05c703fc80fdc06fe07c506878004c0f2e0c7b017e80abc05660d3104e5809a415da02e703b4802d201ef068b034681ef4000607d3036f801bc0dde057f01fa81e54072a05c701c881fe407ee037f03e281c1400260797065c81c5c0e2606e7037180304139600c5023d81ee4192603ad03e38032c057602b7006a81f6c050201910078803dc08be0d4303ee8127c0da607e2807bc1a340d1607930079c1954027900f1834681a2c0f9200e780dd82aaa01ab006f034581a340f7a000303e9815fc0e0a06df000981e5c197205bf02dd82a4c034e0453022c81f2411b207928065c171c0d1a068b03de8000c0fa606df003781bbc0afe03f501fb80dfc0f8a0705000981e5c0b7e05bb051e82c3c0fb60c0d0549403160d1a068b03de8000c0fa606df003781bbc0afe03f501fb80dfc0f8a05c704e5809a41a1e0705000981e5c0b7e05bb017680ab4147a0b0f050781f6c181a07c9061582a4c185e048101d681f1c0ed602de8060c171c0d1a068b03de8000c0fa606df003781bbc0afe03f501fb80dfc0f8a0705000981e5c0e66047b0156828f4142e07db03e48114c1abd00b7834581a340f7a000303e981b7c00de06ef02bf80fd40f2a039502e380e4407ee037f03e28343c0e0a001303cb832e418be00370003802dc12fe098104c18230c13960733011d811ea016f05d3034581a340f7a000303e981b7c00de06ef02bf80fd40f2a039502e380e440ff203f701bf81f1400260797063d81c14008e004903ed80a04032200b7039b8085c0f2600c10670809a404de057304e5403060d1a068b03de8000c0fa606df003781bbc0afe03f501fb80dfc0f8a001303cb8001c006e0d0f015780acc1a6208c304e5402de0efa02ad051e402060d16068d03de8000c0fa606df003781bbc0afe03f503ca80e540b8e039103fc80fdc06fe07c5000981e5c18f60705068b834b400c302ad03be401260d1a068b03de8000c0fa606df003781bbc0afe03f501fb80dfc0f8a001303cb8001c006e079501ca8171c072207f90687831ec0e0a0cb902df816ec00ca0c2b04fc8272c04d2058903f0824140ec607368023c1a2c0d1a07bd000181f4c0dbe006f0377815fc07ea079501ca818f40c820791001d81ce400c20c06800cc1a2c0d1a07bd00378000c0fa6057f037781b7c07ee03f501bf81f141a1e001303cb831ec0e0a0cb902df816f40b7605b9001f801141052003b039c83144004a06a1034f801e412ea0c5f001b800640c2e064103dc8324c0eea0a5d03e381394008e006500888046c0ffe041103c94011e12f209830017c2cdc005d001982de81a340b7605b902df81a2c008a003f001d801e412ea0047000c8272c00de0c5106378004c0f2e07bd000181f4c0dbe06ef02bf80fd407ee037f03e2800940f220d0f063d832e40b8a004904bb8260c015e00b70461809dc018a00c1051481f24156a083b02308350a00f30cc102e8832fc02950049834681a2c008e003f002280064139607bd003781bbc0e7206030350820a40faa001303cb8000c0fa606df02bf80fd407ee037f03e28009400760cc102e8816fc0b7a05bb02dc8012400c200790040818ac017a0975065f801a2017b068b034681ef400de000303e9815fc0dde06df01fb80fd406fe07c5068781c1400260797065c80194010e0793004f81f2404ee011d020682dcc13820cfe804fc1a340d16079303de801bc000607d302bf81bbc0dbe03f701fa80dfc0f8a0d0f000981e5c18f60705065c830bc080207c7058082dcc0c9a092102e382c9413490087803781a2c0d1a07bd000181f4c0afe0117008881f24185e07c68032c1a340d160453022c801920103068b034681ef400de000303e9815fc0dde06df01fb80fd406fe07c5068781c140fba03c3022881b3c09790079803781a2c0d1a07bd000181f4c0afe06ef036f80fdc07ea070502df816f40b7605b901d682974094e0453022c825d400cb07c9008b81e4a00c3006f034581a340f7a000303e9815fc0dde06df01fb80fd40e0a05bf02de816ec0b7207b9064980eb414ba07c702538116412ea011103c9401260d16068d03de801bc0dde003f039c81a7c0d420c51001d820a4008a000303e9815fc0dbe03f70382816fc0b7a05bb02dc81f6c0ffe004903dc8324c0eea03ad03e381394094e0975008882e040f250049834581a340f7a006f0377800fc105207d500e980a44008e0045000c8272c18a20c6f000981e5c000607d3036f815fc07ea03f701bf81f14004a073903c88343c18f6070502df816ec00920065055a80304016e00b9005e8018200cb068b0346801940f79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x705036f816fc0b760864801cc171c0d1a068b000981e5c0f8a002503de801bc0f22063d06878000c0fa6057f038281b7c197205bf02de816ec0b720039003c825d4006e07e10134821941395003982e3801bc0d16068d03de8000c0fa6057f038281bbc00260797035f81b14093e08cb06a1810f40f920a170156811ec0e660c9305848272a0033) (ReplayFast.packedGroup 1 0x4784ba8317c008e09cb01348230c120a098302c480124097a072d0027c157c07050047803781a2c0d1a07bd000181f4c0afe))))
def a19 : List (Nat × Nat) := [(12,0x17c0a303f8100052027), (23,0x26811805a026007803801b80d404e0240100064028008), (28,0x7f83e017a0b4054028c10006802000e0052006), (35,0x16502000ff07883bc1c20d005f02f416e0b405902c014c0a30500278130092045021810808003c81b00c004001e00e006c03501800a40480140090028010006), (39,0xff077837c17c0b7059029812c036), (48,0xbc82a00d003801a80c0052005), (50,0x1c20d906b828c08a005), (60,0x165414609e), (64,0x1dc0be05181d80b004001b00c0052005), (67,0x1b00a30248114080005), (79,0x1b00d505f02b014608803e813c09004502000c005a029012005001c00c), (90,0x11804c01600700270100064010007), (91,0x2f814607f02000d8052005), (94,0xd705f02b014608803e813c08a04001800b405202400a0038018005), (98,0x2520fc07c02f814608003f81a0080029), (106,0x14806b82f41740a303c81a009a040), (115,0x15406a01f40b0055026811006a019), (120,0x15406a028c0fa058026811006a019), (121,0xa403200d00580268124088008), (134,0x2f00f806c828c10007f03a0100070029), (141,0x17c07e03841ba08003e81e80e803c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f034581a340f7a000303e9815fc0e0a0c2b01f281f240f2e05bb02df81b7c0dde0b1f063d8350c0e0e011d04e581624027a000d013b828e400be00b900ba805ec030b0c93024781b3c030306cd03b8405ee006200f9807c802ba02eb068b034681ef40b7605bf000181f4c0dbe006f0382815fc0dde0b1f0009830ac07ca013d04e5816240f2e0c7b06a181c1c00020cb901cb80574192607870247405760c820806809ec1a340d1609cb03e481c5c0e2206e7037081f140736037f01bc809e40a15011d834681a2c0f9207bd000981e5c0b7605bf000181f4c0dbe006f0382815fc0dde0b1f063d830ac1a8600010243835ec0fbe09c9008e800340f8a0825002680e3c06fe05c7006e81e5407ee0283045180342023b068d03458000c0fa6006f038281ef414aa078103e381f24002605bf03cb815fc1856048703ef81eac195206ef0399816ec0dbe0b1f063d80004197209e9002f805d4008a01710087801340062005b0071c0d7c16e5004d834581a340f7a0ca9000981e5c0b7605bf000181f4c0dbe006f0382815fc0dde0b1f063d830ac00020cb9037381b840f8a082501cb80dfc06f205c7002a815240e6d0045834581a340f7a0ca9003781bbc0e66001303cb831ec00020cb9037381b840082005b001881f1406fe050101bc401060d1a068b01cf80e5c189605c68004c17cc00120033001fc04640073097904f44000600de068b034681ef4000607d302bf81c1402ba0c2b034681a2c002607970037832e40f7a06ef0020800fc105207d500268171c007209c90141804f40fb6001f00e9806440032000303e981c140afe06df00ae812f4007604b50385816f40b7605b902df8011400f20975062f8038c000209cb0399800cc08be07c90004827a412f2011d008c81f1c02df04cd0481400660d16068d03ed81e4c0c9e0217047d4000600de068d03458000c0fa6070503de815fc0dbe015d025e81bbc0082003f041481f54007209c9009e81f6c03a6003b025a81c240c5a001303cb801340b8e01910141816f40b7605b902df8011400f209750071800641146032900008276c169a021703e48117c0f250001834681a2c0026079703ed8007c1392006f065c8170c0b7a05b9019280aac057a0c790184827a414c201830163800240002016184da805ba02bb068d03458004c0f2e004d02e3804f40fb6019100208007c0b7a05bb02dc816fc008a003f001d801e412ea001903de81f64079200e3001c82724000607d304f98274c0f9209cb000480ca413d202ab05a6404f60d16068d001c827240082004d02e380a0c0b7a05bb02dc816fc008a003f001d801e412ea07bd003781bbc105207d5000c81f640792001303cb8038c000607d302bf81c140dbe0cb9009c8069c00ca0459022881e4c097a064f010b8274c027a09cb00a0c0adc11ed013982e381a2c0d1a07bd01e4801bc000607d302bf81c140dbe06ef000981e5c0b7e05bb06a1830ac15320a930248827cc13960ae103e481624065204850133806640f8e02a5008bc0aec14c9004d803781a2c0d1a07bd0377816f40b7605b902df80104008a003f001d801e412ea0c5f041481f540fb2001303cb8038c007209c9000c8000c0fa6057f038281b7c1972004d01ee80e6c0f8a0025001b8045c08b60d43061582a64092209f304e582b840f920277024281b340f8e0773008c82cf2022f0019034581a340f7a003904e480104002607970071801bc0dde003f041481f540b7a05bb02dc816fc008a003b003c825d4009a03dd03ec8000c0fa6057f038281b7c0fb601d3008b8350c1856070705914045e0d1a068b000981e5c0082004503de800e4139200e3003781bbc007e082903ea816f40b7605b902df800ec00f20975002680e6c0f8a0025062f8000c0fa60cb902308119c08d607c903c982874022e0b6c8026c01bc0d16068d03de8000c0fa6057f038281b7c0dde001303cb816fc0b760b1f02838118408ce046b03ed808bc0f920793000f8074c0012011f04f48010e030a01808020c1a2c0d1a07bd000c800e4139208a300378000c0fa6057f038281b7c0dde001302df816ec0f2a07f901c68277c151a03cf01e382c7c0fb2004703c9801041396086304e9812f4165a0451041d81d1c0faa07db03978047c0c020237011781e92008305bb02df81a2c0d1a07bd000181f4c0dbe006f0382815fc0dde001903ca80e34163e001303cb800e4079e004703c9806940b7a05b9054681f640082007904ba81fe40086004d02e381cbc00ca0453022881f24097a0a0f00048099c01ef05890065c0aec02e1004d8023816ec0b7e068b034681ef4000607d3036f801bc0e0a057f037782c7c0f2a09df000981e5c0a0e046103f381cb40f920523002680146006e088d03ef82f32009b068b034681ef400de09c9000181f4c0afe05bb02df81b7c0e0a06ef058f8004c0a0e07e70294834040f26046103e48045c0f2e000903ed8069418be0cb904bc8261412ee013d00a0827b40c32002d80bd800b2008705bb02df81a2c0d1a07bd000181f4c0dbe006f0382815fc0dde001903ca80e34163e001303cb800e4079e004703c9806940b7a05b9054681f640082007904ba8317c008607f904e48228c197205c502e181754138200510026834040422084705148141c08c207db03e480024022e097904bb8298c01830a610029c22e4158d004782dd816fc0d16068d03de8000c0fa606df003781c140afe06ef058f8004c08ce04590397400e60032006f034581a340f7a079101e88340a0033006f034581a340f7a000303e9815fc0e0a06df03778004c0f2e03f501fb831ec06fe07c506878006413920791001f801040f2a07f903f580094072205c7001c801340e6e076300238127c11960d4302a6810f413960aa90024c09a412090047803781a2c0d1a07bd000181f4c0afe070503f58171c0dde06df01fb8004c0f2e03f5063d80dfc0ff2079501c8800e40e6e0763069681f14004a0791031e8343c197205bf02de816ec0b7206e70371801e4008d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb00b880574021e00e2809dc1a340d16001303cb81f24001a07bd02dd816fc000607d3036f801bc0e0a057f037782c7c18f60c2b0000832e413960589013b804740c82003100bd805dc15560175005d8057400ba035f009d82dca02eb03ff03c0404760d1a068b000181f4c00de07bd02bf81c14185609cb02c48350c0e0e06ef00c2402e60026) (ReplayFast.packedGroup 1 0x2be0b7e06df02bf82c7c18f60d430000832e40b7a05b90071802bc1a1e09df01fb81e540dae001b003c825d40232097b05324038e02ee))))
def a20 : List (Nat × Nat) := [(0,0x518100052027), (4,0x4c02100b005502680e005a02900c8058010005), (12,0x3581900a303c81d80bc05802780a402c008), (22,0x23009802f81600ae0470100064028008), (28,0x4c02100b004401c009003201600a0030010005), (31,0x9804201600aa04d01c009003201600a0030010005), (32,0x1820b9054828c0ea055), (33,0x8c83580ec05e02c015c08c016), (34,0x12807e82e414609403a8154080029), (35,0x3f81920b80518278080036), (36,0x7e02d010007d03c81b00b803c01c00d4048014), (38,0x9403f41b00a304a0100068029), (40,0x3d01a80c105e82e014609804902181080550148094032005), (41,0xbf03f810007f03e81b80cc06402b810807c02200f007002400a), (87,0xf107083601a80d006483101820b4058028c11408604201d00c005c02c015409a04001a80b405202400c805c02800c), (92,0x6c03501920a302c0100052016), (96,0x17e08c03f813008003f81f40dc06603201600ae04201f00e004401c00c8048014008), (101,0xbc83500e805c02c0154088014), (123,0x2f20e106e83500fa07402c0154088014), (124,0x13405a01f40e803801a80b4048014), (139,0x17906a01d00b805802a8134032005), (142,0x1f80d806a028c08002c), (156,0x3e01b00d705f82bc14607f03b0100070005), (157,0x1f80d806a03241680a302c010006a029), (158,0x3f01a80c105c828c128034), (160,0xa483e00fa07903b01a00b0038), (174,0x9402a007003501680a404c008), (176,0x3480e405a02a014c08403a00f007002400a), (183,0x3f41e20dc066832818804c), (186,0xd40648314146045), (189,0x13405a01f40e803801a80b4052014), (192,0x1ba0bc058028c13a02c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43102a0828a202a7068b034682724058a07c7003781ef402a609ad018e805e4123a0ab5008381fe202ab0b5504c58051e0cc60152809dc1a340d16000303e981ef400de0d4304e4820ec0afe0705061581c1c0dde0829001d812d2027302ab00aa8026c0d1a068b000981e5c003a07bd0001801bc0fa6057f0006830bc0f8e06df06a88272c0e0a0c2b0240811fc0b7605bf037782c7c18f60d430000832e40e2a0711031e817e4131201330093804b40f2607d5008e8127414ae0d010473830c4008a040100a88196409d60ba5026982b04075a08a301fb4047e0d1a068b000181f4c0f7a006f06a182724107606df0006835441396057f0382830ac0e0e05bb02df81bbc163e001303cb81c5c0e2606e703718047c0faa04b50314800ec0dae06d3011b80fdc06fe07c500568048c0f2a039501c18171c050a051c8091c041c05220abb050e4047e0d1a068b000181f4c0f7a006f06a1827241076001b036f800341aa209cb000981e5c0b7605bf0382815fc0dde0b1f063d816f40b720829024e818f400f2097500148007c020e02910088827a4062200db015582ad413c60d0101ca8270411ee05c68088c1a2c0d1a07bd000981e5c18f600010037832e4004a05d703e280e5c00b50029834581a34005207bc805bc1a2c0d1a07bd000981e5c18f6006f065c800ac159a001f065740206071e0794800dc1a340d1607bd0001801bc0fa6057f0006830bc0f8e001303cb816ec0b7e06df038281bbc163e0c7b06a1832e40b7a05b9002f8006c0c32064d001581f5416b60a89024e827240fb60079000e8007c12ea002983ca80e34016d001b80b38017c0d1a068b03de8000c00de07d302bf80034185e07c7000981e5c0b7605bf036f81c140dde0b1f063d8350c1972001b02fa8183c189a0c3102f9800a40076049f025081274092e0c1504e481f540fb607c5052d804b40159001b834681a2c001a004d03c98055c055a005f03de8000c00de07d302bf830bc0f8e06df06a88272c0e0a0c2b0240811fc0026079702dd816fc0dde0b1f063d8350c0b7a05b9038a81c44003607db0040820a416b6049d052b8272400f2004500a881004023a08e704198101409e60ab70269825d4075a011104ef827a4003e0794808ec2704098605c70140823da0103068b034680034003607db00ab8017c00de07bd000181f4c0dbe0d5104e5815fc0e0a0c2b0240830bc0026079702dd816fc0dde0b1f063d8350c197205bd02dc81c5c0e2606e7037181f54023a012d008f825d4022209e9001481e24003e017d030b81e54071a039501c1802040abe051c808fc1a340d16001303cb801bc197207bd02dd816fc000607d3036f81c140afe06ef058f831ec00be0a6101898350c02960069001d81b5c093e03f704e480dfc046e07c50564802b4143a07f8808ec1a2c0d1a000d000d81f6c0f7a006f00018350c0faa01d5000981e5c197205bb02df81f4c0dbe070502bf81bbc163e0c7b002f8298402ce0d5104e5830ac09020c2f0000816f40b7200b9008e825d40296003b024f8296c1391011d834681a2c002607970037832e4000207d5005c8059c02ae005f03de831ec0dce06e30088827a400520789000f818240c2e079500af80e34072a0383063780204051605c68088c1a340d1607c703de801bc0dde001303cb81764004a015103e280dfc0ed900b982fd800741325001b80b38055c00be068d034581ef40006006f03e9815fc185e07c7036f835441396070506158120408fe001303cb816ec0b7e06ef058f831ec1a860cb902de834d412e60cc102e8817140b8605b9045782a24092e049904e481f5400f2072103158011402a6015100a382a7c128605cd049a822fc0052002b02ec825d4003605e1005c81e52009b016700ab81a340d1607bd0001801bc0fa6057f061781f1c0dbe0d5104e581c141856048102dd816fc0dde0b1f06a18000400260797065c816f40b720655008f801e40e420c3100228054402220975002681f54024605fb04c980074003601bd03ed81e5413920499005cc0e340215004d803781a2c0d1a07bd000181f4c0afe06df03778004c0f2e0829054482d740fb50045834581a340f7a006f037781db4044e0bec8006c1a2c0d1a07bd000981e5c0b7605bf000181f4c0dbe006f0382815fc0dde0b1f063d8350c197205bd02dc81f24009a000d002281e4c021e0031005c8017c02ce09e900148183c0c32011d008f801e412ea001b00de800740bc2079504e481f6c071a083b05448042a023f068d03458000c0fa606d7024f81284093a049704e481f540fb6011f0085404760d1a068b000981e5c00de0cb90043825fa0173010f034581a340f7a001303cb816ec0b7e000303e981b7c00de070502bf81bbc163e0c7b0000832e40b8a00b900ae8085c0233039f05144043e0d16068d03de801bc0dde0733008e402e60d16068d03de8004c0f2e05bb02df8000c0fa606df003781c140afe06ef058f831ec00020cb9005c8047401c7064103a2402e60002068d03458004c0f2e006f065c81ef40dde0733065481d12009b0013003781a2c0d1a07bd000181f4c0afe0705061580f940f2e05bb02df81b7c0dde0b1f063d8350c0dce06e103e2804f40736038f01bf80de41af6004d02e381e540a02054904e480ab40e6e02830151401160172068b034681ef40026079702dd816fc000607d3036f801bc0e0a057f037782c7c18f60d430000832e40b7a05b9002280e6c071e039701bf8171c0f2a03f7000f8006c0dae07db003c822bc1512097504e481f54006e02830451804e40fb2063d011b8016c015f009d05e9401160d1a068b000981e5c0f92000d003781ef4000607d302bf81c14185603e502dd816fc0dbe06ef058f831ec1a860cb902e2804ec0e660d7b001882724015e00410022809bc04f6005f0514800a4072a04c303ca815041a020805054c82c5c0fb100af803781a2c0d1a07bd0377804ec0e66000303e981c1414aa07c702f981e04006207ab000981e5c0f92000d005c816ec015d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7c706a88272c18560481023f81c1c000205bd069a825cc198205d102e28170c0e4208bf031580114126a05cd04a182a7c02aa0133009381e4c16ea0d0104738054c0802066300a881a340d160793000181f4c0f7a006f06a1820ec0dbe0d5104e58004c0f2e05bb02df81c140afe06ef058f831ec185605c5015c8061c023a0183047380a040526) (ReplayFast.packedGroup 0 0x11d800e832e41392013b009c800ac0c320c6102fc818f41a86083b000d80034185e))))
def a21 : List (Nat × Nat) := [(6,0x1b00d40518160080029), (13,0x2520d80518160080029), (20,0x2e414607f02000d8052005), (34,0x1760a303e81b409a040), (38,0x4a41b00d50518124080029), (64,0x1820b905a8218108036), (87,0x2520ae04302100dc04f01f00dc060029), (91,0x11805c828c0b005702000a4040005), (92,0x129043015c09e0460130064010007), (113,0x9401a007003501680a404c008), (135,0xd806a028c08002c), (136,0x12805c828c080030014805400c005), (140,0x3081820b90548218108078), (142,0x4001fc0f107083601ac0d0060828c14009e04c024810c08403001600ae04001c00a4032007), (143,0xfe06c035814605802b8100052006), (145,0xfe04c01fc0fa06e02f01600ae03701a80bc032014), (156,0x2320d805181fc0b005702000bc052007), (157,0x1fc0d806b028c08002e), (163,0x14c06601b00b805b029814009a00c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0100038064c00020705065c81bbc0f2a001f00688036c056a00df001582d5c0c120d2702764001e0002006f034581a340f7a000303e9815fc0e0a06df000981e5c197206ef02e2816fc0b760d43061582c7c0e0e0c7b000380034002e0d510617811fc139607c7004f817cc044e004d001481f6c0046019100c7828a4072a0b2101cd81e540f8a015d006e802240106005d01fb81edc021209c9002ac0a4401a10029802681a340d1607bd0001801bc0fa6057f000b830bc0f8e06df06a88272c013e02270014800340c7a070506158350c0002001303cb832e40dde05bb038a81c4c0e2208af05448125c093209c903ea834040c02064d026f80d0c116a04f3026980dac06d2058b035e8277c07ee033f03ca804240b360be305b08056c01de0aa70473401360052068d0345801bc0f7a000303e981b7c002e0d5104e5800340c7a0007000981e5c0b7605bf0382815fc0dde0b1f063d80004197209c101b080154013a004d03c98130c0b8e019103ed822bc151209c903ea80ca40c02023700628023c071a07ba804fc00a4002e000d031e8001c0d16068d03de8004c0f2e05bb02df8000c0fa606df003781c140afe06ef058f831ec18560d43038380004197207b9004f8270406c20055004e801340f2604c302e3806440fb608af0544828ac139207d504ef80fdc1146023705e981e52013f068b034681ee4005207bd0001801bc0fa6057f000b830bc0f8e06df06a88272c001a063d000381c1418560d430383816ec0b7e06ef058f8000400260797065c8170c0b7a05b9038a81c4c0baa009f045782a24092e04990515827240faa0c3101fb834041146060103268137c011e08b5018b8094c1346032b0471808340c6206350183808141171009f834581a340f72000303e9801bc0f7a057f0382830ac08fe0d430383816ec0b7e06df037782c7c0026079702e281f6c0322018f051481e4c072a0795002e80fdc107207b70580820141839005d834581a340f7a05bb02df8000c0fa606df003781c140afe06ef058f817141452039503ca81e4c1856047f06a180eb40fba0a57024f81ffc00b90029834681a2c000607d3003781ef40afe070506158005c08fe000706a181c1c0b7605bf036f81bbc163e001303cb8171415c2002903dc828ac075a07db03ee8295c0322018f024f81ffc1452079301ca8130c0f2a005d8402800c6183a08e68014c1a340d1607bd02dd816fc000607d3036f801bc0e0a057f037782c7c18560017023f8350c0e0e0ae101bf81f14185e07c706a88272c001a001303cb831ec00020cb9038a81c44044e002900ae80d840b0e058d0269813aa0053068d034581ef40b7605bf000181f4c0dbe006f0382815fc0dde0b1f06158005c08fe0d43038382b8406fe07c500188354413960887061781f1c001a063d00038004c0f2e05c50044801341242079305158165c06d207db027580644036900178006818f4000e068b034681ef40026079702dd816fc000607d3036f801bc0e0a057f037782c7c18f60001065c817140f92010f00cc8062c002e0197051481f6c0f260395059080e6c115e0a89026181e540f8a09c903ea83404020e015d0300802740176008f054c8272c0037027700bd40036000e068b034681ef40026079702dd816fc000607d3036f801bc0e0a057f037782c7c18f60c2b0000832e40b8a07d903c8804ec153209cb000681904003607c901f280664002e013d0514800c404ee0b2101cd805ec004f00bb002d4006e001a0641034681a2c000607d3003781ef40afe0705061581e44027606ef02dd816fc0fb20a9904e5816241a86049904e482ff4105207d5001d8001c00260797036f82c7c18f607070000832e40b8a0c2f023f827cc0e420c3103e38289415c20d4d0036801140c9a06a101bf81f140106003100ac805a4011209a5002e8054402160027009b8027a001b068b034681ef400de0791009d81bbc000607d302dd816fc0afe070503ec82a6413920bfd001d830ac1a86070703dc8043c08fe0d4c8003c01bc0d16068d03de8000c0fa6057f0382830ac1a860707036f816fc0b76000d06a8811fc005209c905fe8001c0fb60497000d81f6415c20d4d0088819040b81001b834681a2c0f7a0003003781f4c0afe000d061781f1c0dbe0029000381f6c151207d503268350c092e09c9041d8006c1aa209cb0382830ac08fe001303cb816ec0b7e06ef058f831ec0e0e0001065c817140c7a023700888277c07ee0ae103ca82ec411460b6105e9803bc062e0ab5014180a5414520449039d832120223068d0345801bc0f7a000303e981b7c001a0d5104e5815fc185e07c70382830ac1a860029000381f6c092e072100228006c0026079702dd816fc0dde0b1f063d81c1c00020cb9038a81c4406fe0a2b03e28170409a6015d001880e7c06c2005d02e3802f6189e04ea8014c006c0d1a068b03de8000c00de07d302bf80034185e07c7036f83544139607050615811fc0026079702dd816fc0dde0b1f063d8350c0e0e0001065c81c540e220791024f81edc0c7a072101fb8011406fe03ad03e28170409a6015d001880e7c06c2005d04548171a000f001b034681a2c0f7a0003003781f4c0afe000d061781f1c0dbe0d5104e581c141856047f06a181c1c0b7605bf037782c7c0002001303cb832e40b8a05bd02dc8272417fa083b008e82a24092e07d5003c81c841862064d0022800a40fb20a2504f982b841a9a06a10301806b406fe05c1000e81f140c82097500418001c006200bd04c0400a60d16068d03ea827240f7a001303cb831ec0002006f065c816fc0b7a05bb02dc818f4046e001d04ba800a40222001f008380a44157609e8800ec0074023f012d00bf404760d1a068b000181f4c0f7a006f06a1827241076001303cb816ec0b7e06df0382815fc0dde0b1f063d800041972011f000e804ec0bf20139001581864023a049d03ea804b4131e0a5a808ec1a2c0d1a07bd000981e5c0b7605bf000181f4c0dbe006f0382815fc0dde0b1f063d80474023d) (ReplayFast.packedGroup 2 0xfc213400f2001f00148026c05620a39040e8272c0057032905a6400a60c7a0001003781a2c0d1a07bd000181f4c0afe06df000981e5c197205bf02de816ec0b72008f05608182412ea002b002f8016c006e00330011c1f14155e07b8800bc036c01be08828006c171c0502068d03458004c0f2e00ed031e81ef41146006f000181f4c0afe))
def a22 : List (Nat × Nat) := [(3,0x6c028c080029), (6,0x1f00e805f82d814607f02b810005e029), (11,0x13705702600dc05801f00e006002f013006402c008), (13,0x13405a01f40aa03801a80b4052014), (14,0x33810c06e02f015c0a004f0130064010007), (15,0xf807883241820b805b82b814609e04c021810807f03c81b80b005702a810007c03801b80bc052019), (17,0x10006082dc140086042010006802c), (19,0x9a82a00700300148098048008), (20,0xb2812e05b82b81500a3037016008003e01c00bc052016), (21,0x17807c01fc0fa07902c015c0aa029), (24,0x4001f20f607403741b00d506483180f0048), (42,0x13605b01fc0ae03e01c00dc04c016), (94,0x10007883b01d00d0058028c0f2069), (143,0x33810c06e02f015c0a004f0130058010007)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x3383e98007e0afe0d0100038004c0f2e019302338117c0b8e07c9007680034071a03cf01e68007c008d
def a23 : List (Nat × Nat) := [(15,0x7f03c41d00e1064830417e0a304302100fe05702000f805e029), (25,0x7f03c41d00c906082fc14608604201fc0c005702000f805e029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<1736 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<1736 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<1736 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<1736 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 26, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<1736 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<282) : outRef i%2≠0 ∧ outRef i/2<1736 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he3_4 : i<256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<282 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<282 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<282 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<282 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<282 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<282 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<282 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<282 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<282 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<282 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<282 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<282 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<282 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<282 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<282 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<282 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<282 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<282 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<282 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<282 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<282 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<282 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<282 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<282 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<282 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<282 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<282 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 8, newAt (1728+i.val)<282 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1736) : newAt i<282 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_14 : i<896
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
