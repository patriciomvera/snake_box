import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

namespace C6CarryV4
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x42020c10411908b0450226051028013c04602201080801800bd05d82e809c04d026020410007f00e806c03401800b8058028013009012c01e00d0060028012008003001400802c00f804400401e00e006402a010007002c00e00395c057aaaf07b99e9218002000 else (if page < 2 then 0x7603ac3461a224912401d41a124612281d21a02438ee414a0a906387884e559a03881c80e829a04609c44da086132d66443603e01f88640b21e10ee809c04c02501206042ec16a05185d42d216705f82f817811808b84541701450a205081721120a3050c282140 else 0xace81d40ec07703c1734b980912dd0240b6808f2d9d98ab3804403015280ba54402e150c05602a01480a02d01620b085902c615f0b305942c0131248852429027613a851c91e48e13a040c91611c08d87983ca11a24492203c9633b0fd66c95449f24992341b649e)) else (if page < 5 then (if page < 4 then 0xc9865032c1974be25ec2e816e0b685c42e016b0b985c82d816fb72d9ec26413709b0548ba214d3c49710b865c2b3d213020810508304242105640901588f0277c2aadabac6d59e3c21dfc1b80dd06f8380f187773bb1aec1540ab29a02bc15c5bf0669506cc7635 else 0x41b125c93449424e925893249c24a9260937638593ac205a02d11699ae8642b091db9ad8d109f64fa8e84d3ca834f50e1cd0a25212996a84ae25613f09f44f827a13ddb9acf89f74f906ec3785360e006f437c1bf10ba7e13e89832b526012ff69db3358deb3e987) else (if page < 6 then 0x67b82659ed5a302381b998806665800c005e02e016dc9ee376fab74db0ad1b67db28d846b76c7d27b13dd2ae4fa27c93e1614b04581ac1960ab025d22a451c4ba5274a3d51e8a8d54623856c484b264131d4024cb26520e106e4c55b0133499884726327f93fa4c9 else 0x1598ae5ee02b71595d5ee3f68179607083881c579458f833619c0c005e82f217d0be05dc2fe17e0bc05eeead71eb765a01d3613867604e427413d09e343c2b0decbaad9fdc86ca2085843021e10e095b786cd8df007237b9bbaddc6eddd51b380b26b9b3feb4807a))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x276ba65ef6e8c74a5adec80e1526c39149a24d579b1351c704cf71b935dfe64d67211341c824d379938fdc7c4a325312809524a225292a09424a4253d8feb4e2dc228b6787fafb72278ff1b34f2e21ab60db04f2a7ba9105b1ef716c73c8de457a17b9b3b45682a7 else 0x84016619b707e83edf16f59711b6edae2d4f671b2156aa12308d8444208a3452c64c14ad92f08c295325a10f085294b25610307f83e5edaf47798bad5c86e016efb4113f1d8c4fd28094009fe4fe7fabecdf64ecb7d8c0ba03ee9d2773dfc9e2e8e746bdde03ae9a) else (if page < 10 then 0x49f3ab2158938855a4ee1ab5ac8742011136e5843ca251ca289a72ba1e21cc89972b224d0ee8978699f40fd8e053f5b8121167ea701c22a1130bd3a71bece9a6fa85f1d31b667488511d2a1525ea2ff3498bfad2584317f1a49084841dd6ca6e5812cd3374b32cdc else 0x4e9a94546ca507a4a8d5488f3f8b0293de910a55263d1629a9b24dfbc0d37cf0284826f5e0308f8475f6ef4b79cbaf5c8ae076f2b422561d8e95d4aca5712b695a873c2ea1790e4871c2e2fc56bbad6c42620c8c245e3ab92489397532485278ea949fbab5247107)) else (if page < 13 then (if page < 12 then 0x8855d85fccb515a82d3d69cff77ff3fe22c6ffd874df96e2f647ad82ce16731bb5a4bf8e1b1152bfedf76f4d760b925bd2d0aaf47d42be55f0af557babd9630fbd58a3f0962ab1b7dd3f1162cfbb7e05f92b5ea6b56fbe5158cad38bdab79f270ad56dc53efc7645 else 0x914c8a244f226912c892447222910c88243f21e90ec87243603901c00dc06c03501a00cc06403162eb1be0bec5263c419d8ad13663441618d705b63a418e264c5b636c176342c76832c4d233d7ffbefdea2ec5732b935a1e024b9a5ccae6172ebb68154085783028) else (if page < 14 then 0xe38720394251975893849b2e5970cb8036d23591a48ce4652710c8063c31c1860c286103141890c4060831a18c0c5860c30e13e9544a9e54d25e92ec970221294949ca4a48724292083fe463230917c8ba4ef27693ac90247f23e92dc96a4b207d916c8b245722a else 0x270cd0e5572aa9874c365533429a0cc3098734094bca5a5d52e994accfe67d2e894512e095c4ad25912c496e4b625612c096a4b425592bc9672721758bb05e42ed1778bb88fd2e39714c188f92de98d4c204be2611668b1c58d30f1650b266122c4982cbda5cf2e4)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x467a3251973e39ee4a41024819409a05102a8ab45a4a7515e8a894d22ba5328ad9c8ca627207733fd9fe4ff07f7939988cc56624312989e77938e3031814c08609933182274538f9c614e8a773959c6ce2671123991c48de46d2c195e4aee57d2bd95ccb0257f2ba else 0x9e0cca665f3c09964ef684543da1b29d94f8a7753ca9e15e741b578d0de62f419a15d0913be9e54f1a7813c2a5952ea9565dea5852e4bb94c4a5752da98684b2f352b296a7332ec9cc297a5ac9ca4e4d0468212cb962cb125912c79614b2a5932c39634fde7de8c8) else (if page < 18 then 0x9f8af5a6dabcf9fb4da57a543c9b5cfca8b33f4a1d2d596aab915c44d797173df9ad4d7d71b3e29adae428553de9f0d0a67bb3e0a142cf668f34a9a24d3668d3499a64d1669134b57fabf565132b595ccc565f3c29952ca665cb2d9dfcca284d32d9df2caa660b2e else 0x708b83e99f2746a5b509a86d446a3351697b48fa545296911487a5333c99ded3369649b5a6326c935d28a91aca6653b39e91cce6a44b27647b23c91dc8ea6e8be95f7afb57d8beb5f532218fcc86a25322d90f461a24d1bd73eb9e5ce2f2a6d8bcd9f9cda27eb43b)) else (if page < 21 then (if page < 20 then 0x98ed2de6374b499052cdf36fa67cfd2daa32f1f78c3c71e32f1b7a6cbe9ea12f9a4ecbde9352fca4cbb85e15506784d40a5ab2cf9674b4a5a32cc96a4b4e59b2d0a774a95d06e7f73f4ade5674b1a55d37e522e2770fb881c46e217114a7e92f29e9463759baedd8 else 0x7f4402e00b00e9b0536e02300a9b0d37a01b363a8c536a019517a6cc03ea2cfd79a8cd5269d3579a84d4e6ad34f9a94d55f5cfcb7e3bf3e66cfca99e3f3a66b4c37e44ce5f99333a604ce297f33b7e6ccd2675337a88d2faa4ef6b7b23da1ecaf677cccc79f38fa0) else (if page < 22 then 0xa5c5572ab70a09cece8294139fa4fd56a73d49eaacd56270509584cc25213109f849c25e13d09d849425a13909b84d4dd6097044824411e08d0459c041eaa8154980b405602937081ccdca06736ea7553b206f525a7440f26e7035a76c0e26e3526a74d3aea49541 else 0x9f6c40e2050fe87fc45a23511588ccfea23f400a79d5a2ae757786dc3721e10f487c4f9e1e73e687ecfb29c95659f5d5ca7af3daa6b4f669ab5609ec5352abf55e85ac2d21610b1864432e78f0ca8664f1a19f3cca64cf1298b3c59e54ede7754ba9dcd2e6abb3b8))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xaba561e3371988cbc65a3491a88d3c6baa695338d8c5de2ed1828c3462a88343fa22d10288d15a8acc5562cb1688b650be2cf42ea1a547a867585a0e507ea1d41ea86d58e83b50cab1558680312c89344a625112789fc4f228d1488a255b2293145ab6d5daad757c else 0x53fa7a281d3ee4694f6e79b3bb9d0ce1264c2f698189925b81cdc06e0a7055205902483241b47baa8c83e8fb216a40554ab0347ea40d54eb05484aab560e3e51f08f7c7ba3db470a3a51ca8eb1d58e9c74a3a31cf8e851a2a87545ac9515e3831c5a9d51728bd53e) else (if page < 26 then 0x6de357d33688d445a225102834418a0c105e82e4159edcf6c7b43d89eb8f5479e3cc9e54f1e39c102482eb29593ac8d63eb19179ac4457225d57b882d5d61c50b7826d52203553f7f754b5edaf21a803b8e9cb4d7a6552eda9b4a167a521595547a5d12d65603435 else 0x5f729ed3c88ce40c18a85d42e91740b9c5cc2e51720b885c22e017a0b685b22d816b0b545a82f38c9c492086f176a42fa14ea9de466a05cc532d80dc0bc63d3192891c109ec4f1673d351d7cea744eea31d02262894704045e0eb17583a89d3ee5c72db969c7adfd)) else (if page < 29 then (if page < 28 then 0x534a9a14cca7d53227713b69da4eca75d3ac9d54e8a74139e9e64e6a7311888bf45f22e91a08b845aa04101c80d405a02500681a400a000ffe7fd3111884c4061f30e9870c3661a30c9860c586143099848c2060f8f5c73a329125824bda5e3ae81712b526706ca0 else 0xc2a140f21d90dc85e42b0859070e660ec27f83a088c646321122890c48208304081fc0f9ec2f5f789bc49e20f0f73bb9c5c34e186a0b501a7ed3e69e34eda74d378cd44ae094f6a78f3899a94be65f2af917c6be15ee2f6d7b4bd95ec2fc14e6a72538a9c14dca6d) else (if page < 30 then 0x80ce3532cd965cb263332c38cbcb0657df5f8c0c5fe56f17d95a77162ef1758b9764e54329f94ec536297295949679e287141944654e4ff27d890c9d623d6b1934c99e4cb0f787ac3ca5e30ed875c9461d12bf923c9164870c185fc2f16c7231917c8b614b227912 else 0x67db2039f5c8067d31fb9f2c7ae7c31e79eec74e7af1c398ac8166264158ffcc463fb30f1b8c7e661b30b984c7ce60f1f1982cc0c56f1e197fc77e5fb2fb104c76e5eb2f3978c72e5d72e9973cb865bf2dd8d8cb5e35f2d5969)))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 57 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2d803902d00b200dc0b002b80ac02a80a802980a4005407100d406f00cc06d00c4013016c02f147c225211405900b429709245f908ec5150494057035c5ef035402b02580110250092024008e023008a02200860210082020007e01f007a01e00763e540233ffc17720d40740a34265 else (if page < 2 then 0x154043014c041014403f03f08f911d4473146c8c103e80f8097c0f603d00f223d430103c00ee03b061503a83f10fd424f12940e803980e4038832304440e0177c02503780dc03680d803580d403480d003380cc00644e521540ca00ec0c803180c403080c002f80bc02e80b80f7c017 else 0x914faf057015a0560156055085b0e941520384150053814c05281481f1c5ad029c0270510142050013e04f013a04e013604d0132008416904c004f04b812c04a812804981240488120047801f047004d0468118012c1160450112044010e043010a007407f012407d011c07b011401b)) else (if page < 5 then (if page < 4 then 0x40c10f0c5c063027c1b406c81b006b81ac06a81a806981a406887e910248a5200432d145c6290dac70702741a0018419e0d1419c06601960650192064009b0de4863063805f063005d18ec18a06201860610182022c09305b816c05a8168059816405881601cccd01058cf493f2c15e else 0x8ac20617ec6f3073422705f4585071c19b15a46170c8452b15dc373056c0d90c7420408082001a8c1fc07e81f807d81f403fc1f207c01ee07b006b07a81e807980fd07901e207801de01a41dc07680f303ac1d0073806701941cc07281c807181c407081c006f81bc06e81b83d1c31b) else (if page < 6 then 0x2adc260097825c09682580958254094825009380970930077092824806442460910242090023e08f023a080c0950484075047c07304640890ce448d08882200cc421e1344921087021a08602160850599091c212037c0db0b344e708401c30d0c20e083032b082820816841bf1bdc199 else 0xaa82a8075408f0a980850a902a20a8029e0a7029a0a602960a5008d04d408304cc08104b427e09f02073db427a0cdc28920142780e9c72509d827409c827018748e923bc39709b82d121943af08541d706ec26c237c18b09a826809982640774851246c52f0c94923034c26201e4099))) else (if page < 10 then (if page < 8 then 0x107c1a71c143740dc83701b9c36e0da83680d983640d880fb0d8035e02d435c0d683580d5835403e43520d400b30d3834c0d2834803c40e90cf80b102bc33c0ce83380a943360cd03320cc05190cb81fb0cb032a0ca03260c90322021c7230244b750ae82b80ad82b40ac82b00ab82ac else (if page < 9 then 0xf183c40f083c002e43be0ef03ba0ee03b60ed03b20ec03ae0eb03aa0ea03a60e903a20e8039e0e7039a0e603960e503920e4038e0e3038a24343880e183840e0838008fc20f0df837c087437a1f348bd1064378086c376076c90f15fc4710adc86f152c29320c484718642d52094823 else 0x1110442110043e10f043a10e04360a9c43410c843010b842c10a842810984241088420107841c106841810584141048410103840c1028408101840410084000ff83fc0fe83f80fd83f40fc83f00fb83ec0fa83e80f983e40f883e00f783dc0f683d80f583d40f4811d0f4011b0f38113)) else (if page < 12 then (if page < 11 then 0x12e84b812d84b412c84b012b80cf07144ac02fc4aa12a04a612901b50e4c4a2128049e127049a12604961250492124048e123048a12204861210482120047e11f047a11e047611d047211c046e11b046a11a04661190462118045e117045a11604561150452114044e113044a1120446 else 0x14c052e14b052a14a05261490522148051e147051a14605161450512144050e143050a1420506141050214004fe13f04fa13e04f613d013113c812f2d4c4f013b812703244e613904e213804de13704da13604d613504d213404ce13304ca03441af13204c6131030313084c012f84bc) else (if page < 13 then 0x16905a216807bb167870d0a3c91f224459c166859816585941648590163858c16285881618584160858015f857c15e857815d857415c857015b856c15a856815985641588560157855c156855815585541548550153854c15285481518544150854014f853c14e85381c2c53614d0532 else 0x17783f3069501133fc10d177071d057cb291ed45da13bc0c50ffc5d817582110b6c5d4174821317405ce06045cc08645ca17205c60a0433d17105c217005be16f05ba16e05b616d026316c85d30e844ad072c20b16c05ae07e45ac16a8b6f3dec5a8087c2a309fc25d0a7c7e51edc5a6)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x18d863418c863018b862c18a862818986241888620187861c186861818586141848610183860c18286081818604180860017f85fc17e85f817d85f405245f2051c5f017b813b05045ec26b4b9117a85e817985d90bfc3090bbc5e417885e00f8c3ab059c2fb2e24fc5167c56316946ed else (if page < 16 then 0x1ad86b41ac86b01ab86ac1aa86a81a986a41a886a01a7869c1a686981a586941a486901a3868c1a286881a186841a0868019f867c19e867819d867419c867019b866c19a866819986641988660197865c196865819586541948650193864c19286481918644190864018f863c18e8638 else 0x1cd07321cc072e1cb072a1ca07261c907221c8071e1c7071a1c607161c507121c4070e170470c1c287081c187041c087001bf86fc1be86f81bd86f41bc86f01bb86ec1ba86e81b986e41b886e01b786dc1b686d81b586d41b486d01b386cc1b286c81b186c41b086c01af86bc1ae86b8)) else (if page < 19 then (if page < 18 then 0x1ec87b01eb87ac1ea87a81e987a41e887a01e7879c1e687981e587941e487901e3878c1e287881e187841e087801df877c1de87781dd82571dd07721dc076e1db076a1da07661d907621d8075e1d7075a1d607561d507521d4074e1d3074a1d207461d107421d0073e1cf073a1ce0736 else 0x20c883020b882c20a882820988242088820207881c206881820588142048810203880c2028808201880420088001ff87fc1fe87f81fd87f41fc87f01fb87ec1fa87e81f987e41f887e01f787dc1f687d81f587d41f487d01f387cc1f287c81f187c41f087c01ef87bc1ee87b81ed87b4) else (if page < 20 then 0x22a88a822988a422888a0227871b227089a22608962250892224088e223088a22208862210882220087e21f087a21e087621d087221c086e21b086a21a08662190862218085e217085a216085621508522140f750bf43cf213884c21288482118844210884020f883c20e883820d8834 else 0x45462f039c98840349862610982260097e25f097a25e097625d097224289082418904240890023f88fc23e88f823d88f423c88f023b88ec23a88e823988e423888e023788dc23688d823588d423488d023388cc23288c823188c423088c022f88bc22e88b822d88b422c88b022b88ac))) else (if page < 24 then (if page < 22 then 0x27789dc27689d8275813727509d203d49d027389cc27289c8271813f04ac13d04a49c427089c026f89bc26e89b826d89b426c810510549b01c5c9ae26b00ef26a89a826989a426889a026787211ce499c048c99a26600ed2658994264883b264098e263098a21749030db4145045c143 else (if page < 23 then 0x28a0a262890a222880a1e28700a3286814b2860a162850a122840a0e2830a0a28200a12818a042808a001ee42b527f84d50acc9fc1f249fa11949f814dc2230ca4427184c91912a45cd27d82a127d06b30e549f21c0c7f127c02e527b838927b0f29041c9ea27a09e603dc9e427889e0 else 0x2a28a882a18a842a08a8029f8a7c29e8a7811b4a7629d0a7229c04a729b80cb29b07e329a8a6829980292990a622980a5e29704592968455113c4472940a4e2930a4a2920a462910a422900a3e054ca3c28e815128e014f0534a363e24c69116c917138c52928c8a3002a4a2e28b0a2a)) else (if page < 26 then (if page < 25 then 0x2c28b082c18b041224b002bf8afc2be8af82bd8af42bc8af02bb8aec2ba8ae82b98ae42b88ae02b78adc2b68ad82b58ad42b48ad02b38acc2b28ac82b18ac42b08ac02af8abc2ae8ab82ad8ab42ac8ab02ab8aac2aa8aa82a98aa42a88aa02a78a9c2a68a982a58a942a48a902a38a8c else 0x2e00b7e2df0b7a2de0b762dd0b722dc0b6e2db0b6a2da0b660804175062416b2d90b622d80b5e2d70b5a2d60b5602ecb542d48b502d38b4c2d28b482d18b442d08b402cf8b3c2ce8b382cd8487120c47d2cb8b2c2ca8b282c98b242c88b202c78b1c2c68b182c58b142c48b102c38b0c) else (if page < 27 then 0x127c49b1254bf62fd0bf22fc0bee2fb0bea2fa0be62f90be22f80bde2f70bda2f60bd61284bd22f40bce2f30bca2f20bc62f10bc22f00bbe0fdcbbc2ee8bb82ed8bb42ec8bb0061cbae2eb0baa2ea0ba62e90ba22e80b9e2e70b9a2e60b962e50b922e40b8e2e30b8a2e20b862e10b82 else 0x178cc4e094479d0b0c79b0a54c4c1014c4a31203b331188fd3d7cfbb3f3c2091bd45973110c420964c401624c3e1c3cc3c30e88db30e0c3630d0c3230c0c2e30b0c2a30a084d06b41a130981ff3090c223080c1e3070c1a3060c163050c123040c0e3030c0a3020c063010c023000bfe))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x32d01e332c8cb032b8cac32a8ca83298ca43288ca03278c9c3268c983258c943248c903238c8c32281e93220c863210c823200c7e31f0c7a31e0c7631d0c7231c0c6e31b0c6a31a0c663190c623180c5e3170c5a3160f9131583193e4cfa931509f3096cc5231405e5183438505cc179 else (if page < 30 then 0x34b8d2c34a8d28349889f3490d223480d1e3470d1a3460d163450d123440d0e3430d0a3420d063410d023400cfe33f0cfa33e0cf633d0cf233c0cee33b0cea33a01f133981ef3390ce23380cde3370cda3360cd63350cd23340cce3330cca3320cc63310cc23300cbe32f0cba32e0cb6 else 0x36a8da83698da43688da03678d9c3668d983658d943648d903638d8c3628d883618d843608d8035f8d7c35e8d7835d8d7435c8d7035b8d6c063cd6a35a0d663590d623580d5e0564d5c3568d583558d543548d503538d4c3528d483518d443508d4034f8d3c34e8d3834d8d3434c8d30)) else (if page < 33 then (if page < 32 then 0x38a8e283898e243888e203878e1c3868e183858e143848e103838e0c3828e083818e043808e0037f8dfc37e8df837d8df437c8df037b8dec37a8de83798de43788de03778ddc3768dd83758dd43748dd03738dcc3728dc83718dc43708dc036f8dbc36e8db836d8db436c8db036b8dac else 0x3a98ea43a88ea03a784b33a704b73a68e983a58e943a48e903a38e8c3a28e883a18e843a08e8039f8e7c39e8e7839d8e7439c8e7039b8e6c39a8e683998e643988e603978e5c3968e583958e543948e503938e4c3928e483918e443908e4038f8e3c38e8e3838d8e3438c8e3038b8e2c) else (if page < 34 then 0x3c90f223c80f1e09e4f1c3c68f183c58f143c48f103c38f0c3c28f083c18f043c08f003bf8efc3be8ef83bd8ef43bc8ef03bb8eec3ba8ee83b98ee43b88ee03b78edc3b68ed83b58ed43b48ed03b38ecc3b28ec83b18ec43b08ec03af8ebc3ae8eb83ad8eb43ac8eb03ab8eac3aa8ea8 else 0x3e98fa43e884cd3e78f9c3e68f983e58f943e48f903e38f8c3e28f883e18f843e08f803df8f7c3de8f783dd8f743dc8f703db8f6c3da8f663d90f623d80f5e3d70f5a3d60f563d48f503d38f4c3d28f4809f4f4609d426f3d10f423d00f3e3ce8f383cd8f343cc8f303cb8f2c3ca0f26))) else (if page < 38 then (if page < 36 then 0x3fbcff7406101640510124040e25403900c4029008401900440082a94000a7b3ff8ffc3fe8fe93f84ff83fd8ff43fc8ff03fb8fec3fa8fe83f98fe43f88fe03f78fdc3f684cb131c4c13f48fd03f38fcc3f28fc83f18fc43f08fc03ef8fbc3ee8fb83ed8fb43ec8fb03eb8fac3ea8fa8 else (if page < 37 then 0x41f907c41e907841d907441c907041b906c41a90664191060416905841581ed415105207ad0504138b8b128d04c41290484119044410904040f903c40e81e140e103640d0fb740c8fb93ed50303ecc50b030d02e08dcfdf40b102a40a0f1f40990241c7c8e34089020407901c4068c2b else 0x43d90f443c90f043b90ec43a90e843990e443890e043790dc43689ab26250d843590d443490d043390cc43290c843190c443090c042f90bc094d0ba42e10b642d10b242c10ae42b10aa42a10a642910a2428109e427109a426109642510924240fa5423908c422908842190844209080)) else (if page < 40 then (if page < 39 then 0x45c917016c516e45b116a45a11664591162458115e457115a45611564551152454114e453114a45211464511142450113e44f113a44e113644d053944c913044b912c44a912844991244488387448111e447111a44611164451112444110e443110a4421106441110043f90fc43e90f8 else 0x47111c247011be46f11ba46e11b646d11b246c11ae46b01e746a81e546a11a646911a24680fe33ead19e0d040e302dc623102cfdb467017f466919816e51960705194464919005ecf353efc7f93fad18e07f4205074d18c46291884619184460918045f917c0fa517a45e0fe745d9174) else (if page < 41 then 0x490924048f923c48e923848d923448c923048b922c48a922848992244889220487921c486921848592144849210483920c48292084819204480920047f91fc47e91f847d91f447c862147c11ee47b11ea47a11e647911e247811de47711da47611d647511d247411ce47311ca47211c6 else 0x3caca81263419d0bd4315182c4074ab92ac4aa92a84a992a44a892a04a7929c4a692984a592944a492902de528e4a3128a4a212864a112824a0127e25f527c49e927849d927449c927049b926c49a926849992644989260497925c496925849592544949250493924c49292484919244)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x4c213064c113024c012fe4bf12fa4be12f64bd0b1b4bc92f04bb92ec4ba92e84b980ab1ead2e44b892e04b792dc4b692d84b592d44b480a52fb52d007cd2ce4b312ca4b212c64b112c24b012be4af05d54ae8f3d3dbd2b830c4b5b18252b612e430b4ad053d4ac92b016445353f94f67 else (if page < 44 then 0x4e193844e093804de13764dd13724dc136e4db136a4da05614d993624d8135e4d7135a4d613564d513524d4134e4d3134a4d213464d113424d0133e4cf133a4ce13364cd13324cc132e4cb132a4ca13264c9132209ec27309b53204c7931c4c693184c593144c49310343d30e4c3130a else 0x4f90f4f1364f7907253e24f813de4f713da4f613d6090d3d44f48f533d453d04f393cc3e8d3ca2f453c82fcd3c64f113c24f00b954ef93bc4ee93b84ed93b44ec93b04eb93ac4ea842b4ea13a64e913a24e8139e4e7139a105d39816753964e513924e4138e4e3138a4e2055f156c555)) else (if page < 47 then (if page < 46 then 0x515945451485e7514144e513144a51214465111442510143e50f143a50e143650d143250c142e50b142a298d42850994245089420507941c5069418505830f5051412504140e503140a5021406501140206dd4004ff93fc4fe8217260c4d74fe13f64fd13f24fc13ee4fb13ea4fa13e6 else 0x53414ce53314ca53214c653114c253014be52f14ba52e14b652d14b252c14ae52b14aa52a14a652914a2528149e15ed49c526949852594945249490523948c52294885219484520948051f947c51e94780a6d47651d0fc751c947051b946c51a946851994645189460517945c5169458) else (if page < 48 then 0x54b152a54a15265491522548151e547151a3eb551813a55165451512544150e093550c5429508541950454095001cad4fe53f14fa53e14f63e34f8f327458b53d019f53c94f0172d4ee53b05d10b754ea53a058705b418553994e453885e90a454e053794dc27c54da53614d653514d2 else 0x5698fc156915a2568159e567159a0585598565837b5651592564158e563158a56215865611582560157e55f157a55e157655d157255c156e55b156a55a15665591562558155e557155a55615565551552554154e553154a55215465511542550153e54f153a54e153654d153254c152e))) else (if page < 53 then (if page < 51 then (if page < 50 then 0x586961858596145849610583960c58296085819604580960057f95fc57e95f857d95f431dd5f21f555f016ed5ee149c33b14255ec57a95e857995e457895e057795dc57695d857595d457495d057395cc57295c857195c457095c056f95bc56e95b856d95b456c95b056b95ac56a95a8 else 0x5a4168e5a3168a040568809dd6865a1168209c568059f826b59f167859d967459c967059b84ab59b166a59a16665991662598165e597165a59616565951652594164e099d64c59296485919644590964058f963c58e963858d963458c963058b962c58a962858996245889620587961c) else (if page < 52 then 0x5c016fe5bf16fa5be16f65bd16f25bc16ee5bb16ea5ba16e65b916e25b816de5b716da5b616d65b516d25b416ce5b316ca5b216c65b108e15b096c03e656be5af16ba5ae16b65ad16b25ac16ae5ab16aa5aa16a65a9015d5a890055a8169e5a7169a5a600e506f446f04256965a51692 else 0x5d997645d897605d7975c5d697585d597545d497505d3974c5d28f7f0f2d7485d18b7d5d117425d0173e5cf173a5ce17365cd17325cc172e068cf57239d72c5ca8be12814f873e1460307648735ca17265c917225c8171e5c7171a5c617165c517125c4170e5c3170a5c217065c11702)) else (if page < 55 then (if page < 54 then 0x1e7c1830fb419317cd7d03d357ce0b5d7cc5f297c813ad7c65f117c25f017be5ef17ba5ee17b618157b45ec840f5ec08bf5eb97ac5ea97a85e997a45e897a05e7979c5e697985e597945e497905e3978c5e297885e197845e097805df977c5de97785dd97745dc97705db976c5da9768 else 0x610984060f983c60e983860d983460c983060b982c60a982860998246089820607981c606981860598146049810603980c6029808601980460098005ff97fc5fe86075fe17f65fd17f25fc17ee5fb17ea5fa17e65f917e25f8084b5f7826117b57dc214d7da5f605ff5f597d45f485f7) else (if page < 56 then 0x63098c062f98bc62e98b862d98b462c98b062b98ac62a98a862998a462898a0627989c626989862598946249890623988c62298886219884620988061f987c61e987861d987461c987061b986c61a986861998646189860617985c616985861598546149850613984c61298486119844 else 0x64d045764c8453113444564a192664902ed64899200bad91e0ba42e7647191a64619166451912644190e643190a6421906641190264018fe63f052163e98f863d98f463c98f00c7d8ee63b18ea63a18e610358e463898e063798dc63698d863598d463498d063398cc63298c863198c4)))))) else (if page < 86 then (if page < 71 then (if page < 64 then (if page < 60 then (if page < 58 then 0x66d19b266c19ae66b19aa66a19a666919a2668199e667199a66619966651992664198e663198a66219866611982660197e65f197a65e197665d197265c196e65b196a65a19666591962658195e657195a65619566551952654194e653194a65219466511942000d94064f993c64e1936 else (if page < 59 then 0x68b9a2c68a9a286899a246889a206879a1c6869a186859a146849a106839a0c6829a0868182f16811a0268019fe67f19fa67e19f667d19f267c19ee67b19ea3dcd9e867999e467899e067799dc6768c2767619d667519d267419ce67319ca67219c667119c267019be66f0485120447b else 0x6a28f636a21a866a1025520e4195215c84921045f51635a826a0023569f9a7c1dacb732425a7a69e030d0c1da7669d1a723f55a7069b823169b1a6a69a1a666991a626981a5e6971a5a6961a566951a526941a4e1274499124da466911a42690033568f9a3c68e9a3868d9a3468c9a30)) else (if page < 62 then (if page < 61 then 0x6bc1aee6bb1aea290435d6ba035b6b99ae4256dae26b81ade6b71ada6b61ad66b51ad26b41ace6b3034f6b29ac86b19ac46b09ac06af9abc6ae9ab86ad9ab46ac83556ac1aae6ab1aaa6aa1aa66a91aa26a81a9e6a71a9a6a60f5b6a59a946a48f556a41a8e08f48376a3023308bcfb1 else 0x6dc1b6e6db1b6a6da1b666d91b626d81b5e6d71b5a6d61b566d51b526d41b4e6d31b4a6d21b466d11b426d01b3e6cf1b3a6ce1b366cd1b326cc1b2e6cb1b2a6ca1b266c91b226c81b1e6c71b1a6c61b166c51b126c41b0e6c31b0a6c21b066c11b026c01afe6bf1afa6be1af66bd1af2) else (if page < 63 then 0x6fb9bec6fa9be86f99be46f883c56f81bde6f71bda6f61bd66f51bd26f41bce6f31bca6f21bc66f11bc26f01bbe6ef1bba6ee1bb66ed1bb26ec1bae6eb1baa6ea1ba66e91ba26e81b9e6e71b9a6e61b966e51b926e41b8e6e31b8a6e21b866e11b826e01b7e6df1b7a6de1b766dd1b72 else 0x7149c507139c4c23fc16f2655c4a71203670afdc463fd4c0d71109f73fc5c427101c3e3fb481d70f1c3a70e1c3670d1c3270c1c2e70b1c2a70a1c267091c227081c1e7071c1a7061c167051c127041c0e70304c913144bf7011c027001bfe6ff1bfa6fe1bf60f25bf40f043bb6fc9bf0))) else (if page < 67 then (if page < 65 then 0x7301cbe72f1cba72d9cb272c03130744165055c0cd72b84df72b0ffb72a9ca87299ca47289ca07279c9c7269c987259c947249c907239c8c7229c887219c847209c8071f9c7c71e022171d9c7471c9c7071b9c6c71a9c687199c640d65c620d5dc607179c5c7169c584005c56715034d else (if page < 66 then 0x7489d207479d1c7469d187459d147449d100d4dd0e0d45d0c7429d087419d0474081f57400f3726a5cfe14ecd0573f085f0cbc3d773e9cf873d9cf41f9c41d0e6dcf273c1cee73b05c373a9ce82a8dce67391ce27381cde7371cda7361cd67351cd27341cce7331cca7321cc67311cc2 else 0x7681d9e7671d9a7661d967651d927640f713d95d8e7631d8a7621d867611d827601d7e75f1d7a75e1d7675d1d7275c1d6e75b1d6a75a1d667591d607579d5c75684db7561d567551d527541d4e7531d4a7521d467509d4074f9d3c74e9d3874d9d3474c9d3074b9d2c74a9d287499d24)) else (if page < 69 then (if page < 68 then 0x7859e147849e101574559154de0e7831e0a7821e0077f9dfc77e9df877d83c70efc3b977d1df277c1dee77b1dea77a1de67791de27781dde7771dda7761dd67751dd27741dce7731dca7721dc67711dc27701dbe76f00ad76e9db876d9db476c9db076b9dac76a9da8769835f7691da2 else 0x79f9e7c79e9e7879d9e7479c9e7079b9e6c79a9e687999e647989e60797839d7971e5a7961e567951e527941e4e7931e4a7921e467911e4279007dd1f3de3e78f01b91fd5e3a0e7c3ad78e03a306cde3678d1e3278c1e2e78b04031c9de2a78a1e2678902297889e207879e1c7869e18) else (if page < 70 then 0x7ba9ee87b99ee47b885d77b81ede7b71eda7b61ed67b51ed20bdc2f315f5ed01c45ece7b31eca7b2036313b477f7b19ec41805ec27b01ebe7af1eba7ae04f17ad9eb47ac9eb07ab9eac7aa9ea87a99ea47a89ea07a79e9c7a69e987a59e947a49e907a39e8c7a29e887a19e847a09e80 else 0x7d89f607d79f5c7d69f587d59f547d485b57d41f4e7d31f4a7d21f467d11f427d01f3e7cf1f3a7ce1f367cd1f32280df307cb9f2c7ca9f28164df267c91f227c81f1e7c71f1a7c61f167c51f127c41f0e7c31f0a7c21f067c11f027c01efe7bf1efa7be1ef67bd1ef27bc1eee7bb038f)))) else (if page < 78 then (if page < 74 then (if page < 72 then 0x7f39fcc042dfca7f21fc67f11fc27f01fbe7ef03c37ee9fb87ed83bd7ed1fb20eddfb0404dfae7eb1faa7ea1fa67e91fa27e81f9e7e71f9a7e61f967e51f927e41f8e7e309790305f8a00f5f887e19f847e09f807df9f7c7de9f787dd9f747dc9f707db8f590cfdf6c7da9f687d99f64 else (if page < 73 then 0x80f203a80e203606a603480ca03080ba02c80aa0288098a9f8092022808201e807201a80620168052012804200e803200a802200680120028001ffe7ff1ffa7fe1ff67fd1ff27fc1fee7fb1fea7fa1fe67f91fe21b047f7144c15534447ff7f81fde3f45fdc7f69fd87f59fd47f49fd0 else 0x827209a8262096825209282403758238333823208a8220c8132543053084c5f3d74a8521dca172fe499704e40c7821a0841436082820207e81f207a81e207681d207281c206e81b206a81a20668192062818205e817205a81620568152052814204e813204a81220468112042810203e)) else (if page < 76 then (if page < 75 then 0x123e150853845d853214a110e14811fe1461104479851047710fe1428500f8b83d20f283c20ee83b20ea83a20e683920e283820de83720da83620d683520d283420ce235c92983320ca83220c683120c283020be82f20ba82e20b682d20b282c20ae82b20aa82a20a682920a2828209e else 0x86c045186b84c386b21aa86a04bd869a1a412ee1a2868219e867219a86621968652192864218e863218a8622186861218286004b185fa17c3e8617a0b2c4b50c9e17885da17485ca17085ba16c85aa1682cae16685921628580f1d117e15e857215a112c497856215611244918552152) else (if page < 77 then 0x887a21c886a218885a214884a2108838fdd3f5e20c882a208881a204880a20087fa1fc87ea1f887da1f487ca1f087ba1ec87aa1e8879a1e4878a1e025fe1de87721da87621d687521d28740d033da501d873a1cc3e74f9f872a1c8871a1c4870a1c086fa1bc86ea1b886d846186d21b2 else 0x8a1a2848a0a28089fa27c89ea27889da27489ca27089ba26c190626a89a22668992262898225e897225a896225689522521c66250065e24e0c4624c0b4c1ab2e3e24a89222460f4e24416be242169e24088fa23c88ea23888da23488ca23088ba22c88aa228889a22408b6222271e220))) else (if page < 82 then (if page < 80 then (if page < 79 then 0x8bda2f48bca2f08bba2ec8baa2e88b9a2e42f9e2e28b822de8b722da8b622d68b522d28b422ce8b322ca8b222c68b122c28b00f7d8afa2bc8aea2b88ada2b48aca2b08ab85498ab22aa234c4638aa22a68a922a2155e2a08a785518a7229a8a6054f8a5a2948a4a2908a3a28c8a2a288 else 0x8db236a8da23668d923628d8235e8d7235a8d623568d523528d4234e8d3234a8d223468d1086b8d087ed8d0233e8cf233a8ce23368cd23328cc232e8cb232a15bc8338ca23268c923228c8231e8c7231a8c623168c523128c4230e8c3230a8c223068c123028c022fe8bf22fa073e2f8) else (if page < 81 then 0x26bcaa98f523d28f423ce8f323ca8f223c68f123c28f023be8ef23ba8ee23b68ed23b28ec23ae8eb23aa8ea23a68e923a28e8239e17f420d242c9058e7082d8e6a398231c8c58e58c038e523928e4238e8e3238a8e223868e123828e0237e8df237a8de237605c63748dc82998dc236e else 0x1a9c66b1a94669194c693199c691199468f198c651198643490ca43090ba42c90aa428909a424908a420907a41c906a418905a414904a410903a40c902a408901a404900a4008ffa3fc8fea3f88fda3f48fca3f08fba3ec8faa3e88f9a3e4144450f8f8a3e08f7a3dc8f6a3d807de3d6)) else (if page < 84 then (if page < 83 then 0x93724da93624d6000468593524d293424ce93324ca197c6839320681931a4c4930a4c092f865d1adc67f1ad467d1ac467b196c68d19e468b19dc68719d64b092ba4ac92aa4a8929a4a4928a4a01964673927a49c926a498925a494195c671924866f924248e923248a92206551aa466d else 0x948074f1a8651e1d3469f94707431cee51a1a7469b94625163e049134065017134c62b3f0c751122c9110be41b13d8500f1b5e512944250e943250a94206d51a66506941250294024fe93f06d31a5e4fa1a564f893da4f493ca4f01b0c6cb93a24e603749a593900bd1b7458393824de) else (if page < 85 then 0x96fa5bc96ea5b896da5b41d2c6e596c87491b8e5b01d046eb1b846df96ba5ac1b2656e95b256a95a256695906c71af6562958255e957255a95606c51dd46bb1dcc6b91db654a95206d1951a544950a54094fa53c1b3c6af94ea53894da53494ca5301b347611ab475f1aac7591afe522 else 0x98da63498ca63098ba62c98aa628989a624988a6201dc476f9878765985a614984a610983a60c982a6083f4cfa7981a604980a60097fa5fc97ea5f897da5f497ca5f097ba5ec97aa5e8979a5e4978a5e0977a5dc976a5d81d7475b97587533f265ce97325ca97225c697125c29700cfd))))) else (if page < 100 then (if page < 93 then (if page < 89 then (if page < 87 then 0x11ad003402e6ca1cfe6c89b1a6c49b0a6c01d8e6be1cf66bc9aea6b89ada6b41e147571e0c7551ba66b29ac267899da67499ca67099ba66c99aa668999a664998a660997a65c996a658995a654994a6503ddc9591e2478799387791e0664c992a648991a644990a64098fa63c98ea638 else (if page < 88 then 0x9c5a7149c4a7109c3a70c9c2a7080024ad12b2ca5506342859c187931e4478f1e342392b541df9c0a7009bfa6fc9bea6f81b6c78b9bda6f49bca6f09bba6ec1b64f3f9baa6e81c4e6e61d1e6e49b8a6e09b7a6dc1dde6da1d166d89b5a6d49b4a6d01df47691dec7679b3a6cc3e0c241 else 0x9e4278e9e3278a9e227869e127829e0277e9df277a204480f9de079720267762bf4af72bc4aff9db276a9da27669d927629d8275e9d7275a9d627569d527529d4274e9d3274a9d227469d127422b9cae32b74ae99ce27369cd27329cc272e9cb272a9ca27269c927229c8271c9c6a718)) else (if page < 91 then (if page < 90 then 0x9ffa7fc9fea7f89fda7f49fca7f09fba7ec9faa7e89f9a7e49f888071e667e09f7a7dc9f6a7d89f5a7d49f4a7d09f3a7cc9f2a7c89f1a7c49f0a7c09efa7bc9ee880d202c7959ed8b332c34b072cd48b522b481922c67ac9eaa7a89e9a7a49e8a7a09e7a79c9e6824b9e627969e52792 else 0xa1d2872a1c286ea1b286aa1a2866a192862a18285ea17285aa162856a152852a14284ea13284aa122846a112842a100ba72d0cb3d002c8b322ac817a0da834a0ca830a0ba82ca0aa828a09a824a08a820a07a81ca06a818a05a814a04a8100034813a03a80ca02a808a01a804a00a800) else (if page < 92 then 0xa3b28eaa3a28e6a3928e2a3828dea3728daa3628d6a3528d2a3428cea3328caa3228c6a3128c2a3028bea2f28baa2e28b6a2d000522be8b222a68b020568aea2b28aaa2a28a6a2928a2a28289ea27289aa262896a252892a24288ea23288aa222886a212882a20287ea1f287aa1e2876 else 0xa57295aa562956a552952a54294ea53294aa522946a5129422b94ae12b6e93aa4e2936a4d2932a4c292ea4b292aa4a2926a492922a48291ea47291aa462916a452912a44290ea43290a2b4cacf2b24a5324d48bb22e48b7a422906a412902a4028fea3f28faa3e28f6a3d28f2a3c28ee))) else (if page < 96 then (if page < 94 then 0xa71a9c4a70a9c0a6fa9bca6ea9b8a6da9b4a6c89b526ce9b024de9ae2cc4b0b2c1400729149bf29269a6a6929a2a68299ea67299aa662996a652992a64298ea63298aa622986a612982a60297ea5f09b926de97aa5e093926c69762becaf52bbe96ea5b296aa5a2966a592962a58295e else (if page < 95 then 0xa8eaa38a8daa34a8caa30a8baa2ca8aaa28a89aa24a88aa20a878ba52d04b3b292c9c326f6a16a852a12a842a0ea832a0aa822a06a812a02a8029fea7f29faa7e29f6a7d000fa7ca9f0a7ba9eca7aa9e8a79a9e4a78a9e0a77a9dca76a9d8a75a9d4a74a9d024f69ce24ee9cca72a9c8 else 0x2b66ac82b5ca4daab2aaaaaa2aa6aa92aa2aa82a9eaa72a9aaa62a96aa52a92aa42a8eaa32a8aaa22a86aa12a82aa02a7ea9f2a7aa9e2a76a9d0a47a9c89c1a9c09bba9baa6ca9aaa68a99aa64a98aa60a97aa5ca96aa58a95aa54a94aa50a93aa4ca92aa48a91aa44a90aa40a8faa3c)) else (if page < 98 then (if page < 97 then 0xacaab28ac9ab24ac8ab20ac7ab1cac6ab18ac5ab14ac4ab10ac38b3fac32b0a2ce6b082cdeb06ac12b02ac02afeabf2afaabe2af6abd2af2abc2aeeabb2aeaaba0acd2c26ae62c0eae42c06ae2ab82adeab72adaab62ad6ab52ad22b1caf3ab40a572bb6ace2baeacc2944adfab28a4f else 0xaeaaba8ae9aba4ae8aba0ae7ab9cae6ab98ae5ab94ae4ab90ae3ab8cae2ab88ae1ab84ae0ab80adfab7cadeab78addab74adcab70adbab6cadaab68ad9ab64ad8ab60ad7ab5cad6ab58ad5ab54ad4ab50ad3ab4cad2ab48ad1ab44ad0ab40acfab3caceab38acdab34accab30acbab2c) else (if page < 99 then 0xb0aac28b09ac24b08ac20b07ac1cb06ac18b05ac14b04ac10b03ac0cb02ac08b01ac04b00ac00affabfcafeabf8afdabf4afcabf0afbabecafaabe8af9abe4af8abe0af7abdcaf6abd8af5abd4af4abd0af3abccaf2abc8af1abc4af0abc0aefabbcaeeabb8aedabb4aecabb0aebabac else 0xb2aaca8b29aca4b28aca0b27ac9cb26ac98b25ac94b24ac90b23ac8cb22ac88b21ac84b20ac80b1fac7cb1eac78b1dac74b1cac70b1bac6cb1aac68b19ac64b18ac60b17ac5cb16ac58b15ac54b14ac50b13ac4cb12ac48b11ac44b10ac40b0fac3cb0eac38b0dac34b0cac30b0bac2c)))) else (if page < 107 then (if page < 103 then (if page < 101 then 0xb4aad28b49ad24b48ad20b47ad1cb46ad18b45ad14b44ad10b43ad0cb42ad08b41ad04b40ad00b3facfcb3eacf8b3dacf4b3cacf0b3bacecb3aace8b39ace4b38ace0b37acdcb36acd8b35acd4b34acd0b33acccb32acc8b31acc4b30acc0b2facbcb2eacb8b2dacb4b2cacb0b2bacac else (if page < 102 then 0xb6aada8b69ada4b68ada0b67ad9cb66ad98b65ad94b64ad90b63ad8cb62ad88b61ad84b60ad80b5fad7cb5ead78b5dad74b5cad70b5bad6cb5aad68b59ad64b58ad60b57ad5cb56ad58b55ad54b54ad50b53ad4cb52ad48b51ad44b50ad40b4fad3cb4ead38b4dad34b4cad30b4bad2c else 0xb8aae28b89ae24b88ae20b87ae1cb86ae18b85ae14b84ae10b83ae0cb82ae08b81ae04b80ae00b7fadfcb7eadf8b7dadf4b7cadf0b7badecb7aade8b79ade4b78ade0b77addcb76add8b75add4b74add0b73adccb72adc8b71adc4b70adc0b6fadbcb6eadb8b6dadb4b6cadb0b6badac)) else (if page < 105 then (if page < 104 then 0xbaaaea8ba9aea4ba8aea0ba7ae9cba6ae98ba5ae94ba4ae90ba3ae8cba2ae88ba1ae84ba0ae80b9fae7cb9eae78b9dae74b9cae70b9bae6cb9aae68b99ae64b98ae60b97ae5cb96ae58b95ae54b94ae50b93ae4cb92ae48b91ae44b90ae40b8fae3cb8eae38b8dae34b8cae30b8bae2c else 0xbcaaf28bc9af24bc8af20bc7af1cbc6af18bc5af14bc4af10bc3af0cbc2af08bc1af04bc0af00bbfaefcbbeaef8bbdaef4bbcaef0bbbaeecbbaaee8bb9aee4bb8aee0bb7aedcbb6aed8bb5aed4bb4aed0bb3aeccbb2aec8bb1aec4bb0aec0bafaebcbaeaeb8badaeb4bacaeb0babaeac) else (if page < 106 then 0xbeaafa8be9afa4be8afa0be7af9cbe6af98be5af94be4af90be3af8cbe2af88be1af84be0af80bdfaf7cbdeaf78bddaf74bdcaf70bdbaf6cbdaaf68bd9af64bd8af60bd7af5cbd6af58bd5af54bd4af50bd3af4cbd2af48bd1af44bd0af40bcfaf3cbceaf38bcdaf34bccaf30bcbaf2c else 0xc0ab028c09b024c08b020c07b01cc06b018c05b014c04b010c03b00cc02b008c01b004c00b000bffaffcbfeaff8bfdaff4bfcaff0bfbafecbfaafe8bf9afe4bf8afe0bf7afdcbf6afd8bf5afd4bf4afd0bf3afccbf2afc8bf1afc4bf0afc0befafbcbeeafb8bedafb4becafb0bebafac))) else (if page < 111 then (if page < 109 then (if page < 108 then 0xc2ab0a8c29b0a4c28b0a0c27b09cc26b098c25b094c24b090c23b08cc22b088c21b084c20b080c1fb07cc1eb078c1db074c1cb070c1bb06cc1ab068c19b064c18b060c17b05cc16b058c15b054c14b050c13b04cc12b048c11b044c10b040c0fb03cc0eb038c0db034c0cb030c0bb02c else 0xc4ab128c49b124c48b120c47b11cc46b118c45b114c44b110c43b10cc42b108c41b104c40b100c3fb0fcc3eb0f8c3db0f4c3cb0f0c3bb0ecc3ab0e8c39b0e4c38b0e0c37b0dcc36b0d8c35b0d4c34b0d0c33b0ccc32b0c8c31b0c4c30b0c0c2fb0bcc2eb0b8c2db0b4c2cb0b0c2bb0ac) else (if page < 110 then 0xc6a8bb7c69b1a4c68b1a0c67b19cc668ef3c65b194c64b190c63b18cc62b188c61b184c608ee9c5fb17cc5eb178c5db174c5cb170c5bb16cc5ab168c59b164c58b160c57b15cc56b158c55b154c54b150c53b14cc52b148c51b144c50b140c4fb13cc4eb138c4db134c4cb130c4bb12c else 0xc8ab228c89b224c88b220c87b21cc86b218c85b214c84b210c83b20cc82b208c818ef53c5cf072ea71fc3c3cbabc7db1f42eb71f0c7bb1ec3c571e83c271e4c788bafc77b1dc2ec71d8c75b1d43bf71d0c73b1cc2ecf1c8c71b1c43bef1c0c6fb1bcc6eb1b8c6db1b4c6c8bb5c6bb1ac)) else (if page < 113 then (if page < 112 then 0xcaab2a8ca9b2a4ca8b2a0ca7b29cca6b298ca5b294ca4b290ca3b28cca2b288ca1b284ca0b280c9fb27cc9eb278c9db274c9cb270c9bb26cc9ab268c99b264c98b260c97b25cc96b258c95b254c94b250c93b24cc92b248c91b244c90b240c8fb23cc8eb238c8db234c8cb230c8bb22c else 0xcd0333eccf333acce3336ccd3332ccc332eccb332acca3326cc93322cc8331ecc7331acc63316cc3b30acc23304cc0b300cbf32facbe32f6cbc8283cbc32eecbb32e8cb9b2e4cb8b2decb732dacb632d4cb4b2d0cb3b2cacb232c6cb132c0cafb2bccaeb2b8cadb2b4cacb2b0cabb2ac) else (if page < 114 then 0xcf033becef33bacee33b6ced33b2cec33aeceb33aacea33a6ce933a2ce8339ece7339ace63396ce53392ce4338ece3338ace23386ce13382ce0337ecdf337acde3376cdd3372cdc336ecdb336acda3366cd93362cd8335ecd7335acd63356cd53352cd4334ecd3334acd23346cd13342 else 0x33e6cf8b3decf6b3d8cf533d2cf433cecf333cacf233c6cf133c2)))))))
  (v >>> (14*(i%64))) &&& 16383
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4302101041810b905902c403201800b823c11508704341f80e506c035805602600f01fc0fa07b04f024811e08504182040fc07c03d475409603e01d80c405e02d01500940345e8056016800c0a104a021c10004f02000cc058018bcc5a26d435f7bb65b89c8b4bb else 0x9184683e41e92c195dc2241e12ae15382221e029eb3193cc0b50a7d31c29c12e00e806c3062c915c40d0bdc2d99330dc92231d715ad310cca23b4f287bc3cc1de0eec3395585c3056aa80b705ac07d839c1b81800ba059819c1c90de06c019e1600e586e835c1ac) else (if page < 3 then 0x4f004e53ae70000219c0e034057fd2f3ccdc0a01c3c0d8186c371bbb33825e79781ac830ba65d02e71734b6c39d1cd9508a803972b815b87312672bd06bc35a2e016f06acade56d16d007caa21650b189104841612a094fc48005d07f0dea3facc32c395881fecbb else 0x36a27443a434da20c1b153a75a3ac24b92567284f927c0e7c91caf5062441ad150c906f539f0379e084ec6a2b3b09b8adc2949db0a1331432311a5a88ac22274e61641b5e6b923b0ff0df5a3e6d65ed29f026c1409b0bbe1af816f3cfd7cc31c66f34baf39afc367)) else (if page < 6 then (if page < 5 then 0x1a2a24559e87b65ca23d59ccb54472b35965c8f64c80006acd8a0388d10e0e6e92303be92be6fd0322fb6c880230a882fd6675c010cbc140435ec487bbc1e04ee0780cd0c27f10609d00a0b390161a3885441e3655a6064c6d436e10c50806a06ee0d427402ce671 else 0x1c7933c70d4e78b8a9ee2e0eaa1c6b8d9c66e31718163391fc8fe47af4c6dbc8f6bb880a6ba196e4785365bbc8fe47f23cdf7c8f7faf23f91fc8f1049698b47c8fe47f23f91e8f013b876468c5941a1f23d7234020121be440cbc919c800791e1a4e47d7cb83c361) else (if page < 7 then 0xe47f23d8680dbe47c9e0261c8fe47950c1d3c8f7fb723e2d1c8f8613ce9e7100b804bc6a0eb073794400391fc8fe47838c2929e78e28d818c815f0d2bb224ec15b83183b028c59b96d86140bc13370b84b420070c07ea9ea07135f5ae3ba151038e773c9c058806c else 0x1b8f23f91fc8f34f81946fc066e47b5f791e9c5e47f23c713c8f020f23f91fc8f831723e6afc8f267723da5efc58773ee23e8fc3876c7c1f850ec8f6f23cde9c8f0ca4458711c8f0d082de22835388bc4ba0b7c8f0cc164455fc8f8c0723f91e58a4ca1c0b91fc8f))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x95b9949d012b495901dc0ec20a66217d6b7fc8fe47967e729302965caf0b925e271f1781c792fe2efb8ee58f2c32ef38ea5732b5958f23f91fc8fe47f23f91fc8fe47f23d62dc8f2cd723f91fc8f0ffc17391e211586958791fc8f6b338453c60ef53c1bde219c8f else 0xe47f23f91fc8fe47f23f91f15c1b9c59dae6bf30a60138b8fc8f819723e134b3d5a516929da159e47a2f11b0fd046bbf3e5f88d67e74be25eaa8941c4b710752e2e478d499545972f8018d24e6ab35fbb3cd7cece9631af5d9b2c295f857a9d263b32a3a08ca6e81) else (if page < 11 then 0x105c5bd74bc8f098f23f91fc8f9edf23f91e135e47f23c704af258143ed6030fa9c7ac021f338c9c4723c40f398e47f23f91fc8fe47aa1a0ce99e2ceaa0b91fc8f0c3723c2645c6632f23f91ee1e014f23c0ea1d4075808241b449a24498d224c63e47f23f91fc8f else 0x6c2508427a0226c03bd1af7c8f00e362791ebca5be1c10dffc8f02df23f91e3908bd2a486a8bd4e4796597afc8fe47f23e0ac42be47f23d8ce9dde47c6db91e9bd9aa82bb91fc8f9a98e0791e1431c1ac2f91e152376723e33ea83e47bbcd7b86e75e804e2985c8f)) else (if page < 14 then (if page < 13 then 0xa54529a9494a1a4fd27692548aa4452028fd47ca3cd1de8eb473a59d2aa947493a45d20a8f7474e47f23f91fc8fe47f23f91f371e47f23c1abc8fe47f23f91fc8f29f723e9d80eae47f23d3c8a16e47866f91e20309a01a0b33c8fe479c0d4f2a8b6cd35a5a2d163 else 0xe47f23f91fc8f0a09bb4279c8fe478e02a655a90fcd4e2a6b531a98530ebc75dba71d3729a9516a87d41e99552da93547a99720fa80d496a3951aa54d29cb254a5a875416a07481a3fd1f42534fda7d53d69e94dba69d3468f5478a3b528a941c8fa4f52ea9654b0) else (if page < 15 then 0x8b3571eb8b58cae7d476a37573ab95465ddb5c6ae255c2b6b506a825536a99502ad656aaa954eaa7f53eea73536aead7369f1533addd6ce9ee553e47f23c18bc8fe47f23d7cbc8f88586803945544838de09f13632aff23ebaf16d3728ce8607c8f07407f4b1fc8f else 0x905723f91e9d4907446791e58ee47cfa391e0f082e8d08bd9c8fe47c47b91fc8fe47b1a791fc8f88e884f91e5a1057f23f91fc8fe47f23c6785a71a08dd791fc8fe47f23d557c8fe47f23f91fc8f6bf9bf0df566fb185962be15efaf757b6bc558fac756b6b5758b)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xe47f23f91fc8f935f23da29c8f104723e7d5c8fe4786541b5c8f8321514171c8f77b8135b0e188e479b61b18ef6102009f91eef5e47f23ca94ef9782000e7b4205e47d07391fc8fe478804401c8fe47bfab91f650b4f5b76d11633b19596acb362fb38068f91e0ed else 0x7fd9bcb91e078e4781b791fc8f0ccf23f91e19a68ef23d20cce00c7f23cdc5c8f94cf23e72bc8fe47f23f91fc8fa0cd06391e0746b2084ae2170fb87594ad4164fb70d946d3f6dfe4783bb91fc8f3bd723f91fc8fe47f23f91e337e47f23f91fc8fe47f23f91fc8f) else (if page < 19 then 0x98ea97791f1d8e47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23de6b590e47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47de16f0774ebb8dc4791fc8fe47f23f91f298e47f23c30815819c723c30e5982e4723e9e14e8106087e83eeebe47d078a89c8f else 0xe47f23f91fc8f7f8723ce10bc5e47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8f9a0f23ef597dcbb55eaefb5752ba8ddd2ee774da1f8e552e1069e47d31b91fc8fe47f23f91fc8f9343fe791fc8fe47a9f791e96fe47f23d697c8f)) else (if page < 22 then (if page < 21 then 0xe47f23d1ddc8fe47f23f91fc8fe47f23f91fc8fe47f23d6cfc8fe47f23f91fc8fc0457d2e25803c005ff2f5b769bef5daf91ef3be47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8f935723f91fc8fe47f23f91fc8fe47b46634bc8f else 0xb1558b6e97c8fb165d2b01562bba4e01f00b610b09dcc6c25730c015846e5f7ffbfed7aee2b5f6b8a606abeb713c05f23f91fc8fe47f23f91fc8f0bff23f91fc8fe47f23f91f43ee47f23e0a7c8f919723f91fc8fe47f23f91fc8fe47f23f91fc8fe47c9b391ea7e) else (if page < 23 then 0xe47b4b391ea67e478721dd9c8f1a5723f91fc8fe47f23f91fc8fe47f23d519c8fe47f23c5bbc8fe47f23f91fc8fe47f23ed477afc185a8af5d82dc15d94ecad76fe47f23e5a2376e47f23f91fc8fe47f23d569c8fe47f23f91fc8fe47d956edd819b2a5db702f815 else 0xe47f23f91f269e47f23d64fc8fe47aa7f91fc8f9daf23f91ed1ae47f23f91fc8fe47f23f91eb29e47f23f91fc8fe47f23f91fc8fe47f23f91fc8fdbf6e0b71fb97dcd6e8f74dba9b525ec391fc8fe47f23f91fc8fe47ac8b91e3949adf23d250385e47f23f91fc8f))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xe47f23f91fc8f635f23f91fc8fe47f23f91e5cae47f23f91fc8f937723f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91ea8de47f23d201c8f749723f91f26fe47f23f91fc8fe47f23f91fc8fe47bfcb91fc8fe47f23e82dc8f else 0x1bdd50391fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47af7791fc8fe47c9c791fc8fe47f23f91fc8fe47f23f91f272) else (if page < 27 then 0xe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91f20b561f23f91fc8fe47c19a6280c4 else 0xe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8f)) else (if page < 30 then (if page < 29 then 0xe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47a3e391fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8f else 0xe47ee4f717c8fe47eeb36edc8fe47f23f91fb6ae47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8fe47f23f91fc8f) else (if page < 31 then 0x6984e88692b3cac89341d370b6547869f91f31354042d5dfd4e5378c9b5e191c668f3c21660b2f59f35e791e0c2080f23f91fc8faed2a4391fc8f835275b91fc8fe47f23d4fe588e47f23f91fc8f4854b3391fc8fdd5ee7f91fc8fdd3f23f91fb9ddd5723f91fc8f else (if page < 32 then 0x2f23e061c8f47f3fcf91efef47fbfad3a68ea4e12a053d48e94874cd93c5c8f99abb8eacf207377f23c1835495c70e129d6c3e4eaf23cde091648c2455226f0005f2fd53d270aab325216572df9874c3f91ecdde47801ce1670e5ef2f7e55c5cb68c345eb834f1 else 0xe47cc4b91f4efa77723e3d637ca7214eeb7bc8fe47b332b7d003))))))
  (v >>> (13*(i%64))) &&& 8191
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9e011007801ef008803c00ff008803c00f2208d0088036680b402200d9a01d0088036d00e804401b3402200d002da0110068017a01100680165806c016003ac03600b001ec01e00b001ec01a00b001c8822402200992029008802648064022009a4032011004c9008802400b48044012005c804401200592011004801e9008802400f9008802400f1c04e007001c700b801c0073805c00e0038e00f003800e7007801c0077007801c0071c012007001ce009003800ee009003800e08084022009002800c00400162809400a0038a015002800e500a80140071401a005001ca00d002800ea00d002800e2802400a00394012005001d4012005001d1820c04600387041801c0070a083002800e040420110048014006002000e0c086007001c1808c00e00383009801c0070600b003800e0c086005001c1808c00a0038300980140070600b002800e0c00e005001c8438b14d6a0a,0xa9c0a6e0a410a1509e609b8098a095d092f090208d608a8087b084f082307f407c60798076b073d071006e406b60689065d062f060105d405a60579054d051f04f204c604620434040603d903ab037e0352032402f702cb029c026d023e01da01ab017c014d011e00ef00c0009100620033002b0026001e0017000f000a00020000) else (if page < 2 then (0x26c0b601b005cd80ec03600b9b02d806c0273603b00d804e6c0b601f00dcd80ec03e01b9b00f806c0173601f00d804e6c0b601d00dcd80ec03a01b9b00e806c0173601d00d804e6c03e01d00df902c80e40331804c00e004001900b00500111804c016007002000c80580113205900c8026640b201900acc81640320178b840e2c09601b0078030017009001a2c09602b0078030017009001a2c09602b00d803c017009001a5c0ae03700bd701b805c00f2e05700c805e5c06e01900bee01900b801f700f806402f15081da825406a0158a02500a803400c00540240048a02500a803400e00540240049502a80d402b5406a015002ca81540320159501a806402b4c036013001e601b009800f6017009800f6015009800f44122051008d88244062011a104880840231002800c00400110070030011220510188046440a2021008c880c404201191028804401322031008802644042011004c8814402200d91018804401b2202100880364402200d004c8814402200f91018804401f22021008803e4402200f004c8804401e00d91047804401f3c05e011007cf00f804401f7807c02200f,0xd220cf30cc40c950c660c370c080bd90baa0b7b0b4c0b1d0aee0abf0a910a2d09c9099a096b093c092608c2085e07fa07cb079d076e073f071206e506cf06a0063c05d805a9057b054c051d04ef04c20496046a043b040c03dd0379034a031b02ec02bd028e025f0230020101d201a301740145011600e700b80089005b002d0000) else (0x127081c9814c03601700a004e02200349814c06601700a004e02200349814c06601b00a004e02200349814c06601b00b804e0220035380dc05e027ce037017809f380a404e007ce037014809f7014809c00f9c05e029013de029013801f701780a404f2508dc9420724052019006802c0128088009a80b404a005ca03501480975014809400b9405a029012da0290128017501680a404b8c066023001e3015808c0078c04e023001e3012808c00784082021008e1010806402304042019008e101080740230404201d008c201d00c80470808403e0118202100f8046100f80640231e04f017807c02000f805801d7c07e01f00ddf00f806c01ff807c03600fbe01f00d805ff00f806c02ff00d805c01f7c04201f00dfe02100f806e100f806c02f1c04e017007802000e80500197407a01d00ddd00e806c01be807403600dba01d00d8057d00e806c02bd00d805401b7404201d00dfa02100e806e100e806c02b1b08bc6c22b1b081ed826c0b601bbb04d80ec0373e09b00f806e7413601d00dc680b403a00f00700360120054d816c07601b,0xc910c7b0c170bb30b4f0aeb0abc0a8e0a600a320a0509d709aa097d0967095108ed08c0089208650837080a07dd07af07810753072506f706c9069b066d063f061205e405b60589052504f704c9049c046e0441041503e703ba038d032902fb02cd02a002720245021901eb01be0191017b0165014f012000f100c20093002f0000))) else (if page < 5 then (if page < 4 then (0x26407201d00d8068033011004a640b201d00d8068033011004a640b203900e8068033011004a640b203900e806c033011004b980dc06a033ec06e035019f102080c4023c4062029008c101880a4023c406202d008c101880b4023880b4052011e20310178046080c405e011c405e029008e202f01680465e12d9784765c06e01f00c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003abc07e02f007d781bc05e027af017809c01fbc07e02f015d780bc056027de02f015809ff01780ac04f2d08ede82b407a02d9601b007803001680a804800c9602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cad03680b404b5a02d0128036b407a02d012d681b405a02bda03d01680aeb405a02b012cac24f2b08bcac2075a0ab01680af681ac05a02b9501a807402e01600ac04400a9502a807402e01600ac04400a9502a80d403a01600ac04400a9502a80d403a01700ac04400aab03580bc057ac05e02d015f602f01680aee4152039014ca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520260044a015006801c00c00520240045481a4052027d20290138027480a404e02593846e4e117,0xf360ed20e6e0e0a0da60d780d4b0d1d0cef0cc10c930c650c380c0a0bdc0baf0b820b6c0b560af20a8e0a2a09fb09cc099d096f0940091208e508cf08a0083c07d80774071006ac067d064e061f05f005c20593057d05670551052204f40490042c03c803640335030702da02ab024701e3017f011b00b70088005a002c00160000) else (0x10407a035016fb01d80ac037ec07603300df6033015806fd80fc07601bfc07602b00dfe03b019806fd80f407601bf407602b00dfa03b019806ff01e80ec0373908bfc82e40f20398103c81040733805c010007203601a00a00313805c01e007203601a00a00313805c01e008003901b00a00317207901c80a7c80e4052019b903c8104073e408203900cf902080e4053e4072035014dc8104072035f204101c80d7c80e406e019f203901b80a7c8104072037f203901b80d7901b80d4033c80dc06a0299b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016b701b809c02fdc06e02700bfe037013805f7019809c02fc80dc04e0179a84b66a11df207501c80d6080f40720359a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01a80c80480149a02d00e803c01c00d4048014b501e80d402b6a07501c80d6d407a03901af501e80d4067e80d4066025b501c80d4067d4072035019ccc24b3308dccc22f33081da82cc06a033,0xe010dd30da50d770d4a0d1c0cef0cc20c940c670c3a0c0d0bf70bc80b990b350ad10a6d0a3e0a1009e109b309850957092808fa08cc089e08700842081507e80784072006bc065805f405c50597056a053d051004fa04e404b60488042403c0035c02f80294023001cc019d016e013f011100e400b500870071005b0045002f0000)) else (if page < 6 then (0x18e04f024811e7812408e007ce04f024811e8a103a203100c80540240114084004c502a811400b8a05502681166812408a005ca04d02481171814c086003c604b021800f1811c086003c6045021800e82137a084d68212fa084b682129a0847e8211da0846682111a08416020c104081068008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c0180082800c0040010407c0380180082800c0040010407803801800830410204101ce0810407a0398102080f40738204101f80e60408203f01cc101f80f40730207f02080fefc0fe03f01bff01f80dc05f7e07f02080fff810407e01fbf02080fc05ffc08203f017df810407e037fe04101f80de080fc06e02fc105e810407b7a07d01e80b6f407a02d00efd01e80b403b7a07d01e80d6f407a03500efd01e80d403b7a03d01a80b7e80f406a02df406a02d00ede81f408203dbd02080f403bf408203d00efd02080f405b0407a02d00ede810407a035fa04101e80d6080f406a01d,0xc090bda0bac0b7e0b680b040ad50aa60a780a4a0a1c09ee09c00992097c09660950093a0924090e08f808e208cc08b60886082207be075a06f60692062e05ff05d005a105720543051504e604b70489045a042c03fd03cf03a003720344031502e602b70289025a022b01fd01ce01a001730144011500e700b9008b005c002e0000) else (0x2f815c0a6017d702c815c02fae05f02c815ef81640ae017b2057029805eaa141aa84d6aa11df207502c8156a80d402e01600aa0520220052a80d403a01700aa0520220052a80d403a01700b00550220053a81740b2055a9845ea40d203901680a8053021004aa40d203901680ac053021004b881840a2011e2051024804708144092011e205102680470814409a011a204d02480478814409e011c205102780468813c092011a204f02680469e141a784d69e12da78477f81bc0be04fa701b80bc050027812808c00ea703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ecf02f813c08f7c09e04b007ef02f813c0974d0a0d3423bf40da05d026d3019806c02e014009a04a02253019805c028013409404400653019806c028013409404400653019806c02e014009a04a00653019806c02e014009a0440065d026812c01bb40ba04d025d2c2379e0cb027812e940ca035016809804b021002b2c0d604f025e5813c09a04bd604f026812ed813c09a04ba48507c81a40b2049a403200d00500248118088008c902c814409392059024811e8e103a303180cc056024011c084006,0xe520e240df50dc60d980d6a0d540d3e0d280cfa0c960c320bce0ba00b8a0b260ac20a940a660a380a0a09dc09ae09800952092408f608e008ca08b4089e0870080c07a8074406e0067c061805e905bb058d05770561053304cf046b040703a3033f031102e302cd029e023a020b01dc01ae0180016a013c00d800a9007a00640000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xc205f027807ff81840be04ffe06102f815f0817c0ae04fc205f02d813eba127ae845eb80dc03e01800ba05a02a0133740fa05d00eee81f40ba04dfa05d0268077740ba05500eee81f40ba055fa05d02a8077740ba055026dd02a813403bf40ba055026ee81840ba01ddd03e81840bbf40c205d00eee81840ba04dc205d0268077e81840ba04dc205d02a8077e81840ba055fa05d02d8137081740b604df605b025806fd816c0a601bb6053025806fd817c0b601bbe05b025806ef816c0a601bf605d02d806ee816c09601bba05b029806ef81740b601bac845eb2103ac03600c005902b0150090018d903c8164033b207902c8127c8164092019d903c81840b3e40c205900ce102c8124033e40c2059024ec81e40b2055f205902a8067640b2055024f902c8154093e40c205902aec81e40b2057f205902b8067c81640ae049f206102c815f081640ae049f205902b8157081640ae055ab853fc81dc0b2057ab03580ec05e02c015c0a4046ee057029805eb814c08e017,0xbb80b8a0b5c0b2e0b000ad20abc0aa60a420a1309e409b609870958092a08fb08cd089f08700841081307e407b60788075a072c06fe06d006a206740646061805ea05bc058e05600532050404ee04d804740445041603e803b9038b035d032f030002d202a302750247021801ea01bc018e01600132010400ee00c0005c002e0000) else (0xea06d032818f481940c6025d20650318117a81a40ca063da069032818ec6159b1854ec6133b184aec6127b18496c611bb1845ec6103f307181cc0c7d60e3035818f9c1c6067031f2838c0ca063b101c80d4066032018c084022e3039818c047c6073031810f8c0d6063011f181ac0c6043e303981ac0c7c6067031808f8c0ce063021f181cc0ce063e3035819c0c7c6065031808f8c0ca063021f181cc0ca063e303581940c7c6067032818ec2155b0853ec214db08506c2135b084bec212db08476c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800838410206102ef081840ba0598103081740b3840be059028e102f81740b3fe0df03f817f841be06102fef81fc0be04ffe05f027807f7c0fe05f02bff02f815c03fbe05f02b813ff817c0ae04ffe05f02d815f7c0fe06102fef81840be04f,0xbb40b860b580b2a0afc0ace0ab80aa20a8c0a760a600a4a0a340a1e0a0809d909aa097b094c08e808b9088a085b082c07fd07ce079f07700741071206e306b4068506560640062a061405fe05e805d205bc05a6054204de047a041603b2034e02ea02bb028c025d022f020101d201a301740146011700e900ba008c005e002f0000)) else (if page < 10 then (0xfe07103780bff81c40de04fef03881bc0cfc40de067017ff03881bc0cfc40de06b017ff03881bc0d76d081f883b40e206db603b00e006d035019009802ced03e81b405bda07d0368137e81b409a02dfa06d03280b7e81b40ca04ded03881b405bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bc40da065016ed035813405bf40da06b016f681c40da06bd606302580afd81ac0c602bf606b031812f781ac0c602bde06b031812fd81bc0d6063da06b03180af681ac0c604bf606d035818f781b40d60638103c81c40d3d207903480a7c81a4092029e903881a4053c40d2049014f481e40e2069f207103480a7c81c40d2049f206903280a7c81c40d2065f206903380a7c81c40d2067ce063023809fb819c0c6027ee067031811f7819c0c6027de067031811fb81bc0ce063d2067031809f4819c0c6047ee069033818f781a40ce063b28506c80e403a01b00d006502200932818c08a025ea0650318097a81940c6045da0650318097681940c6045,0xbc80b9a0b6c0b3d0b0f0ae10ab30a850a6f0a4009dc09ad097e0950092208f408c5089608680839080b07dd07af07810753072406f606c8069a066c063e061005e205b405860558052904fa04cc049d046f0440041203e403b60388035a032c02fe02d002a202740246021801ea01bc018e0160014a00e600b8008a005c002e0000) else (0x5d01e807c03a81c80c805401a7a81f40ea035fa07502a80d7d40f207501afa81e40ea055f207502a80d7c81d40ca035f20750328157d40fa07903afd03c81d406bf40f207502afd03c81d40cbe40ea07301af903a81cc0abf40f2075039f3031814c067ec0e6063019fb039818c0a7dc0e6063019f7039818c0a7ec0ee073031f5039818c067d40e6063029fb03a81cc0c7dc0ea073031dc42c3710a7dc429b710a0dc426b71097dc425b7108edc010007103701b00d00500185c01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187882040e206df103881b40d3e207103781a7c40e206f036c081c40de06de206f03681a6de163b7849ede103f107781c40df0207f03881bedc0ee03f01c00de06a03300badc0ee03801bc0d406602700bbbc0fe06f027ff037813c05ffc0de067017ff037819c09fbc0d604f017ff03781ac05ffc0de06b027f781c40de02fef03881bc09fc40de04f017f781fc0e206f,0xca30c3f0c100be20bb30b840b560b280afa0acb0a9d0a6f0a410a1309e509b70989095b092d08ff08d108a308750847081907eb07d507bf07a90793077d07670751073b06d70673060f05ab054704e3047f0450042103f203c3039403660350033a032402f502c6026201fe01cf01a101730145011700e900bb008c005d002f0000))) else (if page < 13 then (if page < 12 then (0xfe07b03b81befa141be03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfa0750368176040fa07502efd03d81b40bbfa07d03d81d7e81ec0ea05dfa07b03a81b6f6163bd84cef6117bd840ef40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebec0fe07d03dff03e81ec077fc0fa07b02dff03e81ec0d7fc0fa07b039de42e3790b0de429f790a0de426b79096de423b7804001e40ec07403401600717807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071f207902c80e7e40f206902cf90348164073f207903a8167c81d40b2039f207503480e7c81d40d2059f903c81dc0b3e40ee05901cf903b81a40b3e40ee07502cddc2c777081dd81ec07e03b81c80cc05601b7b81e40ee037f703c81dc0afe40ee05701bf903b819c06fee07f03c81dff81e40ee037fe07903b815ff81e40ee067f207703980dff81e40ee073ba858eea117,0xd340d060cf00c8c0c280bc40b600afc0ace0a9f0a710a420a1409e609d009ba09a4098e092a08c608970869083b080d07df07c907b3079d07870771075b074506e1067d061905b5055104ed0489045a042b03fd03ce03a003720344031502e702b9028b0275025f01fb01cc019d016f0141011200e400b60088005a002c00160000) else (0x14e08f043820e5c11e087041e3822410e083a7044821c1072e089043820f1414a085041e2825410a083a504a82141078a08d042820e9411a085041ca823410a083c504482141074a089042820e54112085041e1028812408a043021010786087041800e8c10e083001c9821c1060038b043820c00786085041800e8c10a083001c982141060038b042820c0070e085041800e020810308106020810388106020810388186040e2061020c04102079020c04102079030c081e40c20418082040f20718103c81c4083020790388186040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40830207f03881860208103f81e6040fe079020c081fc0f20618103f81e40e30207f03e81e6fe171bf8586fe14fbf8506fe137bf84d6fe11dbf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03eff03f817c07ffe07f03b817ff81ec0de05ffe07b03b80fff81ec0ee05f,0xc450c160be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1109e209b3095d092e08ff08d008a108720843081407e507b607860756072606f706c7069706680638060905da05ab057c054d051e04ef04c0049104620432040303d403a503760360034a0334031e030802f202dc0278021401b0014c00e800b9008a005c002e0000)) else (if page < 14 then (0x16809c04c025412408400a6a02701300950490210029a80b404e025412408400a6a82d412a015d505a827412baa09904a8056d413209500aea82d4132095d504e826412b6a09d04c82566c126083009e9826c126083b304d824c10736097049820e6c12a093041e802c01400910470230111a20b1048804744142091008d88284122011d1048822402362091044804684122089008e8824411a011b104882340234209104680464411a089008e8824411e011b1048823c0234209104780464411e089008c8823c11a011ce057027811e08a043003b3c15e091047e7827c12208faf04f824411f9e091047821ebc12208f043cf824411e087cc056027011a08a04200333415a091046e6827412208dad04e824411b9a0910468216b412208d042ce824411a0859b045820c0179609b045820eac13608b041cd823c1160839b046822c107920a9048822724132091044d48264122089c9048822410b52091044821664122089042e48244112087a9048822410f32091044821f1814c096047022010e006c7053821c1078e097043820e9c12e087041e3823c10e083,0xcd10c7b0c250bcf0ba00b710b420b130ae40ab50a860a570a2809f909ca099b0945091608e708b80889085a082b07fc07cd079e076f0740071106e206b30684062e05ff05d005a105720543051404be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000) else (0xde05f028013e096047007b7c17e09f04def827c13608fbf04f826c11fbe09f04d825efc13e09b04bcf826c12e08fdf050827c1377e0a104f826e8413e09b04bee02f014009d04a0230039ba0bd04e826f7413a09b046de827413608ddd04e826c12b7a09d04d825674136095046ee828413a09bbd05082741374209d04d82576817409e04e026c12408adb05d826c037b609b045806eec13608b00ded826c12601bbb04d824c037b609f04d806eec13e09b00dcf826c11601b9f04d824c037b609d04d806eec13a09b00dce826c11601b9d04d824c0373e09d04d806f601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018b904c8254033b20a104c8256e414209904adc82841320979904b82540337209904b8257dc1ae0b704bdc82dc132097d604f026012e092043005b5816c09e04b824810c016d705b825c02fae097043805edc12e08700beb82dc13e097d704c825c02f6e09904b805f5c16e09904bcc825c10e017d704f826412fea0d505a8257641aa09904adc82d4132095,0xd940d3e0d0f0ce00cb10c820c530c240bf50bc60b970b410b120ae30ab40a850a560a2709f809c9099a0944091508e608b708880859082a07fb07cc079d076e073f071006e106b2065c060605b0055a050404ae0458042903fa03cb039c036d033e030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x3b817c0b005782a814c02eee05802bc1540a604700bbb817c0b0057829811c02efd07682f415be20ed05882b7b01780b005682a814808cbc05802b41540a404600b3b01780b005682a814802cec05802b41540a404600b3b01780ad055029011802cec05e02c015a0a404600b3b415a08d016f682f415a02ded05e82b411bda0ad05280b6b414a08d016f682b414a08dbd056829405b7a0ad0528236c415a0a5016f682b41560a5ad055829411b7a0ad0558297a81740ae055828811402aeb05782ac057d60ad05580aeec15a0ab015d782b415602be805c02c01520a60520222e01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02a414c0a404400a3a01700b00548298110028e905c82c4153d20b90548296dc14e087013d7829c10e027a9053821c04f6e0a9053809edc1520a7043d782a414e027b705782a414fd20e50548296e416a0a9052f202d01500a50510210049c80b405602941440840127282d415a0a5e505a82a414bca0ad0548296d415a0a9052f182cc146083e3055828c107c60a7051820f8c14a0a3041f08304142091e10508264123820a104c82478414209d048e0828413a091a104e8264123c20a104f82470414209f048d0827c132091,0xe7e0e280dd20d7c0d4d0d1e0cc80c720c1c0bc60b700b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508e6089008610832080307d4077e072806d2067c062605d005a105720543051404e504b604870458042903fa03cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf905c82dc153720b70548267041720b704ce082e416e0a9b905b82d4133720b705a82a7041720b705aff83dc17e0b7c105f82e416f7c0b805b82c814c09601b7b02f81700b7059029806dec0b805b82c814c09601b7b02f81700b7053025806dec0be05b82c814c09601b7b82fc16e037f705f82dc1677e0b905b80dfdc17e0b905bdf82e416e097f705c82dc167fa0f505e82d70417a0b905ade02e016a0b20520250069e80bc05c02d41640a401a7a02f01700b50590250069e80b805a82c814809401a7a02f016a0b20520250069ea0b504a80d7d416a0a501ada829412a035f505a829412b7a0b504a80d6f416a0a501ade82d414a095f505c82d406b720b504a80d6e416a0a501ade82e416a035f505e82e416b7a0b905a8256d416609501ada82cc14a035f505a82cc14b6a0b30528256f416a0b3052dc82d4166035f205d02d81680b3051024bcc16e0b3019dd82dc166033f305b82d4167760b705a82cfc41820b1048f882c4152091c105882a4123e20b10568247041620ad048d882b4152091f105882bc123820b10578246c415e0a9048d882bc15a091ff07782fc15f820bf05882bef81600af055029811c02e,0xd940d650d360d070cd80ca90c7a0c4b0c1c0bed0b970b410aeb0a950a3f0a1009e109b209830954092508f608c70871081b07c5076f071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c0346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000)) else (if page < 18 then (0x5f82ec16e0afff06082fc07ffe0c105f827f0417e0af01fff830417e0afc105f82bc13f820bf05b80fffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7fc06002f41740b404e00f3f01800bd05d02b013803cfd05e82d407b7a0b504e80f7f417a0b504ede82d415a03dfd05e82d415b7a0b50568277f41820bd04ee082f415a03dfd06082f415b820bd05682770417a0b501efe830417a0b5c105e82d415bfa0bd05d82b7f417a0bb05ade82ec16a0adc105e82ec15b820bd05d82d7e817c0bc05d82c815403afb05d82ac137f60bb059826eec1660ab04dfd82fc17609bbf05d82ac1377e0bb059826fec17a0bb04dde82ec15609bbd05d82cc1377e0bd05d826fe01800b905b02d0150038f806002e416c0a804c00e2e415209901cfc82e4152099c105c8264073f20c105c8267041720a901cfc83041720a9c105c82a4133720b504c80e7e41720b504cdc82d4152039f905c82d4153720b50548267e41820b905ae082e416a099c105c82d4153720b704c80e7e41720b704cdc82dc152039,0xc830c540c250bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009ca09740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605d005a105720543051404e504b604870458042903fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x36c19e0cb025ed833419604beb06d8334197d00d8068032418c0c40447403601a00c90630310091b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d806803241880880247483641a20c9e906c832418bd20d9064831fa41a20c9063f4832418e0c5d9064831c18bb20d7064831f981ac0ce064031c184046e6067032018e0c2043011b5c19e0c7023e4831c10e047e7064831c10fae0c9063811f5c1920c7043e7832418e087d7067832418fb20d50648317901a80c80628308108044e406a033018a0c20420113541920c5022f283541920c5cd064831408baa0cd06483178c186083021f1834c186083e3065830c107c60c7061820f8c18a0c3041c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e014004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b9020e082e4142041c105e82e40830106082f41730106082fc083820bf05c8106020c105f82f70417e0bd05cc041fe0c105fff030017e0ba05b027807dfc0c005f82e815c09e01f7f02fc1740b6057027807d7e0b704f80fffc17e0b704fdf82dc15e03fff05f82dc15f7e0b7057827ffc17e0bb057ff82fc1760b7,0xefe0ecf0ea00e710e1b0dc50d6f0d190cc30c6d0c170be80bb90b8a0b5b0b2c0afd0ace0a780a2209f309c4099509660937090808d908aa085407fe07cf07a007710742071306e406b506860657060005aa055304fc04a5044e03f703c7039803690339030902da02aa027b024b01f5019f0149011a00eb00bc008d005e002f0000))) else (if page < 21 then (if page < 20 then (0x6f835c18e097f706f835c18fae0d3063825fdc1ae0d3063ef835c1a6097df06b834c18fb20d704b815fdc1b20d702bec835c18e057f706c835c18ffa0f506e8357d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054d506282540abea0d50628257741aa09502aee835418a095f506e835418baa0d30628257d41aa0d3062ee83541a6095dd06a834c18be40da06b034c1840920296d83541a6053f306d83541a7ae0d5069814f6c1ae0d5069f883841a2091f10688324123c20d10648247c41a20cd048f0834419a091d10668324123e20d10678247841a20cf048e8833c192091d10678334123fe0ef06f833fb81bc0d0067832818c08eee06f034019e0ca063013bb81bc0d0067832811c04eee06f034019e0c6047013bbc1be0cf047ef833c18e08fef06f833c18fbe0cf065831ff41da0dd066f603701a00cd0650310119d80dc06803341940c40266e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099ba0cd0628237b41ba0cd062e6832c18a08dea06d03381980cb061022ba819c0cc065830811404aea06d03301960c2045012ba81b40ce065830811404a,0xef30ec40e950e660e370e080dd90daa0d7b0d4c0d1d0cee0c980c420bec0b960b400b110ae20ab30a840a550a2609f709c809990943091408e508b608870858082907fa07cb079c076d073e070f06e006b10682062c05d60580052a04fb04cc049d046e043f03e90393033d02e70291023b01e501b601870158010200ac00560000) else (0xfc06e83681a80cc04e0173f41ba0cd02eee835413a05dfd06e83540bbba0d50668277f41ba0d5066fe83841ba05de106e83340bbc20dd0668277f41c20dd066f083741aa05de106e835413bfa0e106e8357841ba0d5066ee836c1aa05dfd06e836c1abba0db06a8337841ba0db02ef083741b60d5fa06f03701b60d2065016bec1b60cb04dfd836c1a609bdb069832c137f60df06d826f7c1b60cb04def836c1a609bfb06e836c137ba0db065826f741b60d304def83741b609bf807003641ac0d40640163e41b209902cec8324132059f906c83240b3f20d90648267841b209902cfc83841b2099e106c83240b3c20d90648267e41c20d9064ec8354132059f906c8354133b20d50648167641aa0c904cfc83641aa0c9e106c8354133c20d906a8327e41b20d704cec835c192059d906b8324133c20d906b8267641ae0d504cfc83641ae0d5d906b8354193fe0f706f835fd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056d7063825c0afee0d7063825f7c1ae09702bef835c18e057,0xcf80ca20c730c440c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009e109b20983095408fe08cf08a008710842081307e407b507860757072806d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a021401be0168011200bc008d005e002f0000)) else (if page < 22 then (0x74839c1c60c7f7074839c1c7de0e9073838fd01d80e80728310148064e5071831414bea0e50718297d41ca0e3062f683941c60a5ed072838c18bea0ed072838fa41ca0e3052f483941c60c5f507483941c7da0e9072838fc81d40e6072038c1840a2f3071828c0c7e60e3061818fac1c60a3031f5838c186063f3075838c0c7ce0e3051818f9c1c60c3031f9839c1c6063eb073838c0c7ca0e3051818f941c60c3031f983941c6063eb072838c0c7ce0e5071818e000e106f03701b00d00504001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020e106e8286020e106f8186020e106f8376020ff070837ff81c00df06d033813c05efe070037c1ac0ce04f017bf81be0da06b033813c05eff06f833c13ffe0df06b817ffc1be0d704fef835c19e05fdf06b833c13ffe0df06b833ffc1be0db067ef836c1ae05fff06f836c1afbe0db06b833ffc1c20df02fff83841be09fe106f833c0bffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833f841be0db067f0837c1b60d78083f41c20dd,0xd9f0d700d410d120cbc0c8d0c5e0c2f0c000bd10ba20b730b440b150ae60a900a610a320a0309d409a509760947091808e908ba088b085c082d07fe07a7075006fa06a3064c05f5059e056e053e050e04de0488043203dc03ad037e034f032002f102c2029302640235020601d701a80179014a011b00ec00bd008e005f00300000) else (0x3f81e00ef075039819c0aefe07803bc1d40e606701bbf81e00ef075039815c06ef007783a81cc0ce05701bbf81de0ea073033815c06eff07782bc0dffe0ef06781bfc41de0af037f883bc19e06ff1077833c15ffe0f107781bffc1e20ef057ff83c41de0cfff07883bc1cffe0f107783ae020fd07883b7c01da0ea072033015806cfc07683a81c80cc05601b3b419a0ad036fe83b415a06dfd07683340dbfa0ed06682b7c41da0ad036f883b419a0adfd07883b40dbfa0f107682b7f41e20ed066fe83c41da0e5fd07683ac15bfa0f107683afac1c60cb055fd83ac1c60abfb075838c197de0eb07182afbc1d60e3065fd83bc1d60e3ed075838c157da0eb071832fec1da0eb071f783b41d60e3f807803a41cc0e406401a3e01e00e90730390150068f007483981c80c805401a3e01d20e60720320150068e906482a40d3f20e905481a7e41d20c9054f883a4152069f107483240d3e20e906482a7e41e20e9034fc83c41d20a9f907883a4193d20e506482a7c41d20e5064f4839c1920a9f1074839c153ce0e3063829fdc1ce0e3053fb839c1c60c7ef073838c14fde0e7071831fdc1de0e7071f4839c1c60a7,0xd6e0d180cc20c6c0c160bc00b910b620b330b040ad50aa60a770a480a1909ea09ba0964090e08df08b008810852082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404ae0458040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x3fc1fa0fb075ff83f41f60f38003e41ec0f407403600f10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907482e40f3f20e906c81e6020f905c81e6020f907481e6020f90748367e41ee0e906cc041f20f703cff03e01ee0f207303580edfc0f807b83c81cc0b603b7b835c16e077ff07b82dc0effe0f706b81dffc1ee0d705bfb83cc1ae0b7ff07b83cc16ff20f706b82dffc1f20f705bfe03e01ea0f207203500e9f80f807a83c81c80b403a7c03d41e40e406a02d00e9ea0d505a81d7f41ea0b503afe83d41aa075fd07a835416bf20f505a81d7e41ea0d505afe83e41ea0b5fd07c83d41abfa0f507982d7f41f60f5079f9838c1a60b3fb079838c167f60f3071834fdc1e60e3059fb83cc1c60d3fb07b83cc1c7ea0f307182cfd41e60e3069fd83d41e60e3f707a83cc1c70007883b81d80e806802c2000f107703b01d00d00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec07403401600708083c4162071f107482c40e30107883a40e30107883b40e3e20ed07481c6020f107683a6020f107781c7c41de0e9038c041e20ef074c041e20ef076f883bc1da0e98083fc1e20ef,0xe1e0def0dc00d690d120cbb0c640c350c060bd60ba60b760b470b170ac10a6b0a3c0a0d09de09af09800951092208f3089d084707f107c2079307640735070606d706a80679064a061b05ec05bd058e055f0530050104d204a30474044503ee0397034102ea0293023c020c01dd01ad017d014e011e00ee00bf008f005f00300000) else (0x6dc06db501a6cc165af0576bc05dad0566ac155a905469c14da50526641319900c65c12d9700b6541299500a4001fe0fe07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b03541a80d306903301960ca4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83541a80d306903301960ca4041fc0f807803801800808083f01f00f007003001010107083041030107883041030107883841830107c83c41c30107e83041030107e83841830107e83c41030107e83c41830107e83c41c30107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1de0df05fff83dc1de0bfff07d837c17ffe0fb07782fe000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0fb07682f7f41f60ed06efe83ec1ea0dd8083fc1fa0fbfe07e03ec1e40ea06d02ebfc1f60bb03dff83ec1b607bfd07d83ac1b7fa0fb07982effc1fa0fb05dff83f41f60db,0x11cb11b5119f11891173115d11471131111b110510ef10d910c310ad10971081106b0e730c7b0a830a2c09d509a509750945091508e508b508850855082507f507c5079507650735070506d506a5064e05f705a0054904f204c304940465043603df0388033102da0284022d01fe01cf01a00170011a00eb00bc008d005e002f0000)) else (if page < 26 then (0x1f20f106481e40e2049f106683240e204d024fc830416607902080cfc41c20ad038818405be20df05681c40be02df106e82b40e205d016fd833c15a07b02780b6020b3056820406602df105982b40e2033016ef82cc15a05f01980b7741660ad02e80cc05bb20b3056816406602dc105982b4082033016f8830415607102080afbc1820ab0378104057d20c105581a408202bd706082ac0ae041015e7830415604f02080af1c1820ab0238104057f20b505581e406a02bc105a82ac082035015ee82cc15605d01980af041660ab02080cc057f20b504c81e406a019af056825405e02d00ac02080ff83fbfa0fcfd83ebf20f8fb83dbee076fa83d3ea074f881c3de0eef781bbda0ecf681b3d2068f08183be0deef817bba0dcee8173b20d8eb815baa054e9834ba6052e7833b9a0cce5832b920c8e481238e0c6e3811b8a0c4e28113820c0df80fb7a03cdc80e36e0b6,0xa7d0a3409eb09a20959091008c7087e083407eb07a20759071006c7067e063505ec05a3055a051104c8047f043603ed03a4035b0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x60028c0816c0a301b5a028c0695c0a301756028c059500a30147f02600fc018fc04c01f0031f009803c0063c013007000c7002600c0018d604c0158031a809802a00633813004e00c660260098018c804c01200318609800c600260080018b604c00d80316809801a0062b813002e00c560260058018a804c00a00314609800c7c024c0f1e009303870024c0c1a809302a64024c091800930205b024c06d6809301a57024c05d5809301654024c05146093a3009cc024c031fc08b03f7c022c0f1e008b03870022c0c1ac08b02b6a022c0a99c08b02764022c0918008b0205b022c06d6808b01a57022c05d5808b01654022c0514608ba3005cc022c031ee0f106781dc0e204ff5078833c0ea071027fd838419e07b030813fc41c20cf038818409fee0f106681dc0e204df507883340ea071026f883bc19a0710378137c41b20cd038816409be20e106581c40c204b,0xa7b0a590a370a1509f309d109af09800951092208f308c4089508660837080807d907b707880759072a06fb06cc069d067b06590637061505f305d105af058d056b05490527050504f004db04b90497047504530431040f03ed03cb03a9038703650343032102ff02dd02c802b30291024801ff01b6016d012400db009200490000))) else (if page < 29 then (if page < 28 then (0x1a80b602a00db3816c04e01b6402d8090036c305b00db0016c04001b7f02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a0120069860b401a6002d0080034b605a00d8069f00ae03c00bb5015c0540176702b809c02ec8057012005d860ae0176002b808002eb405700d005dfc0ac03f00b3e01580780167802b00e002ce00560180059a80ac02a00b3201580480166182b0059800ac02000b2d81580360165a02b006802cae05600b8059fc0a803f00a3f015007c0147c02a00f0028f005401c0051c00a803000a3581500560146a02a00a8028ce0540138051980a802600a3201500480146182a0051800a802000a2d81500360145a02a0068028ae05400b8051580a801600a3f814607efc05181f3e0146078f005181c380146060d6051815b50146054ce051813b3014604cc805181230c14746043,0xac90a9a0a6b0a3c0a1a09eb09bc098d095e092f090008d108a208730844081507f307c4079507660737070806d906b706880659062a05fb05cc059d056e053f051d04ee04bf049004610432040303d403a503760347031802e902ba028b0269023a020b01dc01ad017e015c013a011800f600d400b20090006e004c002a00150000) else (0x322110c400a00106242ffc405fb7f0baefc174dd42d510add02d5850128014b5057e20f83811c00eaf841b060230019fc0f803f01e3f01f007c03c7f03c00fc070fc07801f00e1f00f003c01c3f81c007e0307e03800f8060f807001e00c1e00e00380183f81ac07e02b7c03580f0056f806a01e00a9e00d40380153801a806002a6b03500ac054f806701e009da80ce02a013bc01980700267003300c004cfe06401f8091f80c803e0123e01900780247803200e0048e00640180091ac0c802b012350190054024660320098048f806181e3c0186070e0061818358186056d406181533018604cc80618123f818007e0207e03000f8040f806001e0081e00c00380103801800600206b03000ac040d406001500819c0c002701033018004c020640300090040c30600103f816c07e01b7e02d80f8036f805b01e006de00b603800db8016c06001b6b02d80ac036,0xa6e0a570a330a1c0a0509ee09d709b3099c097809540930091908f508c6089708680839080a07db07ac077d074e071f06f006c1069206630634060505d605a705780549051a04eb04bc048d045e042f040003de03bc039a037803560334031202e302b402850256022701f801c9019a016b013c011a00eb00bc008d005e002f0000)) else (if page < 30 then (0x4bc0de02f46022589763011362f112e2e11262610dc4b313087312886a2598944378904359601b0058870423129c36210894e1b108e1a107c4a70d08432903480a508881a25184040b128c1e2048946500680142060fe6050fde040fd7f81f1891ff61f0891ff61f1fe83e191818c046f8879a245f80796245f8079b220310089e60ee7ca1dbf703a311ef703a5ed874223d8f017803ce90723d10e3fa01c6f2037b119f1c379119f18377119c640b20196f4365118ef0363118ef0365dd86c22318c0160030d906a3b10d3f601a6ea033b113e9c339113e98337113c4c0a6013674327ce064b9b0c8f26188888726189e48311,0x79b07770752073a0722070a06e506cd06a8069006780654062f060a05f205cd05b50591056c0547052204fe04e604ce04b60492046e04570440041c03f803d403bd03990382036b03470330030c02e802d102ba02a3027f025b0237021301ef01cb01b40190016c0155013e0127010300df00bb0097008000690052002e00170000) else (0x1ea7d41e4c4ffea0f2be50efe27df28781f0076b13cf803b6f6c3ab89cfb61d67ac1d0c4e3d60e8bd10e5e26be88731e6071b133d15a284ff140d14280d0010004050027589ee8013b67f13a44f73f89d73d03e80f53b09ae2779d84d99d44d79d04d59b04c313acd8262cd626089d66b130e6a13067407a01d26212bc4df31096330895a26f9844af9804ad9b81dc06e96049b136cb024ecae24dcac24cc9c24389a64e12264d121e4c12164411d64311ce4211c63a117c4bf1d08c31c88ba25f8e445f8e045d,0x635062a060505ed05c805b0058b0573054e0536051104f904d404bc0497048c0467044f042b040603ee03c903b1038d036803500338032002fb02e302be02a6028e026a0245022d020801f001d801b4018f0177015f01470122010a00f200da00c200aa0092006d0055003000180000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1975 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6647 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6647 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6647 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6647 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6647 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6647 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6647 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6647 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6647 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6647 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6647 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6647 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6647 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6647 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6647 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6647 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6647 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6647 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6647 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6647 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6647 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6647 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6647 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6647 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6647 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6647 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6647 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6647 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6647 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6647 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 55, refAt (1920+i.val)<6647 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1975) : refAt i<6647 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<6647, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1975) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6647, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1975
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6df000641b6e001e06dd000641b66001e06db000641b5e001e06d9000641b56001e06d7000641b4e001e06d5000641b46001e06d3000641b3e001e06d1000641b36001e06cf000641b2e001e06cd000641b26001e06cb000641b1e001e06c9000641b16001e06c7000641b0e001e06c5000641afe001e06c3000641af60d7e000e835dc1af4001d06b9835d8003a0d6f06b9000741ad60d6e000e8358c1ad4001d06af83588003a0d5b06af000741aae0d5a000e8354c1aac001d06a783548003a0d4b06a7000741a8e000606a5000341a86000606a3000341a7e000606a1000341a760006069f000341a6e0006069d000341a660d36000e834bc1a64001d0695834b8003a0d270695000741a460d26000e8347c1a44001d068d83478003a0d17068d000741a1e0d16000e8342c1a1c0005068383428000a0d0306830001419fe0d020002833ec19fc0005067b833e8000a0cf3067b0001419de0cf20002833ac19dc00050673833a8000a0ce306730001419be0ce200028336c19bc0005066b83368000a0cd3066b00014199e0cd200028332c199c0005066383328000a0cc306630001400060006066100004197e0006065f0000419760006065d00004196e0006065b0000419660006065900004195e000606570000419560006065500004194e00060653000041946000606510000415860ac2000882afc157c0011055d82ae800220ab7055b0004415660ab2000882abc155c0011055582aa800220aa705530004415460aa2000882a7c153c001104cd826680022099704cb000441326099200088263c131c001104c5826280022098704c300044130609820008825fc12fc001104bd825e80022097704bb00044128609420008824fc127c0011049d824e800220937049b00044126609320008824bc125c00110495824a8002209270493000441246092200088247c123c00110489824480022090f0487000441216090a00088241c120c0011048182408002208ff047f0004411f608fa0008823dc11ec00110479823c8002208ef047700044118e001204630005411860012046100054117e0012045f0005411760012045d00054116e08b60008822cc002408b2000a822bc002408ae000a822ac002408aa000a8229c002408a6000a8228c002408a2000a8227c0024089e000a8226c0024089a000a8225c00240896000a8224c00240892000a8223c0024088e000a8222c0024088a000a8221c00240886000a8220c00240882000a821fc0024087e000a81e4c0f24000903c781e380012078b03c5000240f0e0786000481e0c0f04000903bf81df80012077b03bd000240eee0776000481dcc0ee4000903b781db8001206bf035f000640d7606ba000c81adc0d6c0019035981ac8003206af0357000640d5606aa000c81a9c0d4c0019035181a880032069f034f000640d36069a000c8176c002405da00008175c002405d600008174c002405d200008173c002405ce0000813ec09f40009027b813d8001204f302790002409de04ee0004813ac09d40009027381398001204e302710002409be04de00048136c09b40009026b81358001203e701f30006407c603e2000c80f7c07bc001901ed80f68003203d701eb0006407a603d2000c80f3c079c001901e580f28003203c701e300064078603c2000c80a9c000402a6000880a8c000402a2000880a7c0004029e000880a6c0004029a000880a5c052c0019014980a480032028f0147000640516028a000c80a1c050c0019014180a080032027f013f0006404f6027a000c809dc04ec00190137809b80012026b01350002404ce026600048098c04c40009012f809780012025b012d0002404ae025600048094c04a4000901278093800120247012300024048602420004808fc047c0009011d808e800120237011b00024046602320004808bc045c00090115808a800120227011300024042e000a010b000340426000a010900034041e000a0107000340416000a010500034040e020600048080c001402020006807fc001401fe0006807ec001401fa0006807dc001401f60006807cc001401f20006807bc001401ee0006807ac001401ea00068079c001401e600068078c001401e200068077c001401de00068076c001401da00068075c001401d600068074c001401d200068073c001401ce0006805ac0014016a00008059c0014016600008058c0014016200008057c0014015e00008056c0034015a000e8055c00340156000e8054c00340152000e8053c029c001900a5800680294001d00a380068028c001d00a1800680284001d009f80068027c001d009d800680274001d009b80068026c001d0099800680264001d009780068025c001d0095800680254001d009380068024c001d0091800680244001d008f80068023c001d008d800680234001d008b80068022c001d0089800680224001d008780068021c001d0085804280032010700830006402060102000c803fc01fc0019007d803e8003200f7007b0006401e6001a00790007401de00ee000c803ac01d40019007380398003200e300710006401be00de000c8036c01b40019006b8000801ac000900698000801a40009006780008019c000900658000801940009006380068018c001d006180308003200bf005f00064017600ba000c802dc016c00190059802c8003200af005700064015600aa000c8029c014c00190051802880032009f004f000040136009a00008025c012c00010049802480002008f0047000040116008a00008021c010c00010041802080002007f003f0000400ee00760000801cc00e400010037801b80002006b00350000400ce006600008018c00c40001002f801780002005b002d0000400ae005600008014c0004005200028013c0004004e00028012c0004004a00028011c008c000100218000800840005001f80008007c0005001d8000800740005001b80008006c000500198000800640005001780008005c000500158000800540005001380008004c000500118000800440005) (ReplayFast.packedGroup 6 0x78d03e2835d21f730d7703c881e3411a20fb785a681fc205470d7703c881e340546028303f882d341b290fb586bb81e440f1a093307d9c1b340fe50fb180f7809fc02aa02cd07d7c0b7403150fad815481e440f1e02a701528365c1af20fab85b481ffa074b0d510070c0e9401c10fa983c781e341aea089903e140936049a024b06a8827ce1aea080f012d427c61afa079303c7827c413e6086882c5c365c1afa0d93000482b2c0f26078f06c683e9c0b160be5043440cd612b206d7036180cd415470aa304d343e9e1aa20d39032f836340e3700cd038d43e960f26078d047080a2404fe0d9507d1c2efc10a10fa1825881b540f1e078d0256812bc0f7d04b183c781e341f420d93059281f0c0f8e04b1034c836121f43078f03c6812b4095e07c2810bc1e440f1a02830142809fc1b2a0d7705ac81fc20173079303c68085c109600b9037c8362a11c308e101478365203ab079103c78075410010b7d856882b2c0f22078f06cb80aac05620f7f06bc82df40d7a080087cfc1b540d960f9d83c881e3409b204db07cdc1fbc1aed0f99836a81b2c0f22078d014480a3c1f2f07f306bb40f3e1b1e03cf017ec0524084102fb86c0834dc1a2a0029017d80bf41f160f9582328008a1f270d7503c781e3410220f91858c81f0a04cf026707c78092404960d7f04098096a1f1f079303c7835f417aa0f8d8385821a204b7078f03c683e341ae9025783c781e3404ae025b06bf835d410260f8d834a81f121f170d81001483e260ba20f888311c188c1b020029054482a340c16060d02c283e260ba6045a87c3c0fec1f0b058b030543e0e1a720d17052d83e0614d2075085e8c36541b26079303c68214410a6056f038282f421eff079103c780aac056204ab83ff835e204b3078f03c6809641ae902cb831981e3c0f1a04ab0256812bc1b0a0d75034c809660f8207bf005581e5c1012080f06bc835dc1afe02890155809640595089f812983de20b6b0d93044f822240b6a0f7d82b6835ea1ef70d51050c8364c0e5e072d038581bc41afa0d7b012583de60ada05b487bbc225c0f8d0f7580a480e9c0845042b86c7836240856042501cc80e8c074e03a900468362c1b0a0d51019b824fc1362069707b9c254c12e90f7186c883dc40a760f65026b8361a1ee30d9103c781e34095604ad0257836141aea069903e0802ac1edf0809029a83da609b20d7687b2c36440f22078d029d814cc09b204db005583d861aee0f5d835781fba1eb308b9045b80e8c074e03a907118357c13620f55834b825d20f5700ab00f3807c403e60dd306d18383411da07ab043c81fec1e9b06c5049443d1e0a96054d02158108c07a603d90046804fc06720621018dc182c0c26027702e981754062f0103018d80c5a1e7b0e2d045d822dc0a66053502558135c09b204db0711838961c4a0dc104d8826560d5e0994879ac3d541e530f59078ec3d741e2b0f610787c3d941e0f0f6d07b443bce1de60efb877d82ede1e0e0bb5878783c5417670f1d05d8c3ca4175f0f3505d6c3cf417570f4705d4c3d441e99000b85db8002a174f0bb5000542e961766000a85a1c2ec400150b4185d78002a167f0bad000542cf61756000a859dc2ea400150b3985d38002a166f0ba5000542cd61686000a8599c2d0400150b31859f8002a161b0b3d000542c2e1676000a8584c2ce400150b07859b8002a160b0b35000542c0e1666000a8580c2cc400150aff85868002a15fb0b0b000542bee1612000a857bc2c1c00150af585828002a15e70b03000542bc61602000a8577c2bfc00150aed857e8002a15d70afb000542ba615ee000a8573c2bd400150ae585798002a15c70af1000542b8615de000a856fc2bb400150add85758002a15b70ae9000542b6615ce000a856bc2b9400150ad585718002a0013000b05708002215a7000b056f8002215a3000b056e80022159f000b056d80022159b000b056c800221597000b056b800221593000b056a80022158f000b05698002214af000b05688002214ab000b05678002214a7000b05668002214a3000b056580022149f000b056480022149b000b056380022000f0a5700034292e14aa00068524c294c000d0a4785288001a148b0a4f00034270e149a000684e0c292c000d09bf85248001a137b0a470003426ee148a00068007c270c001d09b984e08003a136f09bf0007426d6137a000e84d9c26ec001d09b184dc8003a127b09b70007424ee136a000e849cc26cc001d093784d88003a0007000b049e8000a126b000b049d8000a1177000b049c8000a1173000b049b8000a116f000b049a8000a116b08bb0003422ce117200068458c22dc000d08af845a8001a115b08b30003422ae116200068454c22bc000d081984568001a102f08ab000342056115200068409c2064001d0811840b8003a101f08150007420361026000e8405c2044001d080984078003a100f080d000741e661016000e83cbc2024001d079584038003a0f27000303cc8002a0f23000303cb8002a0f1f000303ca8002a0f1b000303c98002a0f170791000741e260f1e000e83c3c1e34001d078583c58003a0f070789000741e060f0e000e83bec1e14001d077b83c18003a0ef30781000741dde0efa000683bac1dec000d077383bc8001a0ee30777000341dbe0eea000683b6c1dcc000d076983b88001a0ecf076f000341d960eda000683b1c1da4000d076183b38001a0ebf0765000341d760ec6000683adc1d84000d075983af8001a0eaf075d000341d560eb6000683a9c1d64000d075183ab8001a000b000703aa800120e9f000703a9800120e9b000703a8800120e97000703a7800120e93000703a6800120e8f000703a5800120e8b000703a4800120e87000703a3800120e83000703a2800120e7f000703a1800120e7b000703a0800120e770007039f800120dd70007039e800120dd30007039d800120dcf000703758000a0dcb000703748000a0dc7000703738000a0dc3000703728000a0dbf000703718000a0dbb06e1000740036001e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8b069c8195c1af60fc7805e81bea1f8b072f06a843da6119608c907b4836521857079103c6835dc11a207ef026d8365215530d39068b830ac18620a9d055483f0e1152075087e0c36040052058702c88116a1f7f079103c7820041af10fbd80f782d9c16d60b6906c4835e4010a016700eb8063405c2009b0167412de095a04b705cc43eee0f1e) (ReplayFast.packedGroup 0 0xfcb851f836121f93))))
def a0 : List (Nat × Nat) := [(0,0x186087), (1,0x186043), (2,0x1b60bb), (3,0x3ec1b60cb), (4,0x1e60a3), (5,0x3cc1a60b3), (6,0x1a20b1), (7,0x3c41c20d1), (8,0xe005), (9,0x16005), (10,0x26005), (11,0x46005), (12,0x86005), (13,0x16007), (14,0x26007), (15,0x46007), (16,0x86007), (17,0x408084022009002800c004), (18,0x10a005), (19,0x10e007), (20,0x146023), (21,0x54012005), (22,0x94012005), (23,0x114012005), (24,0x5401a005), (25,0x9401a005), (26,0x11401a005), (27,0x9402a005), (28,0x11402a005), (29,0x11404a005), (31,0x5c012007), (32,0x9c012007), (33,0x11c012007), (34,0x5c01e007), (35,0x9c01e007), (36,0x11c01e007), (37,0x9c02e007), (38,0x11c02e007), (39,0x11c04e007), (40,0x64012007), (41,0xa4012007), (42,0x124012007), (43,0x64012005), (44,0xa4012005), (45,0x124012005), (46,0xa4032009), (47,0x124032009), (48,0x124052009), (49,0x112009), (50,0x1a00b), (51,0x1e00b), (52,0x5600b), (53,0x9600b), (54,0x7401a005), (55,0xb401a005), (56,0x13401a005), (57,0xb403a00d), (58,0x13403a00d), (59,0x13405a00d), (60,0x11a00d), (61,0x7c01e007), (62,0xbc01e007), (63,0x13c01e007), (64,0xbc03e00f), (65,0x13c03e00f), (66,0x13c05e00f), (67,0x11e00f), (68,0x1e00d), (69,0x1e009), (70,0x4200f), (71,0x6200f), (72,0xa200f), (73,0x1a009), (74,0x4200d), (75,0x6200d), (76,0xa200d), (77,0x42009), (78,0x62009), (79,0xa2009), (80,0x62021), (81,0xa2021), (82,0xa2031), (83,0x4400a00300100038018008), (84,0x142021), (85,0x162031), (86,0x1a2051), (87,0x2a013), (88,0x2e013), (89,0x66013), (90,0xa6013), (92,0x3d01780b505180f4032015), (112,0x11804c0184092038010006402c008), (115,0x3e01d), (116,0x3a013), (117,0x3a00b), (118,0x7601d), (119,0xb601d), (120,0x3e013), (121,0x3e00b), (122,0x7601f), (123,0xb601f), (124,0x76013), (125,0xb6013), (126,0x7600b), (127,0xb600b), (128,0xb603b), (129,0x4680b403a00f007002400a), (130,0x13a01d), (131,0x13e01f), (132,0x17603b), (133,0x1b605b), (137,0x8403a015), (138,0xf404201d), (139,0x17404201d), (140,0x7402a00d), (141,0xf403a015), (142,0x17403a015), (143,0xf403a00d), (144,0x17403a00d), (145,0x17407a01d), (147,0x8403e017), (148,0xfc04201f), (149,0x17c04201f), (150,0x7c02e00f), (151,0xfc03e017), (152,0x17c03e017), (153,0xfc03e00f), (154,0x17c03e00f), (155,0x17c07e01f), (157,0x8403e019), (158,0x10404201f), (159,0x18404201f), (160,0x8403a019), (161,0x10404201d), (162,0x18404201d), (163,0x104042019), (164,0x184042019), (165,0x184082021), (166,0x4a023), (167,0x4e023), (168,0x56023), (169,0x66023), (234,0x2f81600af051823807e00f), (240,0xc405e02d), (241,0xc405e029), (242,0x10406202f), (243,0x1c406202f), (244,0xc405a029), (245,0x10406202d), (246,0x1c406202d), (247,0x104062029), (248,0x1c4062029), (249,0x1c4082031), (267,0x1600a3036810407a035), (294,0x1820b805181e4072037), (299,0x3c41700a304c81e4072019), (300,0x140074028c11008003f81f40f2028), (301,0xb8058028c132028), (307,0x3e41e20d705182640f2039), (309,0xfc07a03b), (310,0xf4076033), (311,0xf407602b), (312,0x1ec07a03b), (313,0xfc076033), (314,0xfc07602b), (315,0x1ec07e03b), (316,0xec06602b), (317,0x1ec076033), (318,0x1ec07602b), (337,0x7883041600a302080f406a02c), (357,0x50014607f03e81e40e2069), (371,0x8a043), (372,0x8e043), (373,0x96043), (374,0xa6043), (381,0xa303f81f40f6064027812408e004), (382,0xb0038010006102e01600a0019), (395,0x3280d405a026012c08403a00f007002400a), (397,0xbf03f819408003f81f40ec06e02f013009604200f007002400a), (410,0x1dc0d706782240be047), (422,0x14409e04d), (423,0x14409e049), (424,0x1840a204f), (425,0x1c40a204f), (426,0x14409a049), (427,0x1840a204d), (428,0x1c40a204d), (429,0x1840a2049), (430,0x1c40a2049), (431,0x1c40c2051), (466,0x11805182600c204901c008002c008), (475,0x17c0ba05b), (476,0x1740b6053), (477,0x1740b604b), (478,0x1ec0ba05b), (479,0x17c0b6053), (480,0x17c0b604b), (481,0x1ec0be05b), (482,0x16c0a604b), (483,0x1ec0b6053), (484,0x1ec0b604b), (487,0x160070028c10007d02c01540a0019), (533,0x1600a703801ae0ce066828c10007903701780b8050), (543,0xce065), (544,0xd6065), (545,0xe6065), (546,0xca043), (547,0xca023), (548,0xd6067), (549,0xe6067), (550,0xce043), (551,0xce023), (552,0xe606b), (553,0xd6043), (554,0xd6023), (555,0xe6043), (556,0xe6023), (557,0x5880e406a0330190084022), (558,0x1ca065), (559,0x1ce067), (560,0x1d606b), (561,0x1e6073), (571,0x1b40d2065), (572,0x1d40d2065), (573,0x1a40ca045), (574,0x1a40ca025), (575,0x1d40da065), (576,0x1b40ca045), (577,0x1b40ca025), (578,0x1d40ca045), (579,0x1d40ca025), (580,0x19408a025), (583,0x1bc0d2067), (584,0x1dc0d2067), (585,0x1a40ce047), (586,0x1a40ce027), (587,0x1dc0de067), (588,0x1bc0ce047), (589,0x1bc0ce027), (590,0x1dc0ce047), (591,0x1dc0ce027), (592,0x19c08e027), (597,0x3b817c0b0055029814602e), (600,0x1700b0054828c0e2069), (603,0x8003c41d80d005801e40d2029), (605,0x1bc0da06b), (606,0x1ec0da06b), (607,0x1b40d604b), (608,0x1b40d602b), (609,0x1ec0de06b), (610,0x1bc0d604b), (611,0x1bc0d602b), (612,0x1ec0d604b), (613,0x1ec0d602b), (614,0x1ac09602b), (679,0x1dc0ea073), (680,0x1ec0ea073), (681,0x1d40e6053), (682,0x1d40e6033), (683,0x1ec0ee073), (684,0x1dc0e6053), (685,0x1dc0e6033), (686,0x1ec0e6053), (687,0x1ec0e6033), (688,0x1cc0a6033), (709,0x7f03e01ac0b80518278130036), (730,0x2f00f806082e414609904001f40d0058), (785,0x17e0b103841be0d705181fc0fa07903701980c803e), (808,0x10e085), (809,0x116085), (810,0x126085), (811,0x146085), (812,0x186085), (813,0x116087), (814,0x126087), (815,0x146087), (816,0x1840a2049022810c084), (817,0x254112085), (818,0x294112085), (819,0x314112085), (820,0x25411a085), (821,0x29411a085), (822,0x31411a085), (823,0x29412a085), (824,0x31412a085), (825,0x31414a085), (826,0x25c112087), (827,0x29c112087), (828,0x31c112087), (829,0x25c11e087), (830,0x29c11e087), (831,0x31c11e087), (832,0x29c12e087), (833,0x31c12e087), (834,0x31c14e087), (835,0x264112087), (837,0x2a4112087), (838,0x324112087), (839,0x264112085), (840,0x2a4112085), (841,0x324112085), (842,0x2a4132089), (843,0x324132089), (844,0x324152089), (845,0x11a08b), (846,0x11e08b), (847,0x15608b), (848,0x19608b), (849,0x11600b), (850,0x27411a085), (851,0x2b411a085), (852,0x33411a085), (853,0x2b413a08d), (854,0x33413a08d), (855,0x33415a08d), (856,0x27c11e087), (858,0x2bc11e087), (859,0x33c11e087), (860,0x2bc13e08f), (861,0x33c13e08f), (862,0x33c15e08f), (863,0x11e08d), (865,0x11e089), (866,0x14208f), (867,0x16208f), (868,0x1a208f), (869,0x11a089), (870,0x14208d), (871,0x16208d), (872,0x1a208d), (873,0x142089), (874,0x162089), (875,0x1a2089), (876,0x1620a1), (877,0x1a20a1), (878,0x1a00b00500238118088), (879,0x12a093), (880,0x12e093), (881,0x166093), (882,0x1a6093), (883,0x126013), (884,0x13e09d), (885,0x13a093), (909,0x6b027813009704902180ae019), (925,0x13a08b), (926,0x17609d), (927,0x1b609d), (928,0x13e093), (929,0x13e08b), (930,0x17609f), (931,0x1b609f), (932,0x176093), (933,0x1b6093), (934,0x17608b), (935,0x1b608b), (936,0x1b40ba04f027012408a), (937,0x28413a095), (938,0x2f414209d), (939,0x37414209d), (940,0x27412a08d), (941,0x2f413a095), (942,0x37413a095), (943,0x2f413a08d), (944,0x37413a08d), (945,0x37417a09d), (946,0x28413e097), (947,0x2fc14209f), (948,0x37c14209f), (950,0x27c12e08f), (951,0x2fc13e097), (952,0x37c13e097), (953,0x2fc13e08f), (954,0x37c13e08f), (955,0x37c17e09f), (956,0x28413e099), (957,0x30414209f), (958,0x38414209f), (960,0x28413a099), (961,0x30414209d), (962,0x38414209d), (963,0x304142099), (964,0x384142099), (965,0x3841820a1), (966,0x14a0a3), (967,0x14e0a3), (968,0x1560a3), (969,0x1660a3), (970,0x2c415e0ad), (971,0x2c415e0a9), (972,0x3041620af), (981,0x2000ee06182dc0e2031), (1027,0x3c41620af), (1028,0x2c415a0a9), (1029,0x3041620ad), (1030,0x3c41620ad), (1031,0x3041620a9), (1032,0x3c41620a9), (1033,0x3c41820b1), (1034,0x2fc17a0bb), (1035,0x2f41760b3), (1036,0x2f41760ab), (1103,0x17807c02000fa079034016006a029), (1108,0x3ec17a0bb), (1109,0x2fc1760b3), (1110,0x2fc1760ab), (1111,0x3ec17e0bb), (1112,0x2ec1660ab), (1113,0x3ec1760b3), (1114,0x3ec1760ab), (1115,0x18a0c3), (1116,0x18e0c3), (1117,0x1960c3), (1136,0xbd05a828c08203d), (1178,0x1a60c3), (1179,0x34419e0cd), (1180,0x34419e0c9), (1181,0x3841a20cf), (1182,0x3c41a20cf), (1226,0x3b01a00cd065031015a04c), (1240,0x34419a0c9), (1241,0x3841a20cd), (1242,0x3c41a20cd), (1243,0x3841a20c9), (1244,0x3c41a20c9), (1245,0x37c1ba0db), (1246,0x3741b60d3), (1247,0x3741b60cb), (1248,0x3ec1ba0db), (1249,0x37c1b60d3), (1272,0x1b20d705c028c0ae036), (1273,0xc105c028c132028), (1314,0x37c1b60cb), (1315,0x3ec1be0db), (1316,0x36c1a60cb), (1317,0x3ec1b60d3), (1318,0x1ce0e5), (1319,0x1d60e5), (1320,0x1e60e5), (1321,0x1ca0c3), (1322,0x1ca0a3), (1323,0x1d60e7), (1361,0x77035c1a00cf06302380be04e), (1364,0x2000ff07b03b819e0be05e828c13807e), (1379,0x1e60e7), (1380,0x1ce0c3), (1381,0x1ce0a3), (1382,0x1e60eb), (1383,0x1d60c3), (1384,0x1d60a3), (1385,0x1e60c3), (1386,0x1e40ea07303901840a2), (1387,0x3b41d20e5), (1388,0x3d41d20e5), (1389,0x3a41ca0c5), (1390,0x3a41ca0a5), (1391,0x3d41da0e5), (1392,0x3b41ca0c5), (1393,0x3b41ca0a5), (1394,0x3d41ca0c5), (1395,0x3d41ca0a5), (1396,0x39418a0a5), (1397,0x3bc1d20e7), (1398,0x3dc1d20e7), (1399,0x3a41ce0c7), (1400,0x3a41ce0a7), (1401,0x3dc1de0e7), (1402,0x3bc1ce0c7), (1403,0x3bc1ce0a7), (1405,0x3dc1ce0c7), (1406,0x3dc1ce0a7), (1407,0x39c18e0a7), (1408,0x3bc1da0eb), (1409,0x3ec1da0eb), (1410,0x3b41d60cb), (1411,0x3b41d60ab), (1412,0x3ec1de0eb), (1413,0x3bc1d60cb), (1414,0x3bc1d60ab), (1432,0x3ec1d60cb), (1433,0x3ec1d60ab), (1434,0x3ac1960ab), (1435,0x3dc1ea0f3), (1436,0x3ec1ea0f3), (1437,0x3d41e60d3), (1438,0x3d41e60b3), (1439,0x3ec1ee0f3), (1440,0x3dc1e60d3), (1441,0x3dc1e60b3), (1470,0x3f81e00b005181b808203f), (1490,0x3ec1e60d3), (1491,0x3ec1e60b3), (1492,0x501), (1493,0x4ed), (1494,0x4d9), (1495,0x4c5), (1496,0x4b1), (1497,0x49d), (1498,0x475), (1499,0x461), (1512,0xfc07c03c81c80bc05c02d4146034), (1557,0x6082f41600a304601c40da02c), (1810,0x3b01940c9062030c09802c), (1913,0x439), (1917,0x44d), (1923,0x795), (1927,0x781), (1930,0x76d), (1934,0x759), (1940,0x745), (1946,0x731), (1950,0x170078030c10007d03c81b80a0030), (1955,0x2e20fe070033819408003f81f40ec06e03081780b0050027810802400a), (1958,0x4001820be05c02c011e040), (1962,0x3601a00c90630310132048), (1964,0xcd06181e40c2059), (1966,0x3b019a0b005682a814802c), (1968,0x3b019a0b0055029014602c), (1970,0x170078033414608003e81b80d0050), (1972,0x1820bd05a828c0e206d), (1975,0x5c01e00b1054828c10007d03881b80a0030), (1976,0xb803c014608003e81e40dc050), (1977,0x6c035c1a00c90620220090047), (1978,0xb0038010007903081780a0019), (1979,0x7403041600a90530290132088), (1980,0x17807c02000fa0790340160070035), (1981,0x2f00f806b83541700a3050022010007d0340160052018), (1982,0xb405181f40f2075), (1983,0x1dc0b005181fc08203f), (1984,0x7083741b40d505d027812408a), (1985,0x1c20dd06a82e814609e), (1986,0x17e07f02000fe07903701780ae03e), (1987,0x17e07f02000fe07903701840ae03e), (1988,0xb101fc0fa07b0330190084022), (1989,0x58814607f03e81ec0cc064), (1990,0x7b035c1700b70590298132036), (1991,0x1f20d705c028c132036), (1992,0x7c83c41700b00548298148028), (1993,0xf907882e0146028), (1994,0x58c084022009002800c004), (1995,0x2f01600aa052028c11802c), (1996,0xa304481f408203d), (1997,0x3b01600aa052028c11802c), (1998,0x1600a304601f40e206d), (1999,0xa304481f40e206d), (2000,0x1700a905181e40e2069), (2001,0x7e83e41780b805a82c8148034), (2002,0x3e41700b5051810407a02d), (2003,0xd60518278130097), (2004,0x1f20e806082c0146028), (2005,0x7f83c417c0b005782a814c02e), (2006,0x1e20b0051810407e037), (2007,0xa082a00d003801800a4048008), (2008,0x30015006802080f807003501680a4040008), (2009,0x2f01600ad055029014202c), (2010,0x80030417c0bc05c02c014602c), (2011,0x7e83c41780b005682a814802c), (2012,0x1fa0f106082c014602c), (2013,0xb8058028c110028), (2014,0x2500ff07883bc1500a304001a008203e01e00e006e029), (2015,0xbe058028c11c02e), (2016,0x58814607903b81a80c8037), (2017,0x3ec1b40bd04f027012408a), (2018,0x3601700a30500258110018), (2019,0x6a02d013809504902100aa035), (2020,0xd405a028c138095), (2021,0xd905182640b2048)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1005849f80e641b1504df83c881e3409ba04df07cd4400e1b2200ad049c826c40a62053306c48361c20030503028283f9a1ebb0d8506c88057c095a02a107f88151c1ffa050306c38362409ae0d9503e183544147e096f04a68363407220d8f07f1830dc1eb907c388008361202bf0d91015083fc40a8e078f03c6835d402be07c303e081b4c0d320fd906c241f0e02be0d7506c880a841fe20547036a81b64001a080903cb83f641aee0d7907fe8361c06b204a3826e814c202bf0d7502a380a840f860d7f06c883fc40f1e078d02d78129c061604a302d083e841b0a069903e081b64001a080903cb835dc1af20ffd06c380d6400ee04dd029a8140c09ea0d8900af835442003039501d783634047b094d04b74057e1aee0d85034c80b9405be0d81069b834540052087d0446828fc1afa0d7b04b780a9404fe094d00dd806f41b1a015f00e5808f4047201f7006783ffe1f2a045a87fec361405420d9102a380d2c1ff20d51051f825b412de093f06c580e3407320d8d06c78253412a60d8901a98140c010a0f71019b83654151a0ffb853682b021ff30d8501cf80ebc1feb0d8b0620c24fc12d907c386c883104095a0d75040781f0a18830d9107f883fe41b0e0c4106a880eac074e039501cf80ebc1b0a0d8f06c68362c1362078b07b6431061b220ff107fc8361c0f0e0fd906c2826c41b220ff103c383f641b0a0a3f07fa83fe41b0e096d04b7824fc1b16038d01cc836341b1e094d06c483f941b2e0a89062083d721ff30d9101ac814c409ae04dd07fbc3fbc1b290fd986c880e4c0746039b01d6836341b1e0d8b07ec83db61eda0ac107f182a1c1b2e0fe506c443fd60f0e0d91036b81a5c1b0a03a301ae80e6c075a0d8f02988362c1f3e0f6d06ca83fce18960ab887bbc1a541eed07c383c781e340f850ff183c781e34015601f100f9835d41afe07c383e181f04112e069906a880eac1b0902a186c88151c095e02a10052802ac03e201f300f3807b41aea0d7f06bc83fbc1b2a0f7107ee82fb41b2e0d89047b81af41f7d0fef86bb823440a750bed80f3835e403e60d7f00f8835d40156079103c783f740a0a0d97047b81ffa05430d9102578151c05420d8f01af80e9c0722039901d480e8c0a62053306a8836341b160d85034b82fb41b2e0b7306c4814140a060fe706c3824fc1fc204d902708365414ea0feb07f6c26c4131d0feb835f81b3c1e690fe186bc835dc16b60fe087f4c3f7c1e690fe786bc8137409be0d7707f0c3f7c1fc10b7386c2824e416e6094d054f825d4127e0d87026e8137c1aee0fdf04d38140c1af20fe183ca83cd21fbf0d7703c881e340d7e06c703f742fb61b0a0d9103c881e3c1fca04ff0280836241af2093904a681af40ffa097503ca824fc1aee0539826e8361a05430d9102578151c1fb20fdf015083f8c1b2e053905f683f941b120a8707f043f9609fa035302994267e072a039106a88265e0f120ab8829cc3644095e0fdf07f18365c1fb20acb052a82cbc165a069907ee814cc0a72035301ae80d641b120d87054383634071a0d8b07b6824fc12ea099f04cb826640d5e04e106bb43f8e1fb20ab1054483f861b1a039501c880e341aa20d8b03c483db415710fdf86c8812bc15960a5505f8828d4165d0fd986c8802b40d92000d049d814cc1b1204db8281814141e6902a186c8812bc0a8e0acb052a83f641eba0bed059680a8406be0531026d814ca1ebb0fd9055d82b1407320f6d06c54136e1b2204af0565829540f22078d05f682cb41fba0d97061b8365409b204d7026d835dc1b0e080907ae43f7609fe04fd0280835e41b12079707edc1af41e690fd986c881b140da606d903c483544075603a701ca80e7c1b1a0d8b07b682b0c1faa0531029983e741b2a0c3706cb83f5e09fe0501079a43f561b0a035301ac836241b0e094d07d8c24fc12e90f9d836c81b341f390f6d86c88299c14ca0d9506c383d9e06b20a81826b814c205430d9102578151c15960a5503c881e3415760ac105f682a04165e0d95034c80a841aee080907b3814c409ae04db07b5c3d741b0d0f6786bb81e440f1a035301ae80d641b120d87053281abc1b1607ef01c68262c1b1a0f6384a6825d205430d9506c8817f40a8e0009052a813640a62035906c38299414e20d8b01cf815ac1aa205f3015080a2405260d7f06bd8222417a10be7800482b2c17ce0be487afc1e3c0f1a07bf06ba4280e14060fa687adc289c127e09768213c109c1eaf061f030542fe61b1e0a85851882ae21483034f01ad83624150a0d8e81c7c1a5c1b0a06d7036982904071e0a17855d8363a0afb0d7f07d8835d20af7057b02be8362c142e0bf882e0c16340ada03ab02e043d4e1b260f5182c683d3e0ada05bc87a4c059c048b015500c94090e048a0243012d835421e7f0815069c8345c0eaa076703a843cde153a09a984df826a21e6b079103c781ff41af107ed85a683cd20a77079103c781e340fda07f103f982d3416aa0b59035f8361c06b20531029d807cc03ce0d7f06bc83efc0ffa08f702808365a0fdb079103c6802ac0d9e080d03f683cd616aa0b5906c383cae06b205308794c18bc055604ff0163830c60a8e05348066c1c5c019a0d8c84d7c365c1af20d91056882b2c185e0c3104d782de60a0e0b788154c35dc0f22078d015480a941af2079507df81afc1e3f07ef03fc81fca1e3b0acb052a8003c165709b7059543c5e1eda0f6a8783c3c1c1ecd0f0f878783d8a1e2b0f1507af43c261e3a0f5a877ec3ca41ead0efb879a83d4a1deb0f5107a742ea617520f4885d5c2eac1e7d0bad85d683cda175f0baf079542ec617620f1e85d9c2ecc1e2d0bb585da83c22176f0bb7077e43bce1df60ef48774c3bcc1dd10fd3854482a4c1f4d0fd185a7813ac1b2904b583c781e34173606d704dc83614096a0fcf83e0835d21f9b0d9703078184406860b6f06c442c6e1a6e07930014809ec03f7055f00fd412ce09660b1b06c843f2e16320b1b00c64164e0f26078f02ca8164c10d60d7c81cec0e741f95) (ReplayFast.packedGroup 4 0x100f837781d42182b0d39068b83004182a07510806c1bbc0ed5100b861e82a2420070f83056243ff61b1e0a35061e82aec15720a8907c183fd61b1a038d06c543fc60a3a0b7503c881e3c1fb20f6d06cb813fc1af20fe3835e8201c0ff90fd981d380e4407520d5106c681a5c129a03a304b743db61b1e0a3507aec2a3c1b230c3d055d42dd60d8a06d9079a8140c1b1202a1815080eac0746100a8150c1b4c0f860d51051f81e2412de0d8f04a680e441b19015f82a38364405420ff100af812b41fb20d85080182dd40d9a06d3036c8401c1b0e0359026f814c216eb054706c880a841fe2015f025683f641b0a100307fa83db41aa2069707f18361c06b20531029983fec1b2e0f5d06bc82dd41fcd0ffb827f814041fcd0f6d87ec8361420060d9101d380e54073e03af06c7836341eda0d8a87f1c36441fe20fd906c28400c0f22078d07fc83544147e096d04b7824fc1b16038d01cc836341fc6094d06bb836240d5e035303f782d6e16b6053087fac151c1b2202a107f88057c095a0fd906c28400c0daa100d06c383ff41af2079506bb83f8c073203a907fa43f8e1b220ff107ec8361420060d8f051a825b412de093f06c580e341b1a094d06c480d4c1fca053106cb813641fc60ffb06ca440360daa054706c880a841fe2015f025683f641b0a100301ac814c40a6604dd06bb81e541af20f5d027f8365a1fb303ab01d183f6420170d510804c1e241b1d100786c283fe41aa20a3f03c4825b41b1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x437019780ca6084a0331019441fb61aa2035902a3814f409fa0d97028183fac065e0d39068b81fb41aee0077019280c84061e031301ea8305418660a0504fc81cd414b2) (ReplayFast.packedGroup 0 0x7ed81e98365407ae06c303f682e8a140b))))
def a1 : List (Nat × Nat) := [(102,0xb7051825c032017), (175,0x2820f005182000f2059), (253,0x9902c80f603a01a00cc044012), (286,0x7403601ae0d00678324110048), (289,0x1700b005180e406e035), (290,0x12803400e006a03001680a404c008), (336,0x74034019e0c905182840f2059), (340,0x1fa0a302080fc06e02c), (404,0x2c014c070033010006f03601840b80500278134088020), (455,0x8003e41bc0a304c82240b2057), (462,0xd905182640b2055), (531,0x7f038010007f03b01b80c205e02e016007c020), (593,0x17007802000e2068028013406002d), (601,0xf9074828c0d2029), (602,0x10007883b81d00b005181e40e0069), (621,0x1600a304701c40de04f), (623,0x1600a304601c40da04d), (668,0xcc05181c40da02d), (669,0x17007e82f015a0a304001c40d002c), (701,0x2000f907b035c1700a303e81e00ea035), (702,0x1800a805181a007c03801a80b4040008), (713,0x17c0b805181e40ee057), (736,0x5e010007f03e81e40d004901c00dc06a019), (993,0xe8068033c14608803c8164090019), (1014,0x14108003c41dc0e806f03601ae0d5068033018e0ba058028c14009e04782000e206c03401840ba04f0268110060018), (1227,0x4001c20dc06c0340132060), (1231,0x10007083701b00d005181e40b2057), (1236,0x7703781ba0db068033c11c04e), (1239,0x8003e81ec0f005f02b814607e), (1281,0x1be0a304f026012e057), (1282,0x141070033010006f03601840b80500278134088020), (1291,0x4001bc0d8068028c140060), (1312,0xdf06d828c0a2049), (1344,0x17007802000fa071034014009a030), (1346,0x8003e41c20dc0680324140060), (1421,0x13205181ec068033), (1429,0x7803a41cc0e40708344150068), (1453,0x2e00f0076833415a08003881a00a0030), (1465,0x3fc1b00d706a833c14608803881bc0da048), (1466,0x1dc0e806803241460a103c81c40de059), (1468,0x7803bc1d40e606702b80e202f), (1492,0x9d627b), (1493,0x9ae277), (1494,0x986275), (1495,0x95e26f), (1496,0x93626d), (1497,0x90e269), (1498,0x8be25f), (1499,0x89625d), (1523,0x4041fc0f706b028c0f2076), (1526,0xa303881bc09e031), (1532,0x8003e41b80d0064828c140060), (1546,0xff07e83ec1da0dc06a82e81460a004f026411801c), (1560,0xa083c010007103701b00a0030), (1568,0x7403601aa0d00668324110048), (1736,0x7f83c41c20de06c0340140060), (1908,0x846253), (1913,0x86e259), (1914,0x9fe281), (1917,0xe36267), (1918,0xe5e26b), (1923,0xefe27d), (1924,0xe86271), (1927,0xed6279), (1930,0xeae273), (1931,0xf2627f), (1934,0x1d20e106882a0146068), (1935,0x3f41600ad055029011802c), (1940,0x3c018007f03881b00a004101c00c005e020), (1941,0xb803c010007103601a009a030), (1946,0xee058028c11c02e), (1947,0x7f83b81ba0db068033c11c04e), (1951,0xda05f82f41460a1), (1956,0x25006801c00dc06a03001780b4052008), (1959,0x17807c02000fa07903b01a0070035), (1960,0x2f00f804001fc0fa07903400e006e035), (1961,0x2f00f805182000fe07d03400e006e035), (1963,0xb083f810007f03b01b80bc03e), (1965,0x7c83a01aa0d0066832418c048), (1966,0x7f83c41c20d8068033c140060), (1967,0xe805c028c110028), (1969,0x6c035c1a00cf0648310110048), (1971,0xb803c010007d03881a009a030), (1973,0x7602c015a0aa052028c09802c), (1974,0xff078834019e0c905182800c0059), (1979,0x3a01820b00548298148099), (1998,0xa305081f40e206d), (2008,0x6c03541a00cd0648318110048), (2021,0x12807c83c41d203801800a404c008), (2022,0x17e07f03c41de0a304001e80ec03e), (2023,0x3a01600a6052028c110028), (2024,0xf1076828c0da02d), (2025,0x1fe0e106f828c130097), (2026,0xd806b83541a00a304401c40a2048), (2027,0x1600a304701fc0e206f), (2028,0x74034019e0c905181e40c2059), (2029,0x1dc0cf05802bc14602e), (2030,0xa905181fc0e206f), (2031,0x76028c11e02c), (2032,0x1dc0cd05181b405c02c), (2033,0x3c41dc0cf05782a814c02e), (2034,0xb803c010007f03881a009e030), (2035,0x1dc0a303881b409a02e), (2036,0x1dc0ec058028c05c02c), (2037,0x77028c11a02e), (2038,0x3b01b80cd064831011804c), (2039,0xb803f41820a304001c40d002c), (2040,0x1e20e8068033c1920a303c81c40de059), (2041,0x7e83841b80d80680304140060), (2042,0xd606a028c0f2059), (2043,0xb8030414608003e01c40d002c), (2044,0xe8068033414608803c8164090019), (2045,0x14607f03881bc0da04d), (2046,0x3fc1e20d006482e81460a004f01e40c0059), (2047,0xe406a0330190084022009002800c004), (2048,0x14607103781b409e04d), (2049,0x2000e106f03601aa0d005d028c14009e), (2050,0x3341920c505181e40c2059), (2051,0xe806803341460a104401e40b2048), (2052,0x518284132060), (2053,0x3fc1e20e106c035c1aa0d005d028c14009e), (2054,0x6e03541780a004e826411801c), (2055,0x6d035417409e04c825412408a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87706bd4256e15960d83032f80bfc12b502fb86be81c2c1b2e061b01a581e4c0f1e0a870546836240c1a060b05ba8163c066e0869043b835ec02ba015b017d425fe16a60fd106bb425e6001e09b906c780cfe07460d84818cc057c0a8e097906c280cfc163a0b1705c982e54171e0b89054780d7c074e039101cc80ea41b1a0d8b018c81b140d9a0f3504be814f41f3a04df0802425f60a0604ff06c48365c0a77094d01ebc2a7c134d031986c2835440d2e0d8b06c680d7c1aea05c902a3810dc0696032f056881e440f1e0d83069c8345c13020319029480f5c0a0604fd06bc83fac1e6a0d9703ff81ae40d7a0fdf047b8240c120e0d7f00a5809540a76097d03a88042c138a098304cd8361c12fe03d3080f425fe086e032f04bf4266e127e098f04cd827a4000e0d070619834240b7909ab86c38262600ee032284c1c10dc065e0a5f0531825fa12fb0d7f00a5835440d2e0d8b021b80cbc0dde072d0453825f414ee0a7b04bfc361c084a00770198c0cc40645097d80828362c0ed608dd04198365413c2093f04a28361c11ab03d30502414ee1afe014b06c5835441a720d17020082a64084a0751008281bbc14f6076b039681cd4114e09f704198279207af0d8506a881a5c1b12094d04ba824fc128a03d7054f82e4207af0d8706c48354406be0d75069c8345c134e09ab035f81af40d760fdf06bc801dc09fe032101928365c07a603d701ea825fc1b2a0c0303a881bbc0ed6072d039a8235411ba025d038e8229a06330d8506c6826041aa2069701af814f41a02101d018c834141b11031986c2835440d2e101d036e801e41b1a0d0101af835d415a20d83068b814ec129a09ad04ba826240632094506c38260c064e04d7026e8298c138a000706ca8284418420fb906888343c1afe025502de414ee16ea0d8506a881a5c203a06dd068080d7c1aea0ad106c18345c1a1603fd01ff80fdc1b2e0c2d029d825f41b0e04d7080fc36542026098581898261212fb0d85049f81abc14be097506bb8254c09ba033b04be826620a770d97069c8345c0a760d87035681abc0ea20d77026c8365414ea0c028616c1c1c0efe090b039781cd40e0208fb012e8229a18070c030616820541835101d835f83f7c09be04d90802c361c1b2a0ff5849f83fc614ea098e8685c0d7c1b0a0339019b8254c12ea093f06c38135c09ba031d06ca810941f72014b06bf4340606be0d850680825d4127e0d87026b83f9c09ba0d9507dc835fc02960d0b06c481004010a042507b6c0c7406710d0b855082a5c0a750d0184a9825341b1204010613c0cdc16eb0087004283cd21303035f05688360c1a2e0b7506858309c0a7a0d03056282a0c1516053b06c3824fc13320d0104c0414ee1a720d17026b8137c09ba0d9506bb81aac0a760f61846381d421a070a6505338361c09ae0d948613c1e440f1e0503027e835e41e6a0d9703ff81ae41206100a85bac2b441b060d1706c482a1c129a0ac504d58299414b60d0104c142a3e02be097906c280cfc17120b8f05ca82e4c0a8e0d8f06138340c0a7a0b7506c482a3c1eda0b9186cb813fc17210a8f86c481b140f120f3506a8813fc072a0d9706c682a3c1a0b094d04d34340e1b0a0d8f051a80d4c06b20d8906c38340c0da6078906a880e54073e0d8d07ea8362a1a070d8f055c82aec14ca0a8707fa4309e1b1e0a35069c8345c0cae0c27055c82aec13760d0306c38135c09be04dd06ca801e40ec206b30533814ec1b1608c701c681d4415160d8c8681c1e440f1a0a6d06ca813641ec10c27836683e740f1204df06ca835441b0e039f05368362c172f093f04c742dd60f22078f0281813f41af20f3506cb81ffc0d7206c5048183ff212f3015f02a380eac072603a301ae80e6c075a0d5106c68363c1b16078904bc8361c16ea0a6706ca8135c0a7a0b97055d82a24150e0d97027e83622172f051d061e82e5c1b2e04fd027f8362417230fdb06bc42dd61b1e0ac1055c82a24150e0c4506cb836241b2a04fd04c6c135c0a79097986c78299415820ab9054482a1c188a0b9106cb836241b2a04fd029e813641f3e0d7703578309a067f015f02a380d2c067e0d8702778363c146a097906c580e340736039f06c6835440d2e078904b6825bc12a6094d06c482dd414de0a6d04c5826341b2a0c27055d827fc19ff072f039a833f60e020fc88613c0d4c187a0b9706cb81b7409fa0fdf05c5c13640a790b7586c480d4c1b1e0ac1055c82a24151a0c4505c58365c1b2a04fd029e80cdc09b2008507f0425e61b0e04ef06c7828d4127e0a6505ba825b40736097885bac1b2c0da6098f05c882ae212f30d8f051a8002414aa096d04bc80eac07260cff06a8836340f120ac1055c827fc13ea0c45039781cd413d20d95038081fb60ade0bce8277c0e9c073203a901d1835441b160697062040cfe02be054703c881e3c06b2033f029e81fb41a0a0ff10681833f416ea0d890281813f41af20d97040381ffc1e6a0773048181b0c1ffa100504b640cfe06b2015f02a381e440f1a0d39068b814a409de04dd026b835dc1fbe0d95040681fbc0d56053b07dc81b2c0d9a08c706bf80cfc1b1e0a35062282aec157209bb053381d441b160a8b01c683632067f015f021b80d2c1a720d1701d380e44073203a901d183f6402960d8d06c5825bc12da0d8904a98309c1b2e03fd019f80c74084a0c45080dc299c158a101985418405e151607508613c36241b1a0d51069c8345c186a0ba305b4835e4010a0337019d8100407fe03f701898404c0ea2070703bf81cd4184e101584ea82832202709c505308300414b107ed81ac8057c0a8e079103c7834e41a2e053d028e82dd41fe20d890281813f41af20d97040381ff40ffe06c3035c823dc12060d7f07fe80e9c0722039901d480e8c02960d5106c68362c12de096d04a28402c140a03d306ca830d40fda0a9904ff81d44202306ef039a41fb606b20547029e8140c1af204fd06cb8201c0f22078f028e81ffc11ee0d7f00a581ff40d720903080581fb41409) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xacb052a81c2c06120d7b0177835d416520061012983f2c17e6016707c740bbe0d2a087d0397406561aa20d8f03c4836340b9202dd05cf82e6c16c20c3d06288313c1b2a0d9706bf825fc032a0d75003080954031a018b00b3835f40e16030906bd805541aee02ef05a88361a06130877017fc1bc40e65019583c781e340d2a07c703e0821f4032a088d06be83d4c1af502ef81aa8365c1efe0d9506a88363c0f120d8d02fe81724061a02dd06ba8018404aa018d00c5805a402ce016b06be80bec15820981017780c2405e30959017f8362205df0d9506c0834dc1a2a078d001480bc405de002300b18119402c20f8b01418260e0ada05f884c0c35441b1a070b05048283c17c209d102de81ccc0ada) (ReplayFast.packedGroup 2 0x4acc36340b9202dd079a80654061a0d7d04ac81a5416320a0507dd81cb4049606f104d6428161b1e078904468228c135b0d7b04c0c266c187a0c4504c04266e1b1e0ab9055d8299c1512098186ca83d4c1b2d09598565829541aea0b2900308092c0e67016707e540c361aa2))))
def a2 : List (Nat × Nat) := [(202,0x14107883b81d00d806a83401900b005182000f207003701a00c005602480c005e018), (375,0x36016e0a9050026412c018), (376,0xd7063828c092047), (381,0x5041fc0ee070837c1ae0b0051826410007d03c81b80a004901f00d8052025), (383,0x6c03541700b5050026412c018), (388,0x6c035416e0b5050026412c018), (390,0x9403c41d20d806b83541900b705182800f206802480c005e018), (396,0x141068028c10007903881a00b2030), (408,0x2980cc03781b00be05c028013c09a00c), (415,0xc805181e40c2059), (491,0x7f83b81ae0d0067831811c04e), (631,0x74034019a0c905181e40c2059), (669,0x7f83b81ae0d0067832411c04e), (921,0x2500f907883a407003701800bc052008), (1014,0x7e03e01ea0f207202d00fa079), (1130,0x141070033010007d03781b00c20500278134088020), (1196,0x5041e20ee07083601aa0d006402c01460a004c823810007903801b80d006002b0124060018), (1197,0x19c0c8063828c09e049), (1212,0xf1068828c0f2059), (1214,0xee06b83401920a304701c40de02f), (1215,0x7883b414606d), (1216,0xbc03e01e20e106c035c1aa0d0051828010006803000e006e035), (1217,0x17c07e02000fa07a03c81b0078035), (1218,0x7503381980cb061022809e04d), (1220,0xa603300d805c028013409402d), (1222,0x17004001f40e206e034014009a030), (1229,0x5e02000f806c035c1aa0d0051828010006803000e006e035), (1237,0xa6033014606c02e014009402d), (1466,0xee058028c09e00f), (1477,0x17004001f40e206e034014006002d), (1483,0x7603701aa0d0066832411804c), (1537,0x2000ff07e83b81d80de06e02ec0fc07c), (1555,0x29c0ee06702c014606e02f014009e046), (1558,0x3fc1f00de06c035c1500a004f826411c08803c80a403c018), (1662,0x1a80b90518270132095), (1663,0xd806a028c14009c04c8258110018), (1665,0x1c20dd06a828c0e206d), (1666,0x7703781ae0d0067832411c04e), (1968,0x7e836817a0ad04f027012408a), (1974,0x29c0ce03701b40bc05d028013c09a00e), (2040,0x7e83b01aa0d0066831011804c), (2042,0x7e83b01aa0d0066832411804c), (2056,0x6c035414009d04c8258110018), (2057,0x7f83f41bc0db06b835419405a), (2058,0xf606f03601ae0d5062825812a056), (2059,0x70837c1b40d705d027012408a), (2060,0x3841be0d705d027012408a), (2061,0x8003f41c20d806b83541a00ba050027012408a), (2062,0xec06a83401920b0051823c0e206d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38d04bc8363c1aa20789062f836540c3605c9016c836041a6e0d1500148024c01360053002c8008c018a010d00d780ecc1b2e060b030881034080a040b02eb82b04157601030534829ac189e028b009283d4c0dea00c081d9c35e41b1e079103c782da4187a0f3503ff82ae40d720241848183e0a035f0029069b8345400a60d81002c8008c02c6008b016e80b8402be037b017d83634070e097906c7835440f120c5f06ca806541b0a031902e482b4414aa078d00b38063c03ae01db012082da4187a0b9b05ce82ae4162e097f0532816f416ba056d02b4806bc02c102418101806a40c3602e5068a81e4400520d9703058184406f205d702e980904033e0155058d40dee102208130403835fc1af20167015280eca05f70d8f06a881e2402be0979017080b74192a0d97017d80dec102208130403835d41afe0d79012580a9c02ce03b380c68022c03ad037b80af825e41b1e0d5103c4832541b2e02fb02c6806541b0a0697030d8172405ca02dd06c0834dc1a2a0029012382a7c1aea0053002c8092c004603b3018281cd40e5a030d04c0816f41af6036f044480ec41afe037b0311c3eb40c15030d83c481a5c162e0c4f0183c25bc13fe0aba8182c363c0f120d85034b81bc41af60981058b8313c17f209d904b640bee02be097906c7835440f120c9506cb8317c1b2a019506c281a5c0c3605fd02e480b8c05ba0d81069b834540f26078f0014835f40e160b91018481cd41f8a0d7506bd81bd404ba087b0441815b41afe05bd014180e1c17c20589010c8219402aa015d00ad80ac41aee080d063b82dbc02d2002301d9811940762062304ed82b0202d3005300b480632032b015f04bc80c640c3605fd02e480b9405ba03ab01c980e8c073603ad06a8836341b1e0ca106c581e24140a024706ba8018418be0d95064a80654060e0305034b80c3405f60a9f06be81c2c06120fc506bd809741106056d00c5816f402aa0c76854fc363c1aa20789064a8365c18be0d950123835d40496058d00c68062c02da016f05c9835ec17e606f102de81cd40e5a0487038581c3c11120d7f07d68184404760a8f87c5811c4163502fb86c68363c1aa20789064a8365c18be0d9502e480b74140a024706ba801840c36034b03c981e440f1e078d017d8092c0b1a018d00c58059c02da016f06bc83cd4172607ff035e8021c0d720d7b05f983624066e06f102de82a3417960ac10425820541f0502fb86cb835d400c20d5106c781e241b1a05c9016e835f40e160309039a83f141af6025d043d8220c0ada018b06bf816f41efe0be1017d813c6158204ed84e882832061b0d9706ca835d41aa2078906c0834dc1a2a002904e380c341afa070b018483f141af6025d043d8220c0ada018d00c5835fc0b7a015500ae8056c050605ff06bb82dbc0bf205f700b48142c16a6032b0011813c409d9030d86cb8271c1aea0d5103c481e4c0f22078f03c68092c0b1a018d00c58126c02ce016d06bc83cd40ffe06b9015a82a3c1af60bf30378816f40e6a072d05e581c2c1112084b040a8244a032b0d8d06c7835440f120c9506cb8317c0b9202dd05028091c1aea006102fe80654138e030d06be82a7c04960f350680c059c0319030d84e3836541aea006106a881e24140a0d81069b834540052070b0184835ec04a6056d00c68062c0936015500ae8056c16de030d00b48142c173600230627811940b7a0c6982c28116a16df0d7706a880c241af60d9503c881e3c0f1a0d7907f583cd40ffe08ff047681fcc0d86029b080882392138f0b6f028a83622032b0d8d06c7835440f120c95062f836540b9202dd05028091c1aea00610634832ec0c3605fd00ca8271c1afa070b0184835ec04a6018b00aa815b418ee05bd064ec220c1f1d0c95861e8320615120aba863bc35ec1b1e0789062f836540ada0d7706be81c2c0f26079103c781e341b2e058f0432821a410f60d7f0141831dc14d20a6b02f982d4c0fe208150472431de1af60d9506bf80a0c1aee0d8f056882b2c0f22078d056082ae4150e0b8505bb81fc40fde08ff03558239218bf0c450610c299c157109c7865b832541aea006106388363c0f120caf06c6832c4199a0ad103c981e341b060d1701258320c031a018b00b3805b402de0c7706bc82db416d20c9b06c48365c12b6058d05c9831f41af606f105f9816f417960cbf04258213411120c8906bf83eb411c20c87030583214151a0ac1055d8299414d20a5b0533829ac170a0c9904c383324194e0cb5064b821dc195a0cc503788318c19820c910665832941b1a0ca303c9831ec0f220c7303c7831bc0f1a0c6d000482b2c1a720d17064082f8c14120a11038381c3c139e09c703a883194191a0c9d0461831d418bd0bf386bd81bc40f26078d044982e561782084c85c9c365c1b1e0d81069b834540052098100ae8056c189e0023055c82aec08ca0a670546836541f1606128123c35441b1e0789034a82e241af6095905c88091c1af90b91838580bba12b3069503c781e34163208a103e34065605ba0d8d06a88363c0f120a0502fe8172412b206c300ca835f4153e0b8906bd82e3c048f024704c042e3e189e0b1905cd4260613020d8e85c4c1bc41653088d039642a7e1afa06c306a881e24140a0acb052a81e4c0f22078f03c6835d400c2024b00c68062c02ce016d00b7835e40ffe06b90547835ec0de2072d04498222416520d7f05cd83eb4187a091306cb820540b1a084b05e5816f2151f06bf06c0834dc1a2a079103c6800a402aa015d00ad835dc1fbe002305a682d4c0fe6046506ca80a6c102a056d0805817e41f160d9680cac0b741b1a0d5106c781e24140a0959036181afc15960a5503c881e3c0f1a070b018480bbc0e5e073506bd835d404ba087b044181bbc00c20d7f05948062c173e0b9b00ca8055416c20d7906bb836540ffe08ff053dc1fcc14c702830472428161aa2081104098201c101a0d7506bf835e41aee0061012a806340316016700aa835f41af609ad838580c2212b30d5106c781e2412b1) (ReplayFast.packedGroup 3 0x1af80d782e2412b203b280d7c0b7405c2015f01bd80bec1b1a038704bc8363c1aa20789062f836540b92079103c7810141afe0c51055c82aec14b601af047e8365c0566040d015a835e41f7e07ff04d282a7e0d720aaa847ec35fc0f120a93047e83e0c12560929045f8227407670f4f06bd406be02be097906c7835440f12040506bf83144157602dd017080dec05f60d8d01c38186c153e03b300b3806bc03190a9f86cb82816081a060a8202c0b7405c2015f01bd80bec1b1a038706c7835440f120979030d83eb4080a018d00b3835e407660d9703058101c1b12040b85b683f6a080b02dd01708057c06f60fad017d83634070e))
def a3 : List (Nat × Nat) := [(180,0x9402a00d003801800bc052007), (202,0xa0828c1000790340164092030), (215,0x5e02820f106c03541600a3050026411008003e81e40ec06e03401800b203801b80c0052018), (288,0x7f83841ba0d505f82bc14609e), (291,0x2f00f106c035c1aa0d005802a414608003c81a00c0018), (381,0x14106c035c1aa0a304001e40dc0680300164060018), (386,0x5e01e20d806b83541a00a304c82541000680300120070037), (387,0x8003a01c20d806b83401920a004b82200c0048), (390,0x3e41e20e106c035c1a00c904c825c0c0048), (445,0x4b82500f1058828c0dc06801c00dc060029), (517,0x1e20cf05802bc14602e), (630,0xf606f03741b00d706a825812a056), (632,0x7b03841bc0d806b83541a00a004b02540c0056), (785,0xbf03f81e20b005182000fe0760370178082037), (1196,0x1f20f105802a4146099), (1216,0x5e01f00f106c035c1aa0d0051828010006803000e006e035), (1238,0x6c035c1aa0b705a8280132018), (1251,0xf1077828c0fe06f), (1282,0x17e07f037c10007f03b01b80ae03e), (1329,0xfc06002f41740b404e01f4082035), (1341,0x1f80c005d02d01600ad055029013808c03e810406a02c), (1351,0x5181fc0fa07b0330190068033), (1359,0x7f037c1b40d606702bc11e05e), (1428,0x6c02d41520a004c8250110018), (1463,0x7e03b81b00d505b82c01460a004b00b8058018), (1476,0x6c035416a0a90500264110018), (1479,0x7c83c41dc0e106802c0152070), (1480,0x3601ae0b70548280132018), (1482,0x7c83541700b50590290128034), (1529,0xf906a828c132034), (1552,0x8003f41c20d806a8340140060), (1583,0x7e83c41c20d806a8340140060), (1588,0x16203f81e40ee06a0330190084022), (1600,0x8003fc1c20d806b8340140060), (1610,0x7f83c41c20d806b8340140060), (1614,0x1f20d705b828c132036), (1664,0x12805401a007003701800bc052008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3f0461822a41f7e0d7700b3805a402d6015900ab8139c1afa002302fa82f6c08ca0f8b06174037e1af6015f01d58361410c600db01cf8362c072a0d8d01d38363c075e00e504bc8186c0bfa05c901a580cbc05ba02d703c981e3401be06d3036c81e2c0efa08fd06bf807bc01ba018d00c5817a4109a0853042b82f2c11c20d9500dc830f415120ac30532829ac1f060d8702f98230c03a304e706bb406e61af60d8b03c681e4c05ae032f01a5817240c36086306c781e2c1afe06d3047e807bc05ba06d9006e80634031605e9042682f04179605bd04298215c1b2a08e103c281df40d9a06c50054836340bfa079103c78365c0b1a058f06be821ac10d20f3f040a80ac40e2e010b05418271414b608e304888038c13ce0a110561824fc128a094d06c383624069a01d1079a82e140fde01b900db817e40626032480e8c0b740316003700c680b541b020d37068a800a402d201d103e3c008c014e00c5003a802fa0bd30d8f03c5835fc0da608fd03c281df40db206cd0362802a41af6086306c5836340f26078f03c681be40e0a00e30428823840f8e0d7d0066821a410da087105f082f541e7e081506cb816f4138a0a5b0158827a41222093f04a282a0c1b0e010b06cb836341b1e079103c78283c1586095304a6831141b120d95047180d340bd207fd05ba8074c067606110189c0c4c0bb20a5882f4c361c0f22078d05c283f340fde05e702f4806dc064107c786bf83eb402ce023706bc83efc1e6a081503bfc2da4122500dd83c781e3401b900df86bd8057c07560d8504318036c073e0d8b01ca83634074e0d8f01d78039412f2061b017080b7405ae079303c6832541b2e00df037c81c140dee085103e381634117e0d7f00a380a9c01c600cb03bf81c8c102a08c306bb8261c03d6090d036181b540d320fbf0680835d2130f0d9703c881e3c150e0a8d06c48182c138e051306bc8201c0ffd090d86c2823f41b1a0d8f064a8002415960ac1055d8276413a20c4f04b682834163a0be3011b806320eff0d8d06c78325415160ac1055d82744189e077e845fc363c18a208bf055d82a2c0e45086380318017411f9077f86cb80a9c020e0d8d000482b2c141e0a0d04a682f8c1b12086303bf8021c0d8606b9047e835e403de0167046fc144c03ad07c786bd81e340f26039f06c58037c0e0a0851065f81bdc0df2015f04bc80e9c075e039506c68363c192a0d9706658317c1b2a0cc9063e80eac1b0a061b000482b440f1e0d7d039c81c7c17c2086d040a81c8c020e074703bb823bc120a090d0606832b415820abb0644835fc18f20d7906438331c14ca0a6b04ec8274411c20ca7064f83214141e094d06c48144c0c220bd500f28051c19820c67063f8318401b603ab06c280e5401ca05c9016e80b5c1a6e0cc502de815a40f8e0063034c8038c1aea018d00b4805ac01a6046707c541f1e191a0c99006d831ac075e0ca501cf83284072a0d8d065180e9c195e03ab06c28324c01ca0c8306588057c12f20ccd03c9831ec0f220c7303c7831bc0f1a0c6d05688360c1a2e08fd00f7825b412ea0319058e82e34170e095304a6832ec18e20cb5065c8323c19360987064b8316a0e470d8f069c8345c0e45073986be8363c0f26078f069c8345c10d6086903b7820540e470f8303a880c1615060ac0806fc057c12f203a701d780e541b1a0d8f064a8365c1996039f06c58317c1b2a0cc906bd831f401b60c6b06528328419460caf01d583614192600e50641832c40bfa05c9066681e4c18f60791063981e3c18de078d06368002415a20d83069c8345c18c6084d042982f0417960cc5065e816f40b1a058f063f835f41986086b043481dbc102a071707c18319419520ac1055c82a1c151a0a8304ff827dc18a20c9b065581d44181a0c91064f8279c19120d7f046b8237c198e093f04a280ac418ea0d770642832641b0e098706458321c122201eb02738325c100e03190659817e4197605ff065b8317418e20699006ec2c740f8d00db81cf8362c072a0d8d01d38363c07560d8501d78039402be0979030d8172405ca02dd03c981e340d2e0789006d8037c060a08fd062f832541b2a0d97006e835ec17e60723039c821340e160a8f85e5835f40e57058d02de41c8e1af60d9703c981e341112088d043b835fc1afa01ef02c680a9c031a05bd011d8059c02de056f02b4835e410960807031182a3c1f99062386bc835fc1b2e0d7d015381e440f1e07ff079a820540d720912806ec057c07560d85034b823f40b92097901d780e7c1b1603a7007280e541b1a0305006e8037c1b1e0789030d817f405c602e1016e81cac0e72099b06bf807bc063206230668821dc0e45062384cd835fc03de0d8f03c48317c1b2a028302b6832541b2e079103c6808640c46015504e3835dc101a0d0b0627816f40bfe05f902fb82d4c06560f6a84cdc363c0f120c51043d8227413360d7c8311c363c0f120c5f06ca815b4192a0d9703c981e3c0c460d7d043e821ec1106018d00c5835fc0b7a049f00ae80a0c17c20585010f8219405620d0f0306840160bee0fd185468344614d60ac08687c34dc0f26002902eb83e2c08e201f88685c363c18be0d95055c82e741a130a6b0683c25fc0be5062386c781e24192a0d9702c680dec13020c4f044e82aec1afe0a8d031141cae1b1e078906c281c2c061a072384c0835f2060b0d8f03c48317c1b2a079303c781c8c0e5606f1018283e3c1af60d7d02b6821a418ef0be102de406be1b1e019506c28057c1aa2069703c4823f4035e0253012e835ec05f706f10396406be02be019506c2835440d2e08fd017d83634070e097906c781e2418be0d9502e4806bc1afa071d0378831dc1af6096d02b682c5c0b79071d839a81c740e590c7786c781e2418be0d950378827641af60ab902b68313c0b790b93834b81e3c0f1a09a5858e821f40f8d08fd83c781e341aea0405840880ece163a07c080d7c0bec1b1a038700af825e41b1e0d5103c48317c1b2a019506c281a5c0b9202e1016e80dec035d) (ReplayFast.packedGroup 2 0x5fd03c981e440f1a0c3d054482b0c14ca0a5b0533829ac1f060d8706ca804240372031302f481fcc051205f302fa816b409d105e986c3836540626010906bf82b4414aa079303c8835dc16ba028905cc817d4162e04e9860582294120208bc8189c1e440f1a04e9027381fc41aed01b986ca807bc0db206c502fe80b741b020d37068a800a411c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x85b042e828320373015f01d5836140da608fd00728218c05ba03a706c781e2c1afe01ef00c58063412f2031903be81b640d9a00df06bd8036c073e0d8b01ca83634075e) (ReplayFast.packedGroup 0 0x4e983c6829ac0be605f502d6815bc0bb208a50425822f413a2))))
def a4 : List (Nat × Nat) := [(109,0xa0828c13208003c81a00b2019), (110,0x3c41920b805802a4146088), (111,0x14105c028c1000790340164068019), (215,0xa083601aa0a304001e40dc0680300164060018), (220,0x5041fe0a805182841000790340164068019), (232,0xac05181f40da04d), (381,0x6c03541700b50500264110018), (386,0x7083701b60d806b8340140060), (393,0x1780b005181f40da04d), (473,0x7883241600a90530290110028), (514,0x3c41920a90530290110028), (628,0x17c07e03841bc0dd06c035c1aa0c005e02ec1720b505902a81500a304c02000fe07d03c81b00b205601e00e8070034), (785,0x7f03b81800bd05b02c014602e), (910,0x36016e0a004c8250110018), (913,0x1b00d706a83401740a30500278138060), (917,0x17807c02000fe07903a01a0070037), (924,0x7b03601ae0d506802f41700a305002700c0036), (959,0xf1077830017e0ba05b02bc13c03e), (995,0x11004a01500a004d02100d0060022010005402400e005002000c004), (1073,0xf1064828c032009), (1119,0x7883601ae0d5068030417a0b50518280138060), (1135,0x12e05701fc09e03e01800bc04c00e), (1150,0xf1064828c110028), (1219,0x5f81fc0f1070837c1ae0be05182000ec03e), (1229,0x5e01e20d806b83541a00c105c828c1320800340180070035), (1234,0xf106482dc1600a90530290132088), (1351,0xbc03e01ea0d505b02d414608003f81e40d0038), (1481,0x3c41920b705802a4146099), (1595,0x2f00f807b835c16e08003c81d00d0038), (1667,0x2f80fc07883b414608003e81d00b803c), (1668,0xbe03f01e20ed07083741aa0a304001f40e803c), (1669,0x5f02000f107703601aa0d0058028c14008003a01c00c003c), (1671,0xa303f81f40f6072033019006c033), (1672,0x7083781b00d506802800c005d), (2024,0xe106c035c1aa0d005001800be05d), (2050,0x5f01f80e106c035c1aa0d005002000fa07a03a01800be03c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f28064c051c1b2a0d7b06c6834dc1a2a08e304708230c0be605f50391815a40bae05d5008381c4401920011001b8038c024a02370088c034c021f01110081403261b020d37068a81e340052016100b1811ac0046017107c5402fe1b1e0c9506cb8362c18be0d9506bd8361410c60d81069b834540f22078d0014801e4012a0097062d801dc00e2007506bb8238c0fde08d7046d8230c12fe0723008382a2c15820a6b02f9817d40ad205d702ea8040c021a010f00b28008c017e016100718012c0192019306be821d41ae90c5b86c58363c1b0a0d870532824fc15820ab904f38263c13ea0b8d04bb406f602be097901d380ebc072a0d8d06c7832541b2e039f06c58317c1b2a03ab06c28218c01ca05fd016e836041a6e0d150014802ac0d9e06d504088204c100e080d047e8063403160d7f06bc835dc02b2015700b4805ac055602890011811941f1604eb02fc806f40ade0077052d413ae09d604e706c38303614ca0b9680dec186c0bfa02df00de817e403960be182cf818420e2f015f04bc80e9c075e039506c68363c036e0c9506cb80e7c1b160c5f06ca835ec07560d8504318036c01ca061b016f80b7405ae0d81069b83454005206f903828296c0e2e00ab036a82044102608070406823f4031a018b06bf835e41aee015900ab8051c02ce016900b580aac00ee04e701448038c1afa002300de8033401b2046500e58034c1f160b538098818320e2f015f04bc80eac074e039f01d780e541b1a01b706c5835ec0e0a0a5b006f820c40e2e0079055bc01dc11c50a5b86c58363c1b0a0d870532824fc15820ab904f4827d412ea09770365827de171a098e838bc0e7c1b160d7b037b8037c106201b700af80eac1b0a086301ca83634074e0d8f01d78039412f2079103c681c5c1aee08e303f881afc0d9608fd052d82a2c13ee072300f78078c1afe0d79047483efa14b70ac1055d82764171a096c838bc06dc01be0d7b00af80eac1b0a086301cf8362c072a0d8d01d38363c075e00e504bc80b5414b606bf0365823f403d209f7056082aec13b209d10628825b40e3e0d7f05c383624028e0b75038b427de0dee083106c78325405ba0a87054682a2c1b12072301a68274c1afe0c510443821cc125609f700c64296e073e0d8b06bd81bdc01be083100af825e4074e03af01ca836341b1e01b7064a80eac1b0a0863006d8039405ba02d503bf835d403d2018d03608296c13a20ac1055c82a1c151a0a8b0628836240e460d7f01a68274a14b70d75037b820c41b1a0d8f064a8218c0e3e0d8901a682434151a0a8b03918274c1afe0c510439824ac13ef0d7d04748059c1af109d3830d80b54028e05e900534243610c60d8f055d83144189e0d7f04528051c10a5071f86c68363c192a0d97000482b2c150e094d055d8283c14220c4f038f821ae0b1e0be28360c361410c60d8f036181b04150e094d05608215e13b209748360c021c1b1e0d17032f83624069a00a700a3835fc18a2092b055c81dcc1f0608e9036041dfe07560d850431825e40d320b1d0443823f40dba07c306bf807bc010e0d8900a381c5e069a00a680dbc037c1af6015f01d58361410c600db01cf8362c072a0d8d01d38363c075e00e504bc8186c0b9202d7016a802a40d8a06cd036981b640f16077d047e835fc03de0319042b806dc163a088f043a825b41ff207c306be836241f5a034d038b81be4106209d500718032c11c6007700538021416ea086b06bc81dfc1f7d08e383c881e341f2d086b86be8363400120acb004282dd41af20b6906cb817a40b1a0a8d05f1828320e2f034d06c781e140efa06d90362802a41af60d8b03c981e341a720d17038b8271413a60751042583cfc11860fbf06bb8216e010a07c7803b8029a0e2f0d8f03c281df41af60d8b069c8345c10b607510435827940f8e0bcb054481c5a10d706d906bd82b4414aa079303c682adc14ce09d705cc8212c12fe08c305ae41f1e1b1607c706c74216e1b160d8f05418296c0f8f0ac304f2830f41796071783958365a036f015f06bd8215c074e0d8f03c5835fc07560d850369823f403de078503be81b640d9a06c500548037c10c600db01cf8362c072a0d8d01d78039412f205c9016e80b5c05aa0d81069b834541a720d1700148062c036e0f8303a882a0c138a0ac306278229410a609e505e5816f417c20a0d050881c5c10b6094d007183efc1b12003700b480d34010a07c68429c363405ae02d503c881e340df20831007180334141a0a0f042e825341f7e0d8901a68021410a50857836981b34073e0d8b01ca83634074e0d8f01d583614075e097906c382994127e0ff904c7825d4171a0ac303fac27d4037309e70382827a2036f000500dc8365c02be03ab06c281b4c11fa00e5043180b74074e0d8f03c5835fc03de018b00c681b640d8a0d7b030d80b7c1b020d37068a800a4036e08e1079f8230c118a0fbf06bb8365402d2016b01558056402ae007702738008c037a046500e5806640fe901b780dc80e9c1b1e078b06bf8057c07560d850369823f403de06d9036681b140152086301ca836340c3602d503c881e34036e0a87054683624069a05e90429c029c00ee0f9682f4c365c010a0b7506bc83efc0a2a08ff0158835f409d3058d0305406de03720d9700af80eac1b0a06d3047e8039410c602dd01d38363c0f160d7f00f78062c031a06d9006f8036c073e0d8b01d780e5412f2061b02fe80b7c036e0d7700ac8055c0bd20ac3053383654062602890274417a61aee007706cb81e2c1afe01ef036c836041a6e0d1500148313c188a08a506ca80c4c051201bd02f4835e402d2016b00e48072c03320023023281fd61f16045b02c2818420bd306d90362823fc039a0fbe80dbc0e9c1b1e078b06bf8057c07560d850369823f403de06d9036681b140152086301cf8362c075e03950072825e40bfa02d503c881e340fea07f304bf82d34036e01b5027482b0c170a0b8d079a81f0c1b12034d02d6c0214014d04e986ca804241af60d8d03c981e4409d1) (ReplayFast.packedGroup 2 0xd7f05ba80d34028e01ef00534032612fe0d7506c78317c1b2a0d7b06c682b4414aa079303c68299414d60b5d006482aec15160f8304618212c11c60bcb00f4817cc02c701b500c54032612fe0ad106c78317c14aa0a6505ae829ac14d20d7506c6832541b2e0d9506bd81e4c0f1a0c510627835fc114a01ef00c580634019207e701448212c1796))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x870042801fc01060b7502f4835e41f7e051503918242410be060d0305804140bae05d502c48040c030601768064c35d41b1a0d8f006482b0415720a87062882e141b12) (ReplayFast.packedGroup 0 0x16583c7800a415820ab9054382a3415160c510627836241afe08a501a68051c014e))))
def a5 : List (Nat × Nat) := [(95,0x5f025011807883601ae0d005c82c01460a004c025010007903401800a804801c00d003200d), (100,0x17c094047023011007883b41b00d506802e41600a8051828013009404602000f2068030015809a03801a0064018008), (135,0x45c0b403a00f007002400a), (136,0x2580b405601d00d803c01c00b8048014006), (177,0x2500ad05401a007a03801800b4052008), (178,0x2fc11007f03c41c20dc06c035c1aa0d005c82c01500a3050026010007f03e81e40c004d01c00c004e0190090030014008), (219,0x14105182841000790340164068019), (220,0x3701b00d5069031016a054), (222,0x141058828c14008003c81a00b2019), (628,0x17e07f02000fe079037017807c037), (629,0xe106a83401920a304601f40da02d), (726,0x88014009e0300178080018008), (756,0xbf03f81760b0051823810007902f013c08200f), (864,0x2200f106c035c1aa0d005e02c01460a004a823c0c004d02400c003200c), (907,0x14105182541000790340164068019), (911,0x3c41b00d2068033c1920a305001e40c0056), (959,0x2200f105c82d41600a9051828011807902c813403200c), (995,0x88014009a030016808001c008), (1018,0xdf06e03601ae0d5063831016a054), (1065,0x2820de06c03541a40c905c82dc16a0b0051826012a08e046015809a0380180080032008), (1067,0xdd06c03541a00c90630254110048), (1069,0x110028013c09a03001780b4040008), (1077,0x7f03e01ee0f207302d80fe079), (1137,0xbc058028c11802c), (1158,0xa083c41bc0d806a83481a00c905c82d41600a8051828013009504702300c005602680e0060019), (1257,0xa083f81760b0051823810007902f014009e0410180064018008), (1275,0x10107883a41b80d0066831011804c), (1325,0x3d01e20d806b83401460a00300150098048), (1371,0x1780b0051823009a00d), (1449,0x17e07f02000fe07a03700f803e017), (1520,0x2fc0fe04001fc0f407903a81b80b203e), (1542,0x7603841aa0d0066832411804c), (1581,0x7883601ae0d0051828012808c0300150098048)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8702fe80cbc1a720d17038381c8408de0313049580c8411d6094503a88271413c5046f86cb836541a720d17014d82304122e05f703a88302403ef0a990617407d61aa206970366835fc07c60d7d06ca815b40d5e0d8703558203411fa0253069c8345c0e5a072f04948249c0dea06f10383820540fca029b010f808640ea205f702f9807dc03ea015d00858135c097a0b9905ce82c5c1ea605bd06cb83f04184605e502ed40f8e10f603ab838581cba06570d77006481abc0d5606cd035f8057c101a00bf06a881a5c11fa0253051f825e40bfa05c906c780cac15720abb01f18317c1b2a056d01d5806d4035e0d7f018c811bc1b2e09c7068582e6c05360b1704958249c1ea6086f06be411be1afe0d8f0406825e415260ffd047580fb61182092a81d5c057c12f200bf06a8828fc1b1e00c90366835dc0d5606af019582ae4157603e3062f836540ada080d034b823f40bfa01ef018c806bc07560d97014182dac1a1503e384dd8361c1aee080d03c881e341a720d1706c580e3407c60d8d053f82a2c169a075101efc231c0fe103ab80af825e406320d8f005f817f418be01af06ca8271c0ada0283068540cae1b1e0d77006481abc1b0e06ab03668057c017e0d51034b823f404a60a3f02fe81724187a0c510627831141b2e0d7f06ca807bc0ada028307a9816f41afa0387038e836340e160fc5043b83f24035e01bd82ff803960bf2032b02fb4032602be0d770406802fc1aa20697047e8094c147e097902fe817240f22078d047181fbc0ff2097f05a8836541b0e056d00db8179c0bf203df01e980fb41b160d8f03c482ae4187a0c5106278365c1afe05bd00f7817fc035d00bf80af825e40bfa05c901a580b5401ca03ab01d380e54073e03af06c28363c1b1a0d8b0431802fc019201bd02be802a40da6078b047e835fc03de046f06bb8238c0e3e0b4d0142825fc16a20d9506c3815b40d6605f905358174c15860c3d062782e341b2e05bd0150818040bfe071682e9c1e2c1afe078503be81b140c36034b069c8345c15120a87054682a0c1b2e0d89079f81d44069a0fbf04e9817a4091b0513019cc0c7c0671046f80af825e4074e0d8f016a80d2c0b9205fd007280eac073e03af01ca83634017e00c900de815f40f160d7f06c281b4c11fa01ef018c81e140efa06c500548218c1b16048d019780b7c05ba0d39068b809fc02aa018b058e80a841ff2096d06c48361c128a034d003b8029c010a0b7506bc82da41b2e046f05cc825fc064a03210199829ac13a60ac30245c2a0c0ea1046f868a829540f2200290627831141b2a056d0275816f40bf2048b00e1816240bae05d307c5811bc0339057d86c28218c1b160d8f062f832541b2a0d9702b6806dc0d660a6b056082ae4150e0a8d06288313c1b120d7f02de8051c0e22032b01a6817e40c0605ff038b81c7c0afa007700f581a64014e0723804381b720e3f079103c683e6a0e2f0d8901a683614171a0b8505ba80ce4066e031f04a98029c12de01ef034c835d20e230d8f06c58317c00120a55052d8316c10920bce8359c3654036e05e702f98361c12fe0c0c80dec1b64037905e786ca81e440f1a01b702f98139c12fe0f9a80dbc0a6c052608e280b2c139c12fe0fde8064c361410c60d8b06c68363c0b9202d5068b8195c00f206bf036581b340d9e08fd00da8032414ca0a6906c381acc02ca0abb06288313c1afe098100a381c441af9016586c7829941b0e0a6b062f83654192a0d85043181724065e0a87054682a2c15660d8907c180d3402e20d7f04608249c0626092b0190821bc128a0d7d04b682c5c130100c986c78362c0d9a0c5f06ca815b40d9e06bf06c281b2c11fa01b5064a801e410c602df056082ae4150e0a8d0545831441b120d7f014180324069a0171039181d7c0d560313006fc35dc01b7015500dd403261b1e0ab9062782b041b160c5f06c28002414aa0d87052d824fc179e00c900dc402fe073e0d8b01ca83634074e0d8f01d583614075e015f04bc806dc0e2e00bf06c38316c14ca093f036582b0413ce00c984fa825d2017f05c9007280e7c1b1600df00af825e4074e03af01ca836341b1e01b7064a8365c0e2e077f06bf8051c05ae02dd02fe80eac01b601bd005f835ec1b0a0863030d80b54019206bf0365823f4036a05e7056082a1c151a0a8b06c480d34014e0171004283efc05620913043a80594031905e780af825e4074e03af01cf8362c036e01bd006481afc07560d850365823f4036a031902e48039401be039506c68363c192a0d97038b81dfc1afe0147016b80b740bfa00db005f8218c05aa0d17032b8299414d206b3042a8179c0e23071106c4825340e3e09cf04ba421561af6079303c682c5c189e0bc105cc81f94109505e780af825e4074e03af01ca836341b1e01b7064a8365c1afa058d02e480394073e0d8b006f81c5c0efe0d7f00de83eb414d202d7016e817f4075600db005f803241a2e0657053281acc14d606bf06c281b2c11fa01b5018c8317c1b2a0d7b030d80cbc0f26078d0452816f4163a056f03e1825b410960d8904a281f94069a0b9f01908179c1f99077f86bd81e4c0f1a088b042a821cc151e084a80dac363c03de01e306bf835e41f7e0c51047a823a41f060ab88064c0b5c05ba05fd00af825e401ca03ab01d380e7c075e039506c68036c01be01b7038b806f4017e0d7b06c28218c1b1602d9016a81e440f1a077f06ba80324036a01e907cd406d605aa02d7016c80b740bfa015f04bc80394074e039501d780e7c1b1600db01d58361410c600df00db81c5c037a0d8d005f835ec0efe00c906ba8363c192a061b018c8063402ca01b5055d83144189e0d7f04528051c0e220d8904a681c7c139e097704ba82e1c0fcf06c304d341c46069a00a70043802141af20fbf0482811ae11fe0f8280dac365c15a20acb054382a3415160ab306c483e0c173a034d028a82ddc02e20d7f042a8060e11d2092a80b8c0b54028e09d300438029a02cb0d8f064a8365c18be0d95069b8345402c9) (ReplayFast.packedGroup 3 0xbd308a702f482f6c0e16060182be81d4207bf02a306bb820340f22078d030082d3407bd0601840681a5c11fa025303c981e3c1b2a056d014180f4c0be6097f018982e64173a08c3040a82c74162e08a705ed81c2c10ca0fad07de40a8e1aee080d07dc8248405460d9501898135e0ada046f81e9817ca03eb0d8b06c6835dc0d5e0d8701ab81aac0d9a06bf003c820341aa20697047e8094c0bfa05c90171834e41a2e0d7f07dc836540ada03d301f1835f403ea0897044e83d4c0b7a0d9705ee8135c0afa05e9023781d440bff08eb0495417a6020e0aa50616415f6138a0a9905064135e1b2e0a5506bf822240012089d05e7836541b16))
def a6 : List (Nat × Nat) := [(95,0x50414608003c81a00b2019), (100,0x2820c90518230100079034016406a02c), (109,0x12c05601b007803501800b405200c), (111,0x12c056028c0d803c01a80c005200c), (114,0xbe03f010007d03d01d009a03c), (178,0x1e20a304781f40da04d), (184,0x5041fc0bb058028c10007902f014009e0410180064018008), (193,0x8003041780bb05802bc140040), (218,0x3c41b00d506802c01460a00470180062029), (219,0x1600a304601f407a035), (222,0x2f80fc04001fc0fa07703a01bc09a03c), (250,0x28210007883601a00c9051823410007903401840ac05402000d4058018), (251,0x8003fc1f40f606d835c17c07e), (337,0xbe03c41820b905182000f2061026810406a02c), (405,0x2820c905182000f2068030016406a02c), (412,0x29c0ce03701780ba050027813401c00d), (469,0x6c035c1700b70500264110018), (495,0x17c09404001fe0f106b83401920bb05c828c13208003c81c00d0061026810406a02c), (497,0x6c035c1820b70500264110018), (502,0x80030417c0bb05802b4140040), (565,0x7083741aa0bf05b82bc14609e), (567,0x17c07e02000fa074036018409a03c), (581,0x70837c1ae0ba04f027012408a), (582,0x53819c07f02f01740a004f02680bc01c00d), (619,0x2f80fc04001f40f206c0308134078035), (702,0x7f83d81b60d806b835412c056), (745,0x5041c20df06b82f41600a305082000f205d02680c0032008), (755,0x5f01f80f1058028c11808003a017009a035), (756,0x1fe0f806c035c1aa0c005d02e41680a80500270132092047022811007902b00e0052018), (767,0x8003fc1820bc05d82c0140040), (768,0x7f83d81b00d706a82e813c09c04b0248114056), (857,0x2f80fc07883841aa0d006482c014608c04001d00b8035), (911,0xec058028c11802c), (913,0x1a00b0050023011000f), (1011,0x3b81bc0d0067831811204e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8100148258c128a030101878105c064204d3022d805bc02d603430385835f206870d970201836341aa20697000482b2c0e2e0a0f05f1827540e6a0731036281b6410ba0fbe8187c361c1b2e061b019783604005206130305809dc061e0d8901a18116c097a04c9019240d0e0f22078f00b7805ac1afa0d7904848201c06830b6d03ff40c3e03d2043701a580b7c1b020d1503c8800a406820337018780c4408b605dd00b58343419e6019d021280cae063a01be8180c1284060102f386c68362c1b0a093f053a825d413d2094d04a9827ec13f20d89038b80cda040f017f00ae8057c1b0a00bf06a881a5c11fa00c900f48094c147e097902e4825bc12da020701078363c035e078906c580e3406de0d8d02de80c34050a0c4f055c81cd41f8a0a6f044983f22050b0d8b052a8360c0cae0d870110c0bcc128d020f86cb8057c12f2061b01a582b4415960391027783f641b1a0d8706c482ddc12a6034d01fe8201c0c160337004380f2c03aa08f906bf4081e02fe015d06cb8057c12f20d85005f835440d2e08fd0064807a40632015501298186c05be02dd010783654032e06c704098201c1afe0d79013f80aac040e060b0622821bc1b1d020f80af825e41b0a00bf06a881a5c11fa00c900f480c6402aa025302fe8172405be02dd02b680a4c0b7a020706278363c09de0d87027380f4c188605f28103c07a417420b9b03fb825fc102201bb0101c024c0315017f80ae8365c02be097906c2802fc1aa20697047e8032403d203190129828fc0bfa05c9016e8271c0406017f06c680e44071a0d8f06c581e2418be0d9502b680a4c0b7a0b17062782ae41a120ba08101c057c1b2e09c700ae825e41b0a00bf06a881a5c11fa00c900f480c6402aa025302e4810dc05ba079103c7835e4100e07fd035e836240686050902878074c0b7a0b1704ac82e6c032e018b0627836540136009f06c78109409de03d306c34074e04a60d81069b834540052056d02b3815cc1b2a045b02328065c163a085500c58014c0045019785cd82d84173d017f86c2823f404a60d81069b834540052050b02888144c1b12094d04b782c74162e085500b4816f402ef002302b3815cc09c5015d86cb8057c1b0a00bf06a881a5c11fa00c900f48055404a60a3f04bc80b8c05be02dd06c0834dc1a2a079303c7800a4070e059f02c6816140b12058f06c6835f40e1608690432821dc10f6087d06bf821540316018f0158809fc011600930029808840432002300bf8080c02ee01f90084809ec032e01c100ae8271c0a2601d306c482444129a077700fac1aec134d015d86cb835440d2e061b01708183403b2071706678363c0f1207348064c057c1b0a00bf06a881a5c11fa0a3f04bc8186c0f22078d069c8345c1aee080d0064801e40d7e06cd035581abc1b0e032b01c880e641b1a0d8b00fa8083c1b2e086f00ae835e41fd60fbf05b882e1c170a096d03f88205412320d7f01e580a140c1605a502cf816340b1e0d7d038e81c2c120a06f50378827540ea2020705418283202bb015f006481afc06560d77040681aac0d5e0d8701078365c10de039106c6802fc1aa20697047e8094c12f2061b02e481e440f1a0d39068b805740566058d03058271c0a260d8907ec82534162e0b8d04d383d4c0fe20a97055083d841b29015d80af802fc1aa20697047e8078c019206bf0195835dc101a06ab03578361c041e0d97043780e441b1a06cd0129828fc0c3605c9016e836041a6e0d150014835f41726070b01f1805a41f8a0d7f05f780f2c02ba05bd02b3815cc10aa002302328182c0c1e04c30445c144408b5086f81c88363412f203fd0201836241fb2094d042fc2e1c134d085580ad80f7e00b2018a80aec02fc019206cd06a8828fc0d2e032b01c8836341afa070b07e282fbc07c60d7f016e8057c11fa01e30129835dc101a0b9300b480e641b16071d037881bd40d5606af06c38083c1b2e007902fe810dc05c60d81069b834540f22078d00148167c0b0a058902c781c5c07be0d95062282d340fe20285010c8081c02ba015b041ac142c1ffd04e382328116a07bf014b01ab80a0c07a6021f010c8109402ba0c450687817da041f039906c580e441b1a06cd00af802fc1aa20697047e8094c147e097902fe8172405ba079303c7830d4170207f9061d830fc1b2a01e306bf815b4050603d302fb80c640b7a05f305ee825fc097a04e3018982e7c163a020f06be81c740e1606f104328240411c9020f80f18094c02d20d81069b834540052016707e08063c08ca015b0011407d61b0a032b01c88363407320d77006481abc1b0e06cd00af82034017e0d51034b823f404a60a3f04bc8186c0bfa02e5016e807d403de031901ef81cbc01ba070b0387835f41f5a072106cb81fe402ce023900c7808fc0b3e020f07de82e7412fe0b4d0237836520ff30d7905b483faa0e430d7d02c6808e402ce0d7907f582dc416da0b6906c48180e07fa060a81efc057c12f20d85005f835440d2e08fd051f803240656039101cc807d403de031906c5836341aee06af06c381aac0d9a06bf003c8203404a6061b02fe8172405ba079103c680a8c07be0d97030182d340fe20b9905ce82364118e0285058e82c5c138e08a7038e81c2c0dea072101038167c0796060b01fe8100c1b12094d04ba81dfe13aa0a0e81e5c0ac405560fbe8103c365c03de014b01ab8094c0c3605c9021b80b8c05aa0d81069b834540f26078f0014816f4043e021902c6816140b1e015b043280ac40e2e060d013d807e40406020702128008c07aa03cb00298040c00f600a68390c34e41a2e101a838bc363407fa040306c481c46129a0a088301c1a5c11fa025303c981e3c1b2a056d014180f4c0be6097f018982e64106a0b1d058b8229c11ca0f5302de81c2c102a05e982c78219207bf02a306c6835dc101a0d51034b823f404a603df02f4836540ada028301e9817cc062608350472417a61b1a0d770406835440d2e08fd03c881e341a720d1705a681fc4173208d9058e82c5c0bd1) (ReplayFast.packedGroup 2 0x8fd0064807a402aa0253051f825e40b92034b016e836041a6e0d1500148365c02ba017f010382c74162e085500c58063c0b7a008b00498026c013e005301b7815b40af2056702b98008c1b160d9500d480be40606046502ef806bc07220d8d017980d0c12ea02f704a68254c1b1203fd018740d0e1b0e0d8d06c282c5c1aa20697047e828fc065e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc900f480c6402aa025302e480b8405ba039101fe836341b120b6704a683f64134e0b17004381b1c0d7a05bd06bc8076402d6019900e94057602be0d85005f835440d2e) (ReplayFast.packedGroup 0 0x17f86a881a5c11fa))))
def a7 : List (Nat × Nat) := [(100,0x14105182000f206802c812006a02c), (174,0x14107f028c1000790340164090035), (187,0x1e40ea06a033010806a022009002800c004), (191,0x14107f83c41bc0d0064828c10007f03c81d80dc068030817c0b204801f00d404e018), (203,0x3f41e20ee0740340160070), (233,0x12807883b81a00c9058028c0f207503801a80d006601a80c0052024), (250,0x3b81bc0d0067831813e04e), (257,0x9402a00d003801800a404800d), (263,0x14107f03bc1d00c9063828c10007903b01b80c2059), (272,0x7203501980c506102100aa04d), (322,0x6a033018a0a3), (384,0xa303180ac048023810804e006), (405,0x2580ac02e813409603001680a804800c), (416,0x78833c17c0b005782a814c02e), (485,0x1600a304701fc08203f), (495,0x9402a00d003801800a4048005), (625,0x40c0e406a0330190084022), (756,0xbe05b82c814c09603f81e40ee036), (769,0x17e07f02000fe076037018409e03e), (904,0x7b03781b00d7067832412c056), (912,0x2fc13607882d814608d04001fc0f206101f00e0052016), (959,0xde06c035c1aa0c6062825812a056), (1020,0xff078828c11a02e), (1050,0x3f81c80de066032010805e022009002800c004), (1066,0x9402a00d003801a80c0052005), (1071,0x10107883a41bc0d0067831811c04e), (1093,0x16203f81c80de06a032010805e022)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d02cb814461706050f85c6830ca0a170d7703558235c11c504e586bb820340f22078d04f2806e41066093f04a28238c0fe20d87003c825fc06ae04d181e980c8208570d7b03c981e341a720d1705e28212c11ba08c50201c1d44075b09c501d1c298413c9039b86be8361411fa0d7b069c8345c0512038704ba827ec129a09e704f180f6c179605bd02c6816440b0e09eb02f9817dc09ce04e506c38297c14ee0751026883f0414ca05e506cb804241b120351060580e6c085603f702ed40e6e1afa0d81001482dac0976045b02388148c1636051900b380e4e054a023e81c3c24fc128a0d870129c01dc06ae03d30123c139c064101af80af806541b0a00bf06a881a5c11fa00c906bd828fc0de2072d0444835fc03de071d06be809740e6a0b8905f9825e40b9202dd069c8197c1b1e01af062f83654048e0d77012983254187a0d8d055d80dee01a2030383b881c6204a70d7f00f7835f41af6079303c68365c0b1a09c702de815bc0ad2056304258094c1af2080703114094e1b020d37068a800a40a16051100b3805a408b6018f02328055c0045024780af825e4017e0d5100ca83614147e0d8f062f836540d2e08fd0064835ec0de2072d0444835fc03de01af038e835f404ba0b8905f98172405ba0d81069b834540f26078d001482034048e0c3d06cb81634138e05bd02b7815a40ac6084b03118142c0a22016700b48116c031a0465002c8008a048f0d8f00af806541b0a00bf06a881a5c11fa0a3f0064835ec0de2072d012e81cd417e6097902e481e4c0f1a0abb055c81dc41f0608c3042582f2c13ae05bd04ba80e1c03a709ff06c64065601920d7b005f8354402be097902e480e4c0746039b01d6806541b1a0d8f06c5802ac048e078906ba807bc03d20d7f06bb831441112019384648249a019300bf06a88057c12f205fd02e480324072603a301cd80eb4032a0d8d06c78362c0156024703c48317c1aea0d950129807bc03d201b502b6835fc1aee0fdf06288266c124e08d304bf805ae1572015d8535817ca019300bf06a88057c12f205fd06c2828fc0192015d020c8362c02d60d8f03c48317c187a0ab906ca8299414d6056d0149817cc09ce0d8680b5c05ac02be00bf06a883614147e015d020c8362c0d2e08fd0064807a402aa025301c88064c061e01d280c9c057c16d600bf06a883614147e041906c5825e406320697047e80b740326018f004d8027c10220b1d04b6813bc1fb20b9b00cb82e7c128a0d8706c4830f4060501d3805f835441b0a0a3f034b8057402be041906c580e440a120d8d00b582dac12f208fd0064807a4063205c9016f80b740f22078f00b3835e40ff2080703ff81b740ee60903047b81af420160d7f06c4809fc0296035100e9825b409de019705cf825141b0e030386ca825fc11a901d380f48055404a60b1d00c58024c03a604bb00e1c131c038501d38014834dc1a2a016d06c08094c163a085500118147c162e016706bc8201c093601d303958146202d7015f005f835441b0a0a3f00ae810641b160697047e8032403d201550129825e4069602e1016e836041a6e0d150014805ac080601af01c883634061e050901bd8059c02da0d7903fc81b74010e06bd06c480d44066e095304b780c04163a0303042a8008a0a130d8d06a881e4c0f1e0d39068b835f417b6070b038e821940afa06ef0269c242c05f1030f86c681e4c0f1e0d39068b80c3a0833097901c680e641b1a0d8f03c4832520807015f04bc80c641b0a00bf06a881a5c11fa0a3f01a580b740326018f00458027c10220b1d04b7825b4062a0d8f00d781e24187a0285055c8262c1731031581c883f641b1a0d890103c254c066d016b80ae8057c12f20d85005f835440d2e08fd0064807a4063201550129828fc065e02dd010380e64082e041906c5805ac0326018f004982044163a096d0277825141b0e032104bf80c46173e0b8105cc405ae02be0979005f835441b0a0a3f00ae8081c07320d8b01c8836340d2e08fd03c981e3c1a720d1700b580c3e0f02077900bf8059c1afa0bdb0385821940afa02f9848081d4202ff06d90362835e416d20f3480b5c02fc1aa2015f06c281a5c11fa015d04bc828fc040e039106c6805ac02fe039906c58105c019201e900aa8094c0bfa05c9017180b741b020d37068a800a405f20c35061d836540ada029302de817cc17ba04e70272813441b0e03150277811940b3a0b1d01878215402da0022817cc02fc1aa2015f06c281a5c11fa015d04bc828fc040e039106c6805ac02fe0aa701cc8362c083204170064807a4063201550129817f40b92034b019780b8c05c202df016e836041a6e0d1503c881e3c1a720d17001480c44163a085500c58024c00a6002302cd80be40b3e0bdd018780dec02ce040306bc81fe41b0e0b6903ff81b740bce0b9d0619822bc0ee60c01060983054082b010503a840c3e1b1a0d5106be80c3c0b31040380f4805540f22078f01bd8059c1af20b6903ff82e7411ee097f05a8835fc0687027f00dd40c561aa20d81001483f0408b60d7d0187c156c0e16071d018481bd4043902f986c281a5c11fa0d8d00b580be4129a0953018740c4612f20d5106c2828fc040e039106c682a9c07320d8b020c8105c0d2e08fd00f4825b409de094506c3801dc0642097f05cc80dec1afa0bdb0385840540e39030f86c4807a402aa025306c0834dc1a2a0029058e82c5c12c6085500c5816f4011600930029815b40ace0573019d8008c1b2a0465022d80c44097e031502668361c037e0a7505a5805be0d5e099080b5c1e4c0f1e016f00b5835f41af20bdb03858241c10c902f986c6836140d2e08fd00f48055404a60d81069b834540052096f04ba82c74162e093f04a282154031605bd06c38024c00a6056702b980c84004604d302328116c02de0d7d017bc2f6c05e7070b05044081e1b1e0789061e806a6152a0aba80bfc0574017e0d5106c2828fc02be0979020a805fc1b1e078906c8405fe02ba0607020a8182402be097906c2802fc02fd) (ReplayFast.packedGroup 3 0xc5c17ec02ce03c902648302c047e05db02f182c6a02c300bf06a8806541b0a0a3f034b803241af606f1038e835f40e5a088906bf8057c05ca032f01a5810dc0b9205fd04bc82fcc0e6a08fd012e807bc063201af01cc80e441b1a07070387810ac1b2a039b06bb820341f5a0b89030d80b740f22078d00148271409ca03db04e0826ec14be0d8701ab8147c051e083304f1825140a4607ef04bf817cc064205f502cf815a401260071011d8062c02c20209058d4148e1afa080d07d6836340fca072106cb81fe41f7a016705cf808e412c6059705084147e1aee080d06be8361411fa0d7b03c981e440f1a08e3042581fc40e420bcb04eb8365c0b7a))
def a8 : List (Nat × Nat) := [(100,0x50414608003c81a00b2035), (174,0x2f80fc07083741aa08003e81d00d803c), (176,0x14106d83541460a004001e40d0059), (181,0x2f810007e03841b00d5068028010007d03a01b00c003c), (183,0x3b01b80cd065031015a04c), (191,0xff078828c14202e), (197,0x5f026c0ff07e02ec16c0a304001f80fa07403901b00b804b01f00e807003701a00bc052016), (201,0x8003041700b505802b4140040), (202,0x50414608003c81a00b2049), (212,0x8003fc1c20d806802800c005f), (215,0x14106a828c14008003c81a00c0059), (225,0x12c03781b00d603c01800b404800c), (233,0xdf063828c12e056), (259,0x29c0d7067032418e06e02f014009e00e), (291,0x14c06601f40b8050026811005a00c), (297,0x53019807d030813408802d), (377,0x7b03781b00d706302dc132056), (379,0x7f83781b00d706302dc132056), (380,0x7f836817e0b704f027012408a), (385,0x37c1ac0b604b824810c016), (391,0x1fe0f106c03541460a104c8158052027), (392,0x3fc1e20ec0740340160070), (394,0x14e07403401920c705181e40dc06102f01640a000e), (417,0x12c05601b008203501800b404800c), (445,0x6f835816c09704902180ae037), (451,0xa603541920c505181f40c202d), (457,0x13605b010407003701900bc04c016), (461,0x5f02f01600a7053026c0f807883601ae0d506802d814609e04b825011008003e81e40e0068030815009004101c00d005a016), (465,0x7e83d01b60d806a8348128054), (470,0x7e83d01b60d806b8354128054), (513,0x7e83d01b00d706a82e813c09c04a0248114054), (522,0x1b40ba04f024811401d), (524,0x7f83c41b00a304c81e40b2055), (533,0xfd06c035c1aa0a304f02500a8034), (616,0x14c06601f40d8061028013408800c), (617,0x3fc1b40bf05b827012408a), (626,0x5301e20dc06c03541a40c905c82d414609403e81840a802c), (644,0xff06c03541460a0044015806c018), (645,0xb5058028c13a02c), (647,0xff07d03d81e20ee07683a41bc07e), (648,0x7f83e81ec0f107683a41bc07e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97902fe80b8c074e04ef06a88361c0d2e06f5047e825bc12da0953011f8095404ba02b5061a830fc1b2a0d7f01e980c4c061f028302f940ad6017e015f018583614074e0d51034b823f4095a0979058f813bc1b0e035707ec836240696032f06cb8031c07fa019705ba80c541b2a051301c383fac11c5025d805f8057c06160d8501d3835440d2e08fd0256825e4163e04ef06c38169c0bfa02b500638065c04b9029b814d817ca056b0c3505c0809761b2a0b9f01e980a6c1a0d0255805f80c2c1b0a015f058f825e4074e0d51034b825b4128a08fd0256825bc09de0d8701ab83f641b12039102d3817f40696032f0170812d4173200c704bf8142416d60b6906bc8078c010a0167019b8075c082e02a50190835fc00f2007707dc8179a04970109045e408fe1026080d06bf835dc041f015500edc09fc043100c786cb8057c017e030b06c282c7c0b4209c701074030e018e00c301d380e641aa206f106c54031e0dda06f706a880e7c1b1500c380af825e41b1e0c95006082124108200c3041c802fc06160d85058f816840b4e05fd069c8345c018e0a83054382a341516075106c48076c0de20c5f06a880e7c10c60a5b01a68063c0d8606cb036a81a640d6608e306ba829ac03d20077055c8274c04130c5106bf4063e1b0a086306c78317c1b2a010906cb8186c0f260791047e825b413b20ab906288063c1afd01db86c2834e40cae0d8b037e80e7c0d2e072f00cac27fc12dd00c780af825e41b1e0c9506cb80304109208410061820e4017e030b06c282c7c0b4e05fd01ba836041a6e0d39032b800a415820abb0622831441b2a0d7f01418031c1b1606fd01c680e7c07ce06970397817cc0bee08fd04b7825b413f60477025e817440baa04a501428116c1282047301b080daa018f0d9506c78361413b60a6b04ec8296c0be6096d036a80c4a018300bf0185836140b4205a702d78057c12f2061b02fe81e4c0f1a0d7b00608362c0de20705037b83544074e039506c78031c0d8606cb036981b540d320a5b062f832541b2a0d9700ca82144117e0d7f047080f2c035e0ac105358055c0be501af869c8345c15060a8b04c3820540ea1019586ba806d4095a0d8f064a81bc41aa20863037b82c7c106208e3003b806bc150e0d8901a680652035f0d7500da8363c0de20d510560827441219019586cb8186c1a720d17054182a341516075100b8835fc18a20873025a824ac1afa09c700b0c0ad40c1500c786bd803041b1606f106a880e9c1b1e015f005f80c2c1b0a086301ca81bdc0e0a06f9058f816840b4e05b102d7825e40c3605fd016b81e4c0f220d39068b823f412de096d03e183fe4094a04a904ec827541b120d87006580634018e083100b08317c192a0ac1055c836541b2e0a83054682a2c18a2075106bf80424031f01ef00c78184c0c1605d90158822f2031f0d9701a6814540a260d7907f58201c11c6007700b8405861062034d03788354410c6061b016a80024159600a9036281b340db2078b0471835fc03d2007700538021416ea0d7900bf83efc16e20d9701588182c151a0a0d042982f8a018f00cb06a8835ec0f26078d042880584015200c70071405861b1e0d39068b83254158208bf06cb82a0c13fa0a8b06bf81d440e72081501538261a018f0d8f036281b640f160d7f04708031c15060a89079f8365c079609868063c363c1a6e0d15000482b2c0f26078f056182834188a0c3d05f1836541b2e016102f9817e407d605d702ec83e2c08d203cd008182964018e0f3f0436406361b0e0d8905688360c1a2e098480b0c1b640d9a015784bf8033609ce071e8065c363c1aa209ff0560802a401c600c980668032c1af900c186bd8057c017e030b06c282c7c0b4e05b104bc817f406ea0d81069b8002414aa038d01cf80e641aa20d8f034b81bc40e0206f3020c81e2411fa096f04b681cbc1b2e04a50254827fc13f60285055d82b0412820a7106228314406d60d9505e8835fc051e05f702e8817541f16047301b0402fe02be097902e4802fc1aa200c906bd806541b0a0a3f034b823f401820d8b01c680e6406de041906c68363c1b2e078900ab81c040e5e070b0186835f402b3024b03954055e1aa20d8f03c4836140d2e08fd008681cd40e5a0d7d0186809740e5500c180af806541b0a00bf06a881a5c11fa0a3f0064835ec12f205fd02e4810dc0696032f017280b8405ba02d9000482b2c0f26079103c6834e41a2e0bf3037880584015206cd036c81e240f02077903c38363c1afe039101cc8095403de0d8d018c810ac1b2a015901478043401820d7703f78230c12fe0b5103a88361c138a035701e9810940be60a9b02cf815bc109a09e3044681c94128a0a0d019082f8c0126030f00c6403061aa20d7b06c281a5c0de2010d03bc810ac1b2a078706bf81e241b1e0781036c81b1401520d39068b80e1c035e073104198278c138a0751079f8042401820fbe8086c1c2c018b08770398403061b1e0d8506a881a5c1af606f1021583654070e097504a68362406a208fd00f78095412da0b1d00b480a3c1b020d37068a800a41afa016700c78063402ae0093001180314021a00c100d781cc4106609e101ed81094024a03f701ff8040a035f0d7b0378810ac1b2a0d85034b823f404aa0bf3038780e6a02b30d9506c6836140d2e08fd03c3835fc03de025503c48363c0db206cd06bd81bc417e60d81069b8345400120a5503c981e3400520bd104718212c10ee088d01c382f2c1afa097502de83eb4129a058d02c88161c1b120d9700bf80c3c02d2008500c78056402ae002302328116c0a1a018b80cc8076a02c300bf06a8803241af606f105f98057c032a0d85034b823f4147e0979030d817f40b92043701a580cbc05ca079303c881e341a720d17039a81cb40e3a025d0444835f41afe01ef018c806bc0722039906c681c1c0e1e042b06ca80e6c1aee080d07d68142c02c2075100848230c11c6084b03f8801e40d5e072105e5825fc1b0e0d9702de80d5c07a607f902c38062c0645) (ReplayFast.packedGroup 2 0x79303c7834e41a2e0657037f808640d2e047d04b7825b4129a09d906c482b04151a09ff04fe82a0c15160a0103a88063c035e08150153821941af9018f805f80c2c1b0a015f058f825e412da093f06c38277c11fa04a506c78317c1b2a0d9702d08169c0bfa031300c7817e40762047507c540976018600c100af802fc06160d85058f8169c0b5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d9055c808fc18a2018f06bf40a9e016e06f506a84063e0182015f04bc8030c1f92025d06c78317c1b2a0283064a8365c017e030b06c282c7c0b4205a702d78186c05c6) (ReplayFast.packedGroup 0 0x18f812e8363c054e06ff034b823f412da))))
def a9 : List (Nat × Nat) := [(95,0x2820a304001e40d0059), (96,0x14106c035c14609504001e40b2034), (97,0x2820d806b82d41460a004a82000f2059), (98,0x6c02dc16a09904b0250110018), (99,0x14107f03bc18e0a304001e40c2059), (100,0x51825c032017), (101,0x11806e03601ae0d0063828c13009703000e0028008), (102,0x3b01600a304601f40da04d), (134,0x6c035c16e0b504c8250110018), (171,0x3c41600a304601f40da04d), (172,0x17807c02000fe07903a01a006e029), (176,0x17e07f02fc10007f03b01b80bc037), (197,0x12e03701ac07c03001780b404c00e), (198,0x6703301960a3), (199,0x5042680f107403601ae0d506803241680a3050027012a09204202000f207402c8120070035), (202,0xe806f83601ae0d0064825c110048), (215,0xbf03f81e20e106f835c17a0a304e02000ec03e), (237,0x13405a01d008203801a80b4048014), (260,0x1010788384146040), (263,0x13405a01d008203801a80b4052014), (287,0x2680f105a02c414607401c00d4052014), (293,0x1f40be05e02ec1640aa), (298,0x14108003601aa0b00518280100079030816408c035), (302,0x5041b00d706a828c14009504001e40c2059), (333,0x17c07e02f410007d03a01b00b8035), (339,0xd5051825406a015), (346,0xa083f81aa0c706282f01600a304001e40c2059), (391,0x17c07e02000fa0740360170082035)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1058f825e4019e0d51034b825b412de00b7018c816840b5e05fd019780b940f12072d039a81c741afa016b049f8038c1b0e0d77040682d341f5a0d9500c7827fc03120925044482aec05460d7a80c7c35f41a72065f06c6803440e32023903b681dbc02ce0fbe80c4c35dc101a030b06c280304163e0979034b825b4127e0d8704a2835f40f12096f018c816840b6205af04a681c3c0e0e09ff04fd836240472034d00c48229c031e0a6b07c180c8411860191803c8238a031f00c104bc82b04073204e480b5c362c050a038d01cc8262c1b1a013984ff82b0201c700bf018583614018200cf06a881a5c016e0789038e81cd402be0b1f04bc825b412de05a702fe80cbc01c60d95053383114158a099f00e94038e127e0d7d04bf82b4414aa0d39032f80e1c05120c5f02f982d7414d6080d03f482b040dba077504ff81c6401a20d8c8067c02fc06160d850060802dc02be0319025481294095a0b1f02d3825e40bfa02d5056882954074e039501cf8218c1b1e0d8d06c58033c01c60c5f06ca805ac12fe018f06bf8051c05120139036581fa41ff20b5c80c7c25fc1b1e0c5f06ca832541b2e0ad10565829540f260791069c8345c10260c51025a82ae4157609c70534826ec14d60a65054382a2c16ee075102f9817ec16ba08e900e2805c60bb2024a80b5c0e9c1b1e015f005f80c2c1b0a031904bc805ac1afe08130628812da02d7015f04bc80e9c1b1e00bf0185836140182039f06c58038c18be0d9501ca83634192a0d97018c8033c03d20863005b812a4094a04ad058f816840b4e061b02fe80cbc05aa01470144804e400f206bf036581b3c0796096d03e183fe4173e094506c48361c138e034d02738182c014e015b819980c9202730d8f06c58317c1b2a0c9506cb83614063201e9069b8345418b604eb003b817e40be603bd02eb83e2c14d603eb023482b0402060a8706c480d34010600a68071c057c017e030b06c280c64019e01e901cf8362c074e0d8f043180304163e05a104bc8186c065e02d5005481b140d9a06d3036c80a84200e078b04b6836241b0e0d7f04a280d3400ee00a7004282dd41af2017f07df82dc41b2e02b1030580ccc064a097f0275812dc188a0d948067c0e7c1b16039506c680e9c1b1e015f005f80c2c1b0a0863006080c64163e05a704bc817f4069602d503c881e341aee080d006781b340da602a1080381e2c0fde08e304b7836241b0e0d7f04bf82d3412a601ef06ca80a3c0be60a6b02e982b0c187a0b8506cb82dd4027100cf80af835dc101a039f06c580e541b1a03a706c7802fc06160d850060802dc163e05a102d3816c412f2061b0004829540f22078f03c68325418be0d970067804140dd2073d0355829a40a16076b03f782ae415820bcf046782e14150e0a8d04f2835fc1efe0d8904fa8261c0c16096f04888144c0d8607fc8067c057c12f203a706c7802fc06160d85006080e7c1b160c5f06ca80e541b1a0c9506cb835dc101a00b7018c812a4094a05a102d38186c0bfa0d37068a81e440f1a00cf00718316c0fde097f00ad835fc051e05f902f9817540bae0f8b053580fac08d20ac1008180abc035d015b862f8234c18a2016a80aac29ac1571013981a68051c03de028f0053817e40be6031f019d81814067900e380af825e4074e0d8f005f80c2c1b0a00c101ca83634192a0d97040680e7c1b160863018c812b4163e05a1030d80cbc05aa0079035f81b2c0d5e07e500da825b40f860d87025b82e7c128a0d8906288271c069a0d7f00a380f2c014e01af03058036615820333053580c9a019f015f04bc80e9c1b1e00bf0185836140182039506c6832541aee080d01cf8362c10c60319058f80cbc0f22078d069c8345c11c607f1003c81afc0d9606af04bf806d412da07c306c3825141b12034d0190829ac15720ac1062882a3415060a8b06bf805c40ea100c181d7828fc1aa100b7805f8057c06160d85018c812a4094a04ad058f8169c0b5e097902fe80b8c05b60d81069b834540f22078d0014802dc1b1a039501c880e341aa20d8f06c581a5c0de206ef037a81e2418be096f04b6835ec047e0d95049f827641b0e099f056083144187a0d7f06cb80a0c081a0219010f8055402b60d7700608238c0fe20313035f82e140be605f901e583cd407d603cd02e88175c1f160d0f0232811a400460103003e8033c020e00d3809e804e2018308e503a280014155609a104d182e7c017b07e5036e402de02be00bf01858361406320b1f02d3825e40bfa079103c6834e40cae00c1005b825b4017a015506bb820340186018f03668401c0fde08e306c380a14169a084102f380a9c1b2a03d3080481bfa017b00c1005f8169c0b5e015f017181e440f1a00bd06bb820340186018f036681fbc11c60b4d042083654036e0fc90065c0a9c043100c383ac81d6c11c500bd80608057c017e030b06c280c640b4e05af0171802f4054e00cb036c8030c047d00bd805f80c2c1b0a015f058f825e4016e096d00608169c0b5e02e306c580a14073200bd08038363c0186018f010c81d7404fe0209055c4032e02be00bf018583614063201e904bc82c7c016e096f04a68362412da00c102d3816bc05c602dd016b80b5405a60d81069b834540cae00290153824fc128a09d906c3801dc069a025d041c8030c0de200dd005483544074e039504318363c01960191001e8038c014e078b00258020c1afe0023013f80364044a0231006940976017e030b06c28057c163e0979005b825b4127e0d87003b80304054e031900f48169c0b5e02e3069c8195c04320295013f835fc04ba018f03c381bfa04bb00bf01858361402be0b1f04bc802dc12da093f06c380b540eb20783037781b7404ba06c106a8402de0182015f005f80c2c1b0a031902d3816bc12f202e3036581b4c0daa069700618063c1aa2075b01d380e7c016e08e306c78362c02aa0c5f010c80a4c1b29031986ba81a6411f9018f80618030402be00bf018583614163e05a702d7825e405c60d39032b8063c1f91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x387003b8365406420b61020b806bc096a01d3836c8201c0e6a071d06bc81c3c1afa01c580b3806d6054a023880d7c057c12f200bf018583614163e04ef06c380d5c1fb20d8900608033c1aa2069704b780d2c018e0b6b05b480c54010a0d7880c4c361c06ae097f06bb82034169a0d9501e9817cc0642028f00c84038e02be097f005f80c2c1b0a) (ReplayFast.packedGroup 1 0x71c25b4016e03190256816840b4e05af02fe80cbc05ca097f00718363c072203990277836341b160d8704a280d5c0312))))
def a10 : List (Nat × Nat) := [(91,0x5041b00a304a82000f2059), (94,0x76834017a0b0056828011c088), (96,0xd9064828c0f2059), (97,0xb0051827412a02c), (101,0x2680d505a028c12a07401e00e006a024), (103,0x2820a304001e40b2019), (105,0x8f02780bc04101f007c02c00e), (108,0xa603841bc0d806a83401980a0030017c0a004f026811001e00c), (113,0x14107883b41d00d8068032414609904402000f206902c8120082018), (156,0xe106e03601ae0d0063828012e060), (170,0x8003841b00d506802800c005d), (173,0x2980cc036017c0a004f026811001e00c), (181,0x7683841b00d4068031c18a0a3050025c0f2059), (184,0x5f02f01760b205501fc0fa07b), (199,0x26c0d605b02c014609703b00f8070029), (200,0xbc058028c05800d), (218,0x13605b01d808203801b80bc04c016), (226,0x13605b01d808203801b80bc052016), (233,0x26c0f106c035c1620a304c825011007602080e0052018), (396,0x788324146028)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59002b8016c00c6002501288356c06ea0df7044b80b4a06eb0dfb06ad80a44013a009b003180dd404720385070280e5606d6063f01c4c151c059d0385840882c740f79037586fd808040522079300828027c013a009b00498022c00c60897045080b341c0e02d9017180d2c0a8e0125010c815d40ada057906ff8382414520a7901b58204413720b1d04b681f0412de094304a7825440f460dfd070081f740fc60cef019b8101c18320b9906078382a06d7009f004e8381405eb063f0299409460002065b010080a440f2606e30082800ac005a0059002b8016c013e009d004d8024c01160063001280044103e082101288358405ea0d5d0407821e40f8a07bd03d482c74164607a3056a835b41ade01b303ee81f8c0fc20537029f815140a960125010c80acc19d6056d02bc81a241ae206b1010681d4205eb0057002d83584103e065b010080a440dc601050015800b4013e009d004d8024c01160063000880bd410b2087f043c835bc059a02d9017180d2c024a021902ba815b41ace0d71053c80c8c064a0689036481ac40d6e075106b280cdc067a0d6904e280d8e142a0a0a819ec1024080e03f906b9835ac06670c37055e40c96129e095106b2835a4066e040901fc835ac136e0a23056040c8e0d8a06db03448253c12a20d6506b480cdc0812040701fc835cc1ad60c37051182b0a05eb0057002d835840f2606e3001680164013e009d004d8018c004a0283017a82044101e0d6d018fc0b34062b063f0185c151c0a6502f583c981f140f7a07a9058e81e8c1ada0ce700d9814dc05cb05470166409461042081f00008196c040207930371804140056002d002c8015c00b6009f004e8026c00c600250008821f4052a02dd036281b640f120779034481f140f7a075103d481e8c15aa01b303ee81f8c04a20e0f070c82c741646094f04a88386c1c3a0e13070b814dc0c7a03f901c880ad60a9a04228128c06cc0402029103c981b8c020a002b00168016c013e009d004d8024c059a0283016c80b8c0a8e0125010c833ac0ada05790106838f4163a0537072f40836180e0c188105c015c01ce0011000a80094035e00d701028005c01da01f903c981b8c06ca02690082800ac00b2006301068082c04a202d5015a80b6c03a6089b016e8061203a7079303718074a05bb0787014a40b6e0f2606e3016bc38341a460660816ac354c1b3e0da1043d80b4a056b06e300128015c035e002b003180ad41ab60df7045180b4e0f0e0293839b80a4c0e5d02b583c981b8c004a005700d7800b400b2005b004f802740116006300088220404be02af06b083574101e07c503de81ea4163a0b2303d1835b4036607dd03f0814dc0a9605cf015981a240d8a06b70493824c41aca0cf1043080cdc0b7e0ced067480de414120d688159c19fc129e095104b2835941ad206dd019b81e2c07f20d6a8157c00ac00b20057002d8027c01160063001280044052a06c5036c81e1c0f12068903de8383c1c32094f04a882c7416460e13070b8386c07f20391031e80cdc0b9605be8128c08340522079303718041401de002b002c8015c00b6009f004e8026c0126008b0031800940032001500088093c04a20239040f808ec04ba06610141836941aa60db3051d81cbc0e6206c503c381e240ef206fb0344836bc0ea2094f04a8836a41b5a03f9019b80d1406960389009280b2407a2041b01c280a96139603628141c018c00b60057002c808ec004a025d0330800b4013e009d00458004405060d6106b782c8c0f7a07bf0363800340fb20811034481e8c1ada094f04a882ba41aca0d6904b6828c41ad603f9032480cdc0a9605328141c018c00b60057002c808ec004a025d0330808e40056002d004f802740136008b000880a540db2078703c481f140f7a07a903d1806cc054606c5034480a3c050502a3871d838dc16320e39029b8192405430547016440a3e129e028e814ac1cdc05de0293838181bea051f06d903c481f140f7a07a9058e82c8c0f460e5d07238395c0366064901fc814c40513054b019b40a0e04760239013f838d41c760a2105c882f540e62078703bc8219c0df6075102be8244204ff0951010f8394204bb08b7045c838bc1c460d5f06d1828ec04ab0b2304b8408ee1a260d1906928087c1a61023986ad8367c1bf60e07010fc28ec1646072f0104c1b640f7901af8370806bc0e1a071306a88074e1abe0d130330406be1bf20d7d06ad81c2402d9018983c78061c1b460d19069d8367c0f6e066080c3c1e3c0f6607b100c2c37e402db0d2106a18198202d70dff03d8836aa02cf06f100afc22240e5900e386bc8204c16d208f7005b4033e02ce02b30289802fe047206190305402de0f22078f0255400f602be0979005f80c2c1b0a0b1f0060802dc019e0d51034b825bc12da003d06bf8204c0f0e072d039a81c7411120d7b00718254c02d60d8f01cc8362c04aa091f061f80ad202d700bf0185836140182015f04bc82c7c019e0d51034b825bc016e003d06bf81e1c0e6a071d0071827fc12a6072d0444835ec1026096d018c812b418a20b99055d8095402d500e386be825e41a72065f06c680e4401a20d8f038c83144018f0771055d400f6017e030b06c28033c1aa206970060802dc02be031902d0816bc05ca00c706c781e240e6a071d06be800f4100e018906bc8363402ce02a5005dc03440471003d805f80c2c1b0a00c10067835440d2e00b700638363c0f12071d06be81cd401c6015f058f825e412da096f018c812a4094a04ad02d0816bc0c3602e50169836041a6e0d15032b800a4096e0b9f07d683114187a018f07e6836541b2e094d050381c3c0baa05d707c58271c1b120239011d8119408d20471023a8182c030e018500b68008c163603b1020780bd40176003d00368040a018f00e3005f80c2c1b0a00c100af825e4163e00cf06a881a5c12de00b7018c812b40b4205af017280e441b1a0189025b82e7c170200c680c4c074c1aa100e3805f80c2c1b0a00c100af82c7c12f200cf06a881a5c01c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2cd036c8151c0f8a07bd01ed81ea4036607a281f3c1e4c0dc60e2306928198207b7009f004e814dc07a70e2d06978198204a30201014881b8c020a002b00168016400ae005b004f802740136009300458018c004a00110128836941aa60d9f016a80e7c052606c503c381e240d1202cd06d780f36129e095101a580ebe1b520dad01d3c0fe4066d039f86d2804141106087b06d980b3405b202e301a5804940432057502b6815e41b560db50514829e405a60789039380e6e1b5e09e101ea824fc1b4d02d3853c8369405a6094f04a8836a41b5a033702048101c07f20db706d780dd6186e0abe8169c36940d1206c904b7825d415b60b2d049f8369c07aa0c5f06d740946040206e30082800ac005a) (ReplayFast.packedGroup 1 0x100c00ac005a0059002d80a4404160201012880f9c030a02db06d1834640cc102db80e981e4c0dc6009d004d8018c10fa02dd014a80e1405b6))))
def a11 : List (Nat × Nat) := [(30,0x14105182000f2059), (91,0xee05f02c014602e), (93,0x13605b025c0ec05701f00e006e026), (95,0x7f02d810007f03b01b80bc03e01c00dc04c016), (99,0x8003841b00d0050027c12e060), (103,0x7f02d810007f03b017809e03801b80bc052016), (113,0xff078830414602e), (175,0x6c030416a0a004c8250110018), (179,0x6c03541820b50500264110018), (181,0x1a80a702a00d8050027), (182,0x1840b60510218108036), (194,0xb60510218108036), (195,0xa9053821006c027), (196,0xa704200d8050027), (215,0x9704200d8030017), (233,0xb304c0218108018), (256,0xe605982b814c0a204e025812408403b01c80dc06802300f806c03501980b405601d00c005c012005), (260,0x3a01700a90530284110028), (262,0x7e83d01d80eb06e036c17807c), (271,0x1f20c905c02a414c09904b0220050018), (284,0x1700b6053025811007802400d8050018), (285,0xb8053025811608803c0120050018), (298,0x7c83601920c606202a4110048), (302,0x18608803c0120050018), (319,0xc906382e01520a604c825811008703c0158050018), (321,0x1740b805a02b81520a6051027012c09203c01b80d004602080f807803601680ac012005), (324,0xb883380dc05e028013c08c00e), (327,0xc906382e01680a90530288142099044021c10807803701a00ae050023010406002d01580a004800e), (329,0x2e01680a004e026412c0920440210030014), (330,0xb805b82d01520a004e026412c0920440210030014), (336,0xb8830010004101f00f0060020), (337,0x7483801900c005481e00dc06c034014009004101f00f0060020), (338,0x15206d83540e405a02a014c084012), (343,0x2e016e0b4054829813809904b024810e07903b01d00dc0680230100012005), (345,0x5381d20c90638304160098046022010e06e028011803000e), (346,0xb8838010006102f01600a0020), (361,0x29c0fd07c03981b00d50540298140096044021c0dc06802e8140090046014007401c006), (362,0x5a02a0138096049022010804001b00a0030014), (363,0x1800a20490218108040), (365,0x1920b705a02cc1520a604e025810c08403701a007c03c01c00b40560280120060028009), (366,0xc105c02dc1680a904e026412c0920440210030014), (370,0xb8830008203e01e00e0060020), (378,0x17007801e40e206e0340140082030), (389,0xa083c010007103701a00a0030), (394,0x14107801e40e206e0340140082030), (399,0xf006001e40e206e034014008203e01e00e0060020), (401,0x14e07e83701aa0c90530284130096044021c0dc050023006001c006), (402,0x14e06e03541920c7050026010e06e028011803000e), (409,0x7f83f41c20de06e0340140060), (414,0xfd06e034014009802f815c09e018), (433,0x7b035c1aa0d2064831812c056), (437,0x17007802d80f206e034010406c009), (442,0x7f83f41c20de06e0360140060), (450,0x3c41920b80548298110028), (452,0xb8820008203e01e00e0060020), (458,0x1e00b603c81c40dc06802080f807803801b00c0040009), (461,0x7a03801b80d806a832415009402e815005001d), (463,0xe605c82dc1680a8053026412c08804381b80d0050024011808203e01e00e006a030014009004001d00a0038018006), (467,0x14e06701b80c2057028013c08c00e), (471,0x29c0d606702a00dc061028011805000e), (486,0x5041920c7054021c0dc061028011805000e), (489,0x1e00a20490218108070)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7106b5835bc177e0a310591815ba03a70057007380044002a002500d78035c076a002b00168016400b6028300e98165e1b460d19069d835d40cc101d3816d8161c035e010500318074c1102023b01278165c09cb02db027280b5e1afe02d6811dc0b6c0b1a025d011d816240cc206df06a7828ec0e61058987af82c8c1b2502db86a88357c1a260d3503304074e0b0e058d0148806bc020a009f004e8026c01260063016d8074a0b0f0df906be805b205b7009b004e8119400c60587016d8103410d2086d02c48165e0dbe0d450277c1e1c0e6d02db80318026c013a046502b180e14044602db02a2821a410da0871027781e1c05ba06df039b413be013e009d0710813bc1c3505918316814ca0b1b0e2306c2834941a8e066082c3c1194070a056302c38103410d2086d0438816240dbe074103a481cdc0f0e091082c4c21c40b1206d903c381de41f7607c5015182444108a074d039881984143a0ad305f24162610e2073701778211414760a1d03e282f94101e0ad30004819840e86074d04884161e044602010238c0b8c1a960d4d032480b3a08cb087d02324074e035e0d5b00e9811c20507029100128015c035e01050015800bc00b2005b004f802740136009300458018c0022065d0141836941aa60d9f0291822140ac60daf01a280b541b42021503c381cdc0e5e06f1051f836ac07a20585809280dc406d1034586a9822140ac60daf00828093c1b660a3b039781b140f0e068904a7825441b520dad01fc80cdc068a034b009280b2407a203d90324818c40c9e0dab06da836c41b6e0bbd058b815be17a60bfa8291c015c00b20d53002d836940cba01050015800b4013a009b00498018c004a039f02b1836bc0a4602d506d081e1c0e6e072f0378828ec147e0dab06d980f440aea012502e1816e20a470d5302b1836bc1b3e010501f38148c0de2082f06d5821a410da087106db80f440c620569809280b64059d056383c4828cc0e5d052386a9804140e6e073103c381e24145202cd06d7836ac0a1b02d901fbc0f44024903e7811180a4c05c60787016640e7e00b20d9f002b8354c0cba01050015800b400b6009f004e8026c0126008b0031800940022087701cf80b520507065d00128015c035e010500158016400b6006301f380a0c1ab608a3011c8093c0a190283832e80a4400ae00e7000880054004a01af006b809a4020a0059002d8018c1102028301fb8097c045202af02528147e09ce0e0e81fbc220400b20057002d8018c0022024f014781034094a0869071d80a8c0db2073701778211417d207be8151c1f140f7a084505f481cc2051f065f032e800ac005a0059002b8016c013e009d004d8022c00c60025000880b74052a06c5036c81e240d1207c503de81ea40f4601b3015180a3c04fd02838440819740cb60291002b8039c002200150012806bc01ae02690082800ac00b2005b004f8027401360093003183584070a0d6d0141821a410da087106b980fdc04be0d5d011481894101e08e70477814cc0f7a0751029f8173c0c420b2300928182c0b7e0379020b835a41ad60a9b050f826dc0f160513852e82b0207ef038506b68093c0c5e0d6f029982c8c0a8e07bd040780b22050700570031801641102005b06b080e141ada065f0148800ac005a009f004e800940506025f06ae808a4101e07c503de81ea4105a07a301fb8086a05070057002d835841102065f032e80a44020a002d002c8026c00c6002500088093c1ade0b2303de81efc0d8e000d0404820b40d1207a301418253c15d208ab06b2825b410ce0a270518828f417a60d6706b5835cc07a206310254c0ff4084d03e7832e80a44004a005700d7804140056002d002c8016c013a009b003180f9c09520d5b06fd811940472038501ca814361bee0509840781e1c0f8a0737042280a4a072b0e05004e8026c07290465844b8223408c904a9832e8015c01ce0011000a80094035e00d702f080ed4020a002b00168016400b6009f004e8026c012600630238821f410d2086d0438812a40a120e0f0272c203c0f0e04e5016e4142610fa065d0015800b400b20057004f8027400c60025000880e14094a0223016e80a540a8a0e21070d81e2409df05330275c18b41c3104a9843e81974020a002b00168016400ae005b004e8026c01260063001280044040204a502548139e101e07870272c1f14095b0845039b412a610e20e3f0082803bc01da02cd016c80b8c0c3601250112812a40f120779071b8244407b206310457812ae0bba06108254c21f40e6e02ef0378821141c6607bf02ba82fa41c7504a5843e812940d8a06d9034481f140f7a084504b381cc2094b087d039b80bbc108a07bf03e2811d612ce0473836381a2208e3010506b08082c070a08690436835b410e20d73023483574101e07bd0591835bc0c4a0533029f815140b9e06210092808940b6e060b02ba80de4082e0d67051580ec208d3038506b680f6c0c5e030a81f3c1974052201050015800b400b20057002d8027401360063001280f9c1ab60dfb0234808e4081a0385011180a4c0a8a078701b5837da08d308970412811961bee041b81668106605c6022281f3c197c0cba02910082800ac005a0059002b8016c013e009d004d8024c00c60025000880f9c10fa040d011180b74052a0201011581b140d9a06d9036d81e24024a068903e281ef41c3207a901ee81e8c1c1e096301ea81f8c081f098f070841036105a082f03e280ffe0db207368100c21f4044602dd010040f9e1ac2020b01c2835b407ce0d5d040781f140f7a07a9041681e8c044603f780d9815140a6d03e781c2835b407b602e302a38088c0a66082d031f81efc16460d6e81edc0e141ada02cf0166818fc101e0d6f0128c2c8c0f79020b843a821e404460d5d0100c0b8c059901ff80e68072c039200ed00738016400ae0025000b800540022023100c4806bc01ae01810102805e40896045f024a8127c094201ff002b8039c002200150012806bc01ae0205000b803b403f207930371804140401) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25014780b74063e0dee82cec21f4111a0ddc81b3c35841ab60d59043a80e141ada028306ae8203c0f8a07bd03cd82c8c1ade0367014f80a7403620d71029b8173c08d2059b82de81666179204168234c35740c4a064106b9823c4125d041782de816dc06de057e81b3c35bc1aba0d6d06ac8356c082e08f104368209c06ce092f036281b340c82068902998152c0565041786b7835b4020a00ef0076835cc0c4a0533029f815040b9e06210092806ec0b7a05b703058184409b204dd01b78105c0bba0d7102bf8304407e103678082820ac104e09270320814cc0a7e054102e780494037605bd02db8136406ce057e8141c21d4070a0d6d0143811a407b60d7302a3814dc0a6604d90324818fc0c9a) (ReplayFast.packedGroup 2 0x172e0c5e0e57072c8396c14760b2305df815ba0b630e55072e8193c0c620a3b059182fdc0b5f0bd307304169e0ac6031f0299839540b42059f81e8828ec0b3d05a5837881cc20b4305bd02db828fc06de059f839881bc41c99031f831f8190c1ca9028f832e800ac00ae009f004e8026c00c6))))
def a12 : List (Nat × Nat) := [(233,0x39815c0a603b01c80dc06a034011807c03601a80c805a02b00e805c012005), (255,0x3301780b405602700e805c012005), (256,0x5b82d015209c04c8258124088042010407c03c01c00d40640300120080030014), (261,0x1720b7054826007c03c01c00d40640300120080030014), (285,0x2e01520a604b022010c08403c0120050018), (296,0x7c83241700b00548298110028), (321,0x32416e0b5054829813008803701a00a004101f00e006002d014008003a018), (327,0x1e00b805b82d01520a604e026412c08703701a008c04101f00f007003401680ac012005), (337,0xf907b82e016a0b0054829813209604400d4050018), (363,0xc00490218108040), (365,0x4c0218108018), (399,0xf007002040f2041), (418,0x6482dc1500a604b022010e06e028011808203e01e00e406a030014008003a01800a0038018006), (435,0x2f41740ae02a414c09804b022010e07603901b80d4068032014009004601f00e006c03401800b4056028012008003a01800a0038018006), (458,0x3c016c07903701a008203e01e00e006c009), (463,0xe605c82a014c09604381b80d004601f00f007003601a8074012005), (493,0x5001920b8054829813008802080f807803801800a0040018), (499,0x2e016809c04c8258124088042010407c03c01c00d40640300120080030014), (507,0x11c04e01840aa03c010007402800c), (511,0x2e016209904b0250110018), (518,0x2e016a0b3054829813209604400d4050018), (519,0x7603701a00c40600230098040), (523,0x1780ba03e01e808003e01e40ec0720340190070034), (524,0xa082d007803801a80c8048014), (525,0x6002d008203e01e00e006a0320180090040014), (562,0xb9054826407c03c01c00d806a0320180090040014), (564,0x1780b805b82c013008103c81c4080018), (568,0x26a0f0070024c08203e01e00e0060020), (569,0x3181620a604b022010e006), (570,0xe906c83241620a604b022010e006), (594,0xc905b82d41520a604c825811008701a80a0030006), (596,0x7f038010007f03b01b80c205c02c013c07c020), (597,0x2fc17a07f03e810007f03e01d80e406e035016807c03a), (598,0xb805a829414009904b022006a018), (626,0x2e016e0a9053027012c092044021810804001a80a0030014), (627,0x3041700b5054829813209604400d4050018), (629,0x1c00c004081fc0e2040), (631,0x30417009904b0250110018), (644,0x1820b8054829813809904b024811008401a80a0030014), (646,0x14104e01840aa03c010007402800c), (649,0x7083781b60d806802800c005d), (655,0xc805c02d41520a604c825811004802000d4050018), (657,0x1cc0a8053025810e07603701a008c03e01e00e006c0350190074012005), (689,0x3841920b804c8258110018), (692,0x4e02000b804101f00f0070030010007402800c), (695,0x8003fc1f20f4074036016e078), (706,0x6a02700e805c02c015408803c010007402800c), (707,0x5b0218108036), (708,0x3241700a905182200f0028), (710,0x640218108048), (712,0x17007801fc0e206e03401840a0030), (715,0x540218108028), (716,0x5e02e80fd07c02d410007c03c81d80ea0720340190070034), (717,0x2f017407e83e016a08003e01e40ec0720340190070034), (718,0xb9054826406c034), (719,0xf907803241700b504c8258110070030817403a018), (720,0xbc03e01e00c905c02d413209604402000f207603801a0070018), (722,0x6c03541700b504c8258110018), (723,0xbc05c01e00c905c02d413209604401e40ec06e03401740a004101c00c003a018), (727,0x1f20f707802dc0fc070), (728,0x3c01c00c905c02dc15209904081e00e0041), (741,0x100070032416e0b5054826410207c03c01c40c0041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f780828378c1c760b2503de81b64101e0737039780b340de20a37016c838cc07ee0e36838bc00040cba0063002c81c3c050e01050015800b4005e0057002d8027c013a009b00498022c004a0011038b82c9c0ac607bd018f81b1c0d9e06d9000682024059e0689039b81cbc052602d9016f80d2c12ae094f04a8825840de2012500dd81bcc09ba04e10390839141c96072581d3839220e4303d101f48263c1c810717838780a1c020a0de3071c812bc0c7e07bd03df80b3c0d9e06d90006820240f3e02d9016f81cdc024a01bb03788137409c20e3304a4838c407d2098e8387c2044164207bc8385c1b840e1e00d10384834ac1c520d8d03304074e050e0059002b8016c013e009d004d8018c004a001102ef816841c460d8502c681c2c0e2e01d282d0c02740136006301c28158c043e031f016780cb40b9205a106f741c5e08c60de302d8820440bca07c503de81ea415aa07170321818a40c6e0647031f838dc1c7e0e3d000782d8c0e330b4505ce41c5e059e05c902de816dc0aca0e330378828bc0e61070b8306816c412aa0b11034481bd60d8e07bc8306c2044161e07bc82efc027c013a009b00318175c070a0563010f839741cae064901964175e1c7605e502ef838dc0b3f0789051b81cba065b009f004e8026c0b3d01d381438041400560059002b8027c013a009b00498018c03a6038502b180c7c059e02d902a381724024a053302d3837ba03a702870082800ac005e0059002b8016c013e009d004d8024c00c60de302d8820440f8a07bd03d481e6c163201d30321818a40c6e0647071b838fc1c7a0789039b81bc4107a084307198160c0dfa0c1d060f8049414da0b4f01968166606420e3082c1c00040cbe023985fe82ffc15a901d3802d8378c050e01050015800b4013a009b004980064002e02cf016c80b7c0b92012500dd816f408fe05f1022d838f40b06059880e6c07fc033201cd00e580724020a00e70015800b400b20057002d8027c013a009b00498018c004a0017000a80044031201af006b8060404d2058100bc810fc0896045f024a8127c094201d30385808e40b1a0587016d821f404760717037a8175c04c6060c837ac21f40ac60385018f81bd20e2f06df037181d040e9207370434821b40f0e0871048841c2e1b4a0d5306cf8367410ee06ed02b1836ac1b5e03d103858368404c607870397828ec147e0db30386818f40c4e0645031a836c41b6e0db50409823c40e2708cb049941c360ac6042102e68181a0e170d5306cf8367410ee056306d781bb41b5603d1008280a1c024a02d9021780a3c0c2b02cf01668190c0f0e0db301f9c28ec0e5d028f81308099407320420811cc197400ae00e7000880054004a01af006b817840b0203f30134804140056002d00178016400b6009f004e8026c0126008b0031808e4051e059d01308098c04ca0287030a837741bf606ed01c28158c1bfe036b070181c1e07a206f7829f804920c2b028702ce806bc020a06f506f181bdc102207c503de82c640c2a0e37037c81e1c059202d902e48049407a203d90719838f40de20bc50398815fc145e05be837cc38dc020a0737017781bc407520e3301e881bba0c2b010503c481cdc05de06f10414820f410860a39050d838cc10d2086d071a821c417ca0e3f059f81be405920c51037e8049406e206150382c0db406fe060a837ec0f9407d20c1d071e41be6020a00ef007680b640c360125030880f940bb906f7871c814cc0a8e02c9040781e1c0f8a07bd017781ea417e20b2e837ac0a1c0b3a010501c28158c043e06c1037681bcc0a66053f02a08151c0b9e012501648203c0f0e07c5039b80bbc0f360829041e8210c147e0a1d00dd821a410da05bf026c821c417ca091d02bf82cfc07a203e9060e839620de70105072a8393407a203990377c0494085e04208376c28a40b4906c1816e837bc0d67030b016440a3e020a0d6106ad8356411020261013180e1404ca028706b6814cc0a7e054102a38152c024a02c9040781f140f7a07a903cd806ec09b204dd0270835c41ac608cb04d8829f4051e0d6b01e88359c06460325049f81a2406cf06bf04c740a3e0002065f032e8196c0f160c4b04998305c183608e7047782ee40ea20c07056a408e60056002d002c8015c00b6009f004e8026c0126008b00318004406ce059d0147837741bf6023901c28158c043e0e050701818f40a6605cf030380a1c0729028f82ce81974020a002b002c8015c00b6009f004e8026c01260063001280a3c0bae060d07078203c0f0e07c503de81cdc05de07a90414820f40de208690493838cc17d20e3b059780e84188e0c510629816dc1c7a0e3702e6818be07b204208306c0e140ac6021f0316817e40c1a06070091806c40b9a05cf029b8386c1caa07870210828fc05dd062d810f8158c070a0e1d072e8395c101e078703e281cdc05de0829041e81bc4147e0a1d0434821b4124e0e4f0728821c40c9603d1030cc39940c2703fb021341836043e038502fc817f60bfa06070304c173c0a65060782de816dc147e036f039781cc40f0e06058378838520bfb056301c2804141c360e55040781e1c0f7a0737059181bc40b420e4d02fdc170c07ed05f982b1817d40c7a06250320838641cb6080f03c3817de11e2092882fac158c070a0e1b072a8203c0f0e064503e281cdc0be7083d04934175e05ba0dde8147c16740056002d002c8015c00b6009f004e8026c01260063014380a3c0bae0e3b02ec838dc0bbe05e584088178e163207bc82efc38e40c92059e82ecc1e24146e02ee82ebc378c050e059d0082816c4102207c503de81e6c163205d5016780b6405be05c90092806ec0b7a05f102cc838f20bab06430314838dc1c7e078902e9c1cdc0ba3082902e5c21a410e2086c82d8c38e40c7e059f818580b3a051f02870082800ac00b20057004f8027401360093003180e140ac6028f02cf80b3c063e05b082cfc158c020a02d902a381724024a05a702d8814cc1caa059f072e416c60b620649031d819340b95) (ReplayFast.packedGroup 3 0x92683ecc1bb40ac6060702e7814cc1caa0e4d03e1c0e640e1907b7814981e1c1bbd05fd82b1817f40f6305f5031e818cc0c820e19072c8203c0f0e079f84658249a0bfb021f01c2817f20a7b010506f18383c101e078703e281ef40e6e072f0378820f417e20e330493824c407420915071f818ac0b6e05c302e781ce4024a029d00d8838f40a7a076b8623838e20e7303d101f2838dc18960e3c80e9c041400560059002b8016c013a009b00498018c004a028700e981c3c07ee071702c682c9c0ac60f5f03de80c7c0db202cf039b81cbc05b206df0381804940a1a072d81e881c9e1c4e0d290330414361a5a0e2b033040fde020a03f705938158c043e07bd06f88395c101e06ed0166814341c9d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x931049383944122a064b030c41f961c1e0e3b040781e1c0f8a07bd039b81cbc17d605f2829ec14f4070a0563010f817f4053e012303ec817d40c7a0641070c8203c0f0e) (ReplayFast.packedGroup 0 0x619810f81bb41cba0e57070e8393c07a2080f03c381f140e6e072f041e828fc143a))))
def a13 : List (Nat × Nat) := [(230,0x3601780b405602700e805c012005), (233,0xb8054829813209603b01b80d406602080f80700340168074012005), (284,0x3fc1fa0fb07303901840a2), (327,0x5802700e005c01840b8055028010407203601a00a0040018), (406,0x1e008003881b80d004101f00f0070009), (435,0x3b01b80d0066831011e04c), (505,0x7c83241700a004c8258110018), (507,0xb8054829813209604401e00d204802080f807803801a00c005002000e806002800c), (646,0x1c00a20490218108060), (670,0xb805a82a414c09904b02200f207603701a00a004802000e006803001680ac05002000e806002800c), (705,0x1fe0fd07d83981c8087), (716,0x14c06603200d805c028012008800c), (719,0x3e41c20b804c8258110018), (720,0x1920b8054829813209603c81d80dc06802080f807803801a00a0030009), (728,0xf006401e40dc068028012008203e01e00e0060020), (741,0x3fc1700b7059029812c036), (744,0xff05c02dc16a0a6052825812a036), (745,0x7f82e016e0b5053029414009904b022006c018), (746,0x3201700b705a829814a09904b0220102079024010406c018), (747,0x6402e01520a604c825811007803701a00a004802080f807803801800a0040018), (748,0x3e41c20b7054826412c018), (751,0x5c02a414c09904b01e00dc068024010407c03c01c00a0030009), (753,0x7c83c41700b00548298110028), (754,0x3e41e20b80548298110028), (761,0x10006082e016a0b0052828012a040), (762,0x1920b805a82a414c09904b02201020790380100050018), (763,0x8003fc1820b805b82c0140040), (764,0x1920b805b82d41520a604c825811008103c8100050018), (765,0x17904e01840aa03c010007402800c), (766,0x3241700b5054829813209604401e40ec06e034014008003c01c00c005002000e806002800c), (770,0x1800b504c82540a8040), (771,0x5e01f00c905c02d413209604402000f20760340100070018), (772,0xbc83c010007103701a00a0030), (774,0x3c41ce0b80548298110028), (777,0x7f038010007f03b01b80c205c02c015c07c020), (778,0xa003241700a804c825811006102080f807803801800a0040018), (780,0x3c01c00c905c02d41520a604c825811007803b01b808003e014008003a018), (790,0x3241700b705a82a414c09904b02200f0076037010007c036014008003a018), (791,0x16007002000fa06102c014004001d), (857,0x78030010007103701a00a004101f00f0060020), (864,0x3c01700b705a02a413809904b024811008404001b80d005002080f80780340180080030014), (886,0x6a83241700b504c8258110018), (887,0x70027010006102e01600a003c010007402800c), (889,0x7803801a808003c81c00a003c010007402800c), (890,0x3a01700a9053023c110028), (891,0xb882700b803c010007402800c), (892,0x7003201700b705a82a414009904b0220100079028012007802000e806002800c), (894,0x10007d03d01900bc02e815409001d), (898,0xbf05501fc0d404001fc0ec06e02e01600ae05502200f802e014), (899,0x17104e01840aa03c010007402800c), (901,0x9904b821006e017), (902,0x3e01920b805a826412c08804001e40ec06803081700b005002000e0040018), (903,0x3c41700a905302200d2028), (905,0x8003f41820be05c02d41600a0), (907,0xb8054829813209604381e40dc06902080f80700340168074012005), (908,0x8003f41e20ee0758340160070), (912,0xec070034018808c02e815409801d), (914,0x5381ac0d406701b80c2054028013c08c00e), (915,0x1a80a20490218108054), (918,0x6a028812408604201840ba01d), (924,0x4041900c102e815409001d), (949,0x2020fd06403040e0048), (975,0x8003f41820b805a82c0140040), (984,0x1c00c905c02d41520a604c825811008103c8100050018), (987,0x5c02d013809904b024811008402000d0030014), (993,0x3e01920b805a826412c08804001e40ec06803081700aa05002000e0040018), (1004,0x7c03c01920b805a826412c08804001e40ec06e03401700a004001c00c0040018), (1010,0xc805c02d41520a604c82581100780240100050018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5370319806cc1ae207a305398214415d2097283eec26dc1ada0b270299814dc18aa0633020f8137409c20d7106b1829cc10a20ab90344825a406cd052d816d835841aa2029104dc82c74080a07e30296835ac07a203d901ee80f541ace0d7106b1824fc0a5f085104b9414b6163a09b906b783574101e0c5105cc82e8c0a5e08a70296806ec0fba0cf5067c824ac157a0c29067b8233e0c160d728297c18cc0a5e062506b8806ec1ae60a7303ce81f74118f0b650462c160c183508a784dc835bc0b7a05b702ba815b4146a041d06b38317c1ae1083786a880a44106e0223017180b34059e080f0492822641ade063f06b6826e4163a040505cc81f8e15c607e303d1420de05220105041b8223c110e040506b780b341ada063f016c80b8c0a8e0535029980494044a04dd026c81384164e057506b1835c40f820d6704d8829f40d9e0b968423c009400ae02db002d835841aa202910015800b400b2009f004e8026c00c60011038a80e1404460d6d01718151407b60d5d040781f140f7a07a9059381e8c0366053683ddc0a44020a002b00168016400ae005b004f802740136009300458018c004a001103858211c112e08a104468088c0456022d017180d240a8a012501668383c1a8a02d7070e81eec114e06c503c481a241c3208c384ab8253c12a208c1870980e9c1c2d07bb80128225c1a8a02d7002d8383c111a002b00168015c013e009d00498022c00c600110363820440f76080903448386c0376095704a78254409ba0e13070b83844066e083101fc83862114f0d45016b835fc1c1e010504528386c114e08bf870c80f4407aa063d070a838440a660a2904d8822f6127e0b2704b64229e136e0a33039a81bec14d60641029982c9c0fc207c08320c19040c7a0ab88452c351405ae0d7f07078041413720b1d020281f84104b0e1901e880f541c2a082507084211e052201050015800b400b20057002d8027c013a009b00498018c004a04e701c28158c043e047104238088c0a8a086f036c81e1c0f7a0e1b070c83874164e063d0299421be0e6e06df01494211e00c60057002c8087c0056009f004e8026c01260845036c81e1c0f7a0e1d0593817f2108b0059002b8018c004a0011039b81cbc0dbe084503df81f1412ce06c7040781a2405ad047180318158c070a0105004e8026c108e0223023880f9a108f006301c280414013e009d004d8024c108e06d903c381ef4059a0b27016c8151c0b9205df02d380492108f0063010f8158c070a009d004d81cdc0e5e0845051f81efc0f8a0b2704078177c059a031f0284c17240b6d04e780828351c09ce050907074139e1a8e0291008280f9c108e0125016c8139c059908478148821bc0db2078703c481f14059a0e37041f82114108e079b016f8186c07a203d901ee80f540e6201bb0719838f41c620a1905ab828b41c6a0c17060c838ec0c8e0c0f0439c3e1c1c7d086f839b81cbc108a06f103e2838cc101e03d10166838dc05c60a370112815d41c7501d38082800ac00b20057002d8027c013a009b00498022c00c6002500088074c1b460d19069d835d41b4a0d5306ce819840e1601b1044481c041b420287016680b6406960125042e81cd40d8a07890344836bc10cb09570430c253c12a203ae842ec28a414660dab01e8836ba03630d53008281bb40ac60dab06d780f440c2a0da103c381cbc14760a3f06d9821340842042f02a680494053e029d00d8836d410a60859829a836c210a7081306238249a109b0da1031e819140c6a0db106da8204c0f3d061586a98158c1b5e010501438049405b2061480e9c04140056002d002c8015c00b6009f004e8026c0126008b003180094002201d306b080b6c1ab200d1038a81e9c111e088706b783574050e02cd016c80d2c0a8e01250202835b40c7e032d029a82c9c09ba04d903e08358c1ae206c7036c8003414fa0851034441c561ac20105004f802740136009300458018c070a084d06b682c9c0f7a06c7036c80034101e080903448357412ae094f014380f6c1aca02d9016f80d2c0676012500dd80c7409b20d6306b8829f410a100d1806881c541ad1085184ab8253c12a20d6506b480cf4066d084d803183584070a0d6d004f8027401360093031d83574101e07c503de81e6c16460d6f032680a7c053a012300d8835c40a6e054d0425835ac0c7a0425021080de41ad2095101fe81c540d1103fd86ae81b140d6e0931049383594122a03fd06b94212e0f160c4b0493419361ade0d6d06b0804140c9a0d6b031e814cc0a7e05cf0092816dc07a203d501d480e441ace0d6306b482126127e09b10420c254412e9064d86b7835741ada078b0326818cc18aa079f06b8419360f1609b706b7835b4020a0533029f815040b9e012500dd816dc09ba04d9051a810741ac60d71053e83fca0c770d6d014380cb40c92063f0326818ec1ad60d6f06b8828c41646083385df82fd203a701050015800b400b20057002d8027c013a009b00498022c00c6002503858074c112e08a10446837c41bc20d1f06a0835ec1bc60ddf033080a1c059a02d901a58151c0b92012502f782c9c105e0def031f814d409ba0de504d8820c41bda03d10412837a2106309b103c4828cc0e6a096d049f81bea105f0de106a0835ec1a3e066106f180414102209b903e081f84105b0ded01e880f541bd20de50412c28a4188107e183c4828cc0e6a096f04b681bec0cfe0943036e81f840f4505ef86f8817bc05ea0dee82f7c378c1be209b9058e81fc40b7205b702f78190c0c8e0df306f681e240fff0a3303fbc29cc157107f186f1828fc12de095704a7825441bce0deb03f7c0de4066d01d38082800ac00b20057002d8027c013a009b00498022c00c6002500088074c0c32053d038781edc164e0563010f81bb40f7a06c7036c8203c0e5e0d45070d8386405ae0e1d070a828fc143a04b901e881a241c2e042104ab8253c087607e981d38384a0f6f070f070781f941c72080f025781ef20c330d4103db414f60a7a07e501c28158c0c31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdb503c4829e4073504b986a9834ec0522010500d8821bc07ce078706d0406ce052201050015800b400b20057002d8027c013a009b00498022c00c60025000881eec1ac202db00688211c106e0d5d0443822640446022b011680d240a8a05c7030b80494036606c503c581a241ad6095704a7825441aca03a706b4406ce00ae0d6f06ae8009405b6005b06b0800b400b2009f004e8024c011600630296835b403660d6b01e880f6407ba03d5031e8359c1ae20d630299824fc13620b270297406ce00ae0d6d04078009405b6005b06b083544005a0059004f80274011600630008826dc0fba07c1029b812e40a6a01b3026e813640f460d6306b882ba414fa052e829bc3584136e0d6d016d835440a66) (ReplayFast.packedGroup 0 0x89611120db306d080b3405b202e300928089410ba057502b681cd41b56))))
def a14 : List (Nat × Nat) := [(104,0x13009704380dc030017), (216,0x3241700b5054025811006e02800f807003001680ac05002000e806002800c), (217,0x2a414c07603700f807003701a80c805a02b00e805c012005), (233,0x2980ec06e035019807c03801b80d005a02b00e805c012005), (274,0x7c03d01920b905a82a013809904b025011003e01e00e006a03201800a004802000e806002800c), (510,0x1780b8058026011e087030817c080018), (568,0x1920b8054829813209604201d80dc04802080f807803801a80c805002400e8060028009), (604,0x1920b80540258110084037014007c03801a80c806002d01580a004802000e806002800c), (627,0x3201700a9053026412c08804201b809003e01c00d406403001680a004802000e806002800c), (644,0xa083e010007903b01a00b0038), (663,0xa703f41d00dc06803241880a004c022010e06e028012003000e), (670,0xb805a82a414c09904b02200ec06e034014009004001f00e006803001680ac05002000e806002800c), (759,0x1780b805381f00b4054826411008703b01b80d005d028012008203801a00c002e00e), (778,0xc905c02a012c08802e010407c03801800b405002000e806002800c), (780,0x2e016809c04c825811008402000d0030014), (797,0x3c01920b805a82a413006e034010407c0380168074030009), (800,0x7083701b00d005002040f2071), (806,0xf807802e016a0b0056026011008703b01b80d0050024010007803801800b404802000e806002800c), (906,0x1700b5054829813009604381d80dc04801f00e005a02b014009003a01800b8050012006), (987,0xc805c02d41520a604c82581100690240100050018), (1008,0x7403841a00c905a02c014a0a204e026412c092044021c1080480168090030014), (1009,0x3b41680a5051021005a024), (1012,0x29c0ce06001b80c2057028011808000e), (1015,0x29c0ce03701640ae050027811802e00e), (1016,0x29c0e806802d013208804381b80b205002400d002e00e), (1019,0x8003f41c20d806802800c005d), (1023,0x10007e83841a00c905002640c005d), (1042,0x3a01c00d0064830013208802e812008001d), (1046,0x3a01c00d006482d013208802e812006801d), (1047,0x1e20e805a02a414c09904b022010805d02400d005a0280120074030014), (1048,0x1d00e1066832416809c04c82581240880420120030014), (1049,0x8003f41f20e806c02e016a078), (1056,0x6c035c1a00c9062022010e048), (1058,0x6482e016a0a9053028013209602000d4012005), (1060,0x6c035c1aa0cd064822010e048), (1061,0x3f41c20c105e02e0160040), (1062,0xb805a82a014008103c8184080028), (1064,0x14e07e83701a00c90638280130087037014003000e), (1065,0x3f41e20c105e02e0140040), (1068,0x17007802a010006e0360140060028), (1070,0x3641920a804c817405001d), (1072,0x5381920c7054021c0dc061028011805000e), (1074,0x29c0c906382a010e06e030814005000e), (1079,0x1700b405002701320960440210030014), (1081,0x2fc0fe06402000f206e030815c09003e), (1106,0x3c41800b405802a414c09904b022010805d024010005a0280120074030014), (1118,0xd806a834019a0c905482200d2048), (1119,0x17007803801920c0054826411007903881b80ba050024010006001d), (1120,0x29c0d606703000dc061028011808000e), (1121,0x29c0c9063830010e06e030814008000e), (1122,0x2000ff07e83b01cc0e406e02f010e07c), (1123,0x4001fe0fd07883bc1d80e406e02f010e07c), (1127,0x17e07f0260100076037017807c018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5302b1836bc1a76010501438185407a20dab037680f9c1b3901b1825c806c41b3901a580e6803b401ce002b00168016400ae005b004e8024c00c60025000b8004c002203f700be808bc046202350119806941aa20d61016d8355c01a206b503cb81a24129e095506b280894036604c7024d805ec035a046d00ce8069c07ea0d5d044383564052202230116806ec09aa0d6d027e814140e2b0d7302dcc23dc0ff504d583cb826e4163a040505b8814a40fc60b9e81fac015c1aae07cf00d38131c0f2e0025016d81ad40056002d004e8026c050e03f506ac8088c05c602cd048d8338c0ff503f5802b8016c1ac20d5f06a8800b400b2009d004d8024c00c60019000b81e9c110e040503e080b341ada0b15016f82b5403760463026a8116a03670057002d8358400b2006300d9835640f4e088f0443810140f820d6f06ae835b4164e028701f8c18fc0659022580d28015c004a02db002d83584002201cd01fb8039c02fa00d100318355c0d6a068904a78359412aa079706af83544046602350118808bc005a0059004e8026c01260019000b80e140f8a07bd06b681ea4044a04c7024d813f40a0a017b06b981ff40ff6046d00d381f3c11ee0ad506ae8118c050e03db022d80b7c09aa01ba8112c015c004a02db0068800ac005a0059002d800440366071506ac4069601ce01cd001280fdc02fa0233011a808dc0462022f0082803b40056002d002c8015c00b6009d004d8024c00c60019000b800540026001100d281c2c098e049b00bd80604035a03f502368148401aa019d00d3808940b72089704508223407e205b106ef83874052202230115808b40b8e012500dd822941c3605278292813540a4e045b026cc159c0b7903f18082803bc050e02cd016c80b7c05c605c90092806ec04460df103ee837bc0a4a063f026e813640b6e0de506f980e44071a0a7d01f841f76163a082e82dcc1e44005a0059002b8027c01360063001280e14043e056303dd816e40b6207c503de81ea4164e07a3041b838541c3a0e1b070c80e3407a207dc841bc016400c607bd059381f1400ae0563010f80e140f22069f002d8027c01360025000881e1c0e6e072f036f820f4147e096704988249c122a08ad03d6819840a1a0e27071680f44047607dd831e81c320f5b0689035881ad4121d05b980318015c0ac60059010f80e14020a002b001680274013600930143816e4059a02d9016f804940f5a01ba83ddc28a40dda072f036c81f140f7a07a903d141eb6013e009b004981c5c063e0629029281bca0e2f0e5701e88393a0c53051701c88175e071a0e4a82dcc018c00ae0563002c8087c070a005b001280044101e078703de81cbc164e0a3f04b38145c04760ddb028dc1ad40d110517804e8026c063e05090167408960056002d002d8027401360225044b822341c1e0de301438106a044b0011002d83754004a058d035a8018c0d1207cf03cb8388c034e07910263800ac005a0059002b8027c013a009b004980064002e07c503de81ea415de07a3056a8118c08b60225070781f940f6e0787039b81cbc0de2083d04f782fc4072e09270597831441485022586ea81e5c0f7a07c500d380414050e0517016680b6405be05c90092806ec08ee047f026a838e40bca0225071d81cc4072e05b8828bc2bbc1baa0e2302638338c19c20cdf066d81fec12ba08f7066e838fc0a2e051b067281354059e053d82a3814c207ef078f03d681ecc03a70dd3068e834fc0cc101a580e68041401ce002b002d8027c013a009b00498022c00c600250008805f4045e0231011a808cc0e1601b300d28225c1142088d06f08347c1a820d7b06e78378c1bbe0661014380b340d6a0689016c80d2c0a8e05c904ab8253c024a05ef06f381254067604cd00e94069601ce01cd00be808cc0462022f011a806cc004a070b0082800ac00b20057002d8027c013a009b00498018c034a03f702d8818640a7a0b2703de416c6101e079706e840fde00c6005700d28009401ce01cd00be81c2c0ac6005901c2808cc0462022f011a806cc0056002d002d80274013600930143807fc092a0b2701fb8074c0f7a031f0260820240b4302cf0273c0b7c037501ff82d08177a02fb00570012806bc02f901a580e68039c0056002d002c8015c00b6009f004e8026c012600630012816340e12017d0117808c4046a023302738378c034a07b7029e4069600b20063002d807341baa079703e2800940126009b004e8015c005a002b0073816340e12017d0119808c4045e04e706f181e6c046a0105004f80a1c03fe02cd016c80b7c0b92012500dd8069403a6049502eb816c40bca0225039b81cc40f120e37032180ea40b6d02258378820f410860e3301e880f9407d20e37071e83114169e0c1680ffc0a1c00b20063002d807341baa079703e2800940126009b004e8015c005a002b0073816340e12017d0119808c4045e04e706f181e6c046a07bd000881ad40d120aef03d480414013e0787039b820f4108601ff00928071c05b201bb01678069405a201d304998125411ee05d70314838fa03ff005b06f18015c00c60787039b81bc41c66072f00128163407a203e501f480f840e720e37071e838c4182e0a3705a5838ec0e2e0b2e80bec016400ae0017000a8004402fa0181006b40736020a002b00168016400ae005b004f802740136009300458018c004a01c900e58066403fe01cd00ba808bc046a017300e980a4403660da3068c834ec1aea0da506a9819840e1604b901128088c045602e301a4815140b8e0125042e80e6c1b420787044e81cd40df6053706d780f541b4e09b1049f8219412e905378082834ec1b4a0d53042e81e1c0e6a06fb06d9826dc14d6041f06d8819040a6a0533026e814b6095e083106d34107e020a0d3b06d28354c10ba0787039a81bec14d609b706d9831441572041d020f80f540b6e0da7058f820c207370d53069d80b34059e0923044e81cd41b6606fb0321818dc0c7e0daf06da836c4136e0c5e8112c354c020a0839041d8224c0449) (ReplayFast.packedGroup 3 0x9ab03910211408961b520d5306d280414044a0da1044e822241b3a02910111808ac0692054502e380494066e053701fc836ba044b0d53008280a1c044a04b986ce80fd60446022b01718049410ba039a8112c36a41aa60105038082224059a02d901a580494066e085d01fc81cd40f120dae80d8c01641a320d3b06ba800941b460661002d8369400220d9b03da8018c0d6a068904a8836b4129e0da9002b8354c020a002b00168027c013a009b004980064002e056306d780fe4036204c7024d805ec08da01b306d081e1c0e6e072f014981c0c14760a3f042e836ac1b6604290426817340b76056502b88116a0367))
def a15 : List (Nat × Nat) := [(190,0x5300d805c02700f005c012005), (210,0x5480b405602700e805c012005), (216,0x1700a804b01d807c03801900b805a02b0138074012005), (217,0x3241700a804b022010804101f00e006403001680a004802000e806002800c), (230,0x1780b405602700e805c012005), (233,0xae051021810802e), (255,0x1920b8054829813209603b01b80d004802080f807803801a00a0030009), (274,0xce05c82a012c08804201d80dc057028012008c03e01c00c806002d014009004001d00c005001c00c), (461,0x5001b00c905c82d015009c04b022010804101f00f00700300140080030014), (504,0x1e007903881b80d004101f00f0070009), (506,0x3241720b40540270132096044021008203e01e00e006a03201800a004802000e806002800c), (507,0xa9053821005c027), (527,0x2f00f807883841820b4054025811008403b01740900380140074030014), (604,0x1920b905a02a013809904b022010804101f00f007003201800a004802000e806002800c), (618,0x16007002000f206102f015c0a0020), (620,0x17807c02000f207603981a0070035), (627,0xa082b00d803c01800b404800c), (651,0x7c03c01c007903b01a00b004101f00f0070009), (653,0x31815e0a604b022010e006), (659,0x5e02c40f803c81d80e206f03681a80cc04201c00d405a022), (662,0x1c20c905a02a013809904b024811008403c81c40d204c02400a0030014), (670,0xa083c010007103601a00a0030), (720,0x5602000d804101f00f0070030016809004000c), (728,0x5882a408002e), (732,0x7f83b81820b0057829811c02e), (747,0x1c00d403c81800b2057), (788,0xf807803801a807903b01a00ae04101f00f0070009), (906,0x1dc0c105802bc14c09804701f805c018), (907,0x1f00e006a01e00ba01d), (982,0x3f818c0bf05d02d814c096044021c07c006), (989,0x1aa0c905c02b01520a6051026412c08804200a0048018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96f04b68255c0cfe094f04a8827740dba0e13070b81f7c182e0c370710823be080e08e9819b8239e0c3a060a8472c38741c3609b70320800941a8a02d706df820241bbe002b00168015c013e009d003180064002e0015000882c9c0f72053302a28173c0c42021d02db8159c0ae608dd01c88385c01aa019b84a88119c0d12045b035f8066c0fe508dd856082ae415620e21030580de4151a0e168461c387c1a8a02d704048377c13720b1d05a68211c1c3208bf046b81084086a043b010e815d41c2a0a290461825ba11af0c49031e82e62117f0a3f01c8825bc12a20e168452c027c01360421019dc17340b6d031d86ef804140446022b01a481514024a0825070d822fc1c360d45016b826dc0f120a33039a81bec14d60641029a814cc164e083104b78384412ae094f018e80cec1c25082584dc82c74104a09b906a2804140f120a33041881cd41c2206fb01ea80fac18be0e1e83f8c026c013a005b0016800ac08e2041b02f7c041400560057002d8027c013a009b00498022c00c600250008837841a820dbb06f88347c1af6066102f78048c051a028b0452837bc0c7e02c702a380d2c086e053305938229c1bda042103f880e440d9208d586f58230612a206888453c347c1a820d7b06f081984136e0789051981cd412de096d037d8255c129e095104ec8379c1bd60337020480fe4158108a586f98347c1a820d7b06f08198413720b1d05a68211c1bda0643016380d2c086e07f102104211e137207890519831140e6a096d037d82764105b09dd060b417be1a3e0d4106bd837840cc20df1008280b3405b2034b02a381724024a05ef05938208c1bde063f029a820b41bda083b81e880f541bd20de5041cc28a4106f09b10620420b61a3e0d4106bd837840cc209b70519820c412de0de504ab8253c063a033b06f34208e1372082d04dc83504020a07890519820c40e6a0de5037d80f5407d60c5f06f9411c61c1e0de3020dc0a040835046580ff8223410fa08a1044b806c4033a010500768039c0056002d002c8015c00b6009d004d8024c00c60025000b800540026001100c4806bc0b3a00d706fb8381c1a860d7d06de837ec02fa028100c0806ac040a01c900e581194059a0179016c80b8c0a8e0449022581254024a021901b58067c03f2056d02bc810140f9607d303eb8208c19aa0ba7060c8382203ff01b100ce803b40056002d002c8015c00b6009f004e8026c00c60025000b8004c002201ff0118808d40466070b015780fdc105e047102638126c039601a380d1806b402f50471802c8018c004a005700158041410de06d903de82c9c0f0e06c5010f80e140ac6002d002d8027c013a008b0008811c41c3a0d45070d8386405ae063d0344814cc12ae094f04a88152c1181047180318041410de06d903de82c9c0f0e021f01c28158c0e0e0281023841c1e013e009d004d81c1a07ef017501fb420be0dda0563016180e14043e0dcb06e3837241b8a063d01e880e640842043702e6816dc164e07bd040780b1c1b7d02af80828370c1a8e058d03d980b0c1bc6086f03c38383c0403028101f3407fe0362019d0082803b401ce002b00168016400ae009f004e8018c004a0017000a8004c0022018900d78035c02fa018100d580814039201cb00bc811240896045f024a8127c0942019f034f81e440402021f030a821bc0d8a06d903c381de40f8a07bd03d481e8c0f9a07cb00ff8377c1c3a0df706a28383409ca02af03a882b540d12057502b6815e412ce0963070a8387c0fbb0a6103e7c272413d101ff802c8018c004a005700158041410de06d903de81f140f52078702b18087c070a009f004e8026c03fe02810383c37bc1bda0df1031e81c0e0a66039582a380b1a03ff0063002b8158c00b203850076800ac005a005b004f8027401360025000b80054059a01ff02ef8151c08e20395018f814cc03f20e2d0360c208415a9061582b18087c070a06ed01618372c1b8e0dc906e2818f40a6603990293c173c0b6d020183c88041401da002b00168016400ae005b004e8026c00c60025000b800541c460dc306a3837ec0f9a0809016180b740f8a07bd06f18383c0f520281056a808040a33082100fc406c6033a010500768039c00560059002b8016c013e009d004d8018c004a0017000a8004c0022022f045180624035e00d700be806040356026900e48072c02f20449024a8127c0942019f00d3806c404c6025f01148146410de078706fb835140a4302af02724146600b200630161821140f0e0dbe80d8c018c00ae08a300128026c013a009f002d80164005601a702b18087c070a0791034f80414002201b1043781b14034a02bf01138048c1bc20d410130837bc1bda0661029981a240a9a0951021080e441bd501a58451821bc0f0e0519012783974034a0e56828cc228c1bba0d410130809940d8101b180318015c11460025004d80274013e005b002c800ac034e056301c28024c0dda02250127809940362012301618371c1b920dc50147812e60a9a05328161c2024052b079b03e2406c6036201cc8112c018c00ae005904518087c00b6002500088381c04c204a5011d4073604ca06b30379406c6020a02c304078335c0f8a026103cd81bcc1b8e0dc50383814ca034f08a300828370c1a8e0dfb040481f140f360de3016e80a541c1e0789012780a041c6e0e3b02f2838e4034b0649035940676020a00ed0073800ac005a0059002b8016c013e009d004d8024c01160063001280064002e0013000880734034a0da3068c834ec1aea0da506a98366c0cc207b5038481ad402fa06890117808c4046a023304ab8253c12a20da906d6806c4044a04c7024d805ec035a046d029080674034e04b906d08227411120db306ce80a440446022b0116810d40b8e012500dd814640a4e0db08294c159c08b5051986d98366c083e0b710294836bc0a3203f9029bc0e4409ab06270211412e61aa601050143812e41aa6010503808224c11120db3016680b64086e0125042e81cd40f120daf01fc8190c09a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1100e5805cc0fe20ddf070e836fc1a8a02d7018e8048c0532029704618386c11ca0e19031e8066c11ea08a502108129c086a043b02a6808740a6a057502b3813041c2a045b05148119c01aa07e904b7823e60d92068883f4c027c0116095704a781fa211eb08bf01c881b2411820e1680cdc386c1c3a0e19031e800941a8a02d706df820241bbe002b00168015c013e009d003180064002e0015000882c9c0f7205330452815140722021d070b803540ace057300cd42396112e08a1044681fc4004a006300458026c013e005b002b800b400560105004e811c41c3a0dbf004980c7402460ddf014c80a5c11860e1b070f8351405ae0809007380164136e0789051981cd40df60a670320823940f82) (ReplayFast.packedGroup 0 0x5ce002a))))
def a16 : List (Nat × Nat) := [(185,0xf806483001720b4054829813809904b0220108076028012008403e01c00dc06403001780b0056027012008804001e00e806002e0140070030012005), (206,0xb405602700e805c012005), (209,0x5301a80cc03a01700b00560280138088014006), (210,0x9c03e01e00e005a02a413809904b022010806e034014008203e01e00e406c0300140080030014), (211,0xc8054829813209604402100dc068028012007c03901b00c00580280100074030014), (216,0xa904c80e405602700e805c012005), (230,0xf0070035018007903701a00a004101f00f0072030010007402800c), (255,0xb8054826405602700e805c012005), (256,0x2e016809c04c8258124088042010407c03801a80c80600240100074030014), (274,0x9c032416a0a9053026412c07801c80d8012005), (330,0x5c02d41600ad0548298110028), (343,0x6402e015209904b022010804801f00e006403001600a004e0240100074030014), (353,0x2e016a0ad0548298110028), (398,0x6483001680a904c825811008403c81b80a004802000f0070032018009004001d00c005001c00c), (413,0xb083e010007903b01a00b0038), (458,0xb8830010004101f00e0060020), (507,0xa9053821006e027), (525,0x6002d008203e01c00d4064030012008003a014), (562,0xa904c80d805602700e805c012005), (568,0x64030016804801f00e0064030012008003a014), (604,0xb083c010007103701a00a0030), (618,0x16007001fc0f206102f01600a0020), (652,0x13207982dc0e403a01b00cc044012), (656,0x5c02dc1680a90530270132096049022010807903b01d00dc068023010006a02800c0050012005), (659,0xb883e010007903b01a00b0038), (660,0x16203c81d40d4066032010806a022), (667,0x16007001fc0f206102f015c0a0020), (759,0x3e01920c005a02a414c09904b01d80dc04101f00e006802c00e805c012005), (778,0xc905c02d41520a604c825811007603701a00a003801800b0050018), (864,0x7503981c80c205b82cc144033), (897,0x78030010007103701a00a004101f00e0060020), (899,0x7c03c01c00c005a01b80d004101f00e0068009), (999,0x7a03cc1b80db06c0354188054), (1006,0x7e83d01e60db06c0354188054), (1012,0x29c0c9063830010e06e030815c080009), (1016,0x1f00c005a02a414c09904b01d80dc04101f00e006402c00e805c012005), (1041,0x1e20e806482d013209604402100ba04801a0074030014), (1042,0x3c41920c005a02a413209604402100ba0480200074030014), (1046,0x10007e83b01b80d506282f012a07c), (1047,0x1920b805a82a414c09904b02200ec05001f00e006002c014008003a018), (1051,0x3a01b00d50668324110048), (1052,0x3a01aa0cd0648264110048), (1053,0x1d00c905a026411006102e812006801d), (1059,0x1fa0f107603a01c20c905e02d013809904b024811008403e0120030014), (1106,0x3e01c008003c81d80d006102e0160070009), (1107,0x14e07403841920b404e026412c08804201b80a004801a006002800e), (1119,0x7403401920c004c822010e0790308164090040), (1120,0x6b832414c096047022010e006), (1121,0x1e20c906002f01680ad054827013209604402100f807903701700a004802000e0064024010006002800e), (1130,0x1920b4053025811c0880438158068006), (1131,0xfd07883b01d00d005802040f2061), (1134,0x5f81c20dc06c03401800a004001d80dc06002c810007c017), (1139,0xa783f810007f03b01b80bc03e), (1140,0x7f033810007f03b01b80bc050027811807c00e), (1143,0x7f033810007f03b01b80ae050027811807c00e), (1146,0x1d00c90600298132096044021c0f206102c8120080006), (1148,0x34418c0a604b022010e006)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49f02508067c0f9a07cb03ea81f4c15aa046902998152c0b9e02b302db816f40d12057502b6815e40d620d6706b881d4414560a6101cfc272413c90379814080fc20393023300e4805f203970173002b8018c0136009d004f8016400b60d6100ce835541aa60025016d81ecc01da019b00d88356410120d5f06a88039c01160017000a8004c0022022f00d78035c1ab6018100d58220402f2038503e281ef40892045f024a8127c09420d6d03d482c8c033e0d6f03e681f540fa6024f011482b5408d20d5d02998152c0b9e02b302df81a240d8a06b70493824c41aca0915019b835cc06f2041106b48287c17b20a0880d8c354c101202c303cd8223c110e0891043a810140f820d6f06ae8356c1ada0b270119818fc0e05017380ce8041401da002b0016800bc00b20057002d8027c013a009b00498018c004a001100b98368c1a320d3b06ba836941b3206610384806c4073e0231011b808d40466017500e5836840f0e019b01fa8227411120db306ce817b412060617046980a5c1212090f039a81bec0c4e061101c8836b412a20689036481adc12ea0da904ea8282c141e0a130200836dc12330f5702124189e1b6a0da10405834ec1a320c4d031e8189c12560db106db823ec11d60b4d03a88298418020c1a8308c00ac02e6005900ce834641a760d7500128368c0cc2070900d880e7c0462023300ba8072c1b420063004d8027c00ae005b06d28366401da019b01fa82224020a07870017800b4113a0db3004980274046a05ed04818243c0e6a06fb011b836740c2e08d3014b8242401ce0019000b80054002204210452810d40c3e0495010e8159c0ae6052306db806840c2200d502658245e08ce045a8291c36d41b42080b069d834641872092b02918244e11f608eb0488c29840ea1090f86ce828a4147e0dab02ba80874121b037301b44242600b20db506d08202c0f0e0d19069d835d4004a0da303308016c1b4a002b00168015c013e009d004d8018c002209b7051981ed4189606fb04958299c158a041303d6836b407220909031e8189c1b620db705a68242e184a0c1a8484c148c085907ad8533826dc12a20a8904ba81eb413ba09058457830720a470db506ce810d40a9a021d02bc8148c182d090381e880f6407ba03d506d5836d41b4e090184d8824fc11ff06af040e417b61b3a0787069d804141b5e09b7051981ed40df605ed030b82396052e08db86da821de18960c20830bc04140446022b8115804920bdb0daf06ce8048c14d60223056082ae40a8a061705588314418960c5506db836c41b6a0611029ac17b40a6903f586d08202c0f0e0d3b00828158c0e5e029306d7828ec147e0a1d042e823241b660dad0493824c4109a091502108187c034101cb802c834641a760d7500128368c0cc20d99002d83694020a002b00168015c013e009d004d8024c00c6001100e5821641b3a028101fa421660e0208930444836cc0f6a0daf032180b1c086e08590210828fc0722073506d681b141181085983da836bc10ba03d101ec80f7407aa073506d5836d41b4e06cd036d824fc103b0b5504c741ed60f120a33039a4072e00b20d3b0082800ac005a0057004e8026c00c6002500e5808041b39017583da805d41b3501cb802c834641a760d7500128368c0cc20d99002d8369401da002b00178015c0022062500cdc072c0335062580318158c1b5e06ed06d580f44013e009d004d8024c011605770400836cc1476072f036281a2412ae06248402c10ec066d0801804f8027401360399032181fc6058e07c9821b810820aef056306d781bb41b5603d1069d83464020a07870405823240e5e0a3b051f828741b660dad032181084085e043d02a68187c024a03690145815dc1b6a01a1061c824cc11f608eb03a883004183e052385ac82d3410b1039f80d88016402e60d19069d835d4004a0da3033081c2400b60da500ce8041401da00e700158015c013e009b00318005c002a001300088062401ae0d9f00be806040356020500e48072c02f2044902258117c092a049f02508067c073e02d506d0821dc0dda078702b1836ac0e5e0daf01e8828ec147e0db3042681c32073f005906cf834641a760d7500128368c0cc2005b06d28041401da002b002b8027c013a009b00458018c002e0015000881e841b3a0281029180e7c03f2056304378334c1b5e06c5016680f340d1107a1804f8026c01160063043b81bb40ac60dab06d780f44068a072f036281a240c4b094f04a8836a41b5a03f901c580cdc08cb043b021440d161b5e0a3b051f836cc0c8608a480d8c016402e60d19069d835d4004a0da3033081c2400b60da500ce8041401da00e70015800bc00ae009f004e8026c0126008b00318005c002a00130008808bc031200d706cf805f4030201ab01348072403960179021f8112408be0495024f81284033e01b106ce807fc05a901b186cc81f341b3e088502b1836bc020a06ed06d580f4403620da101318097c0f0e0213010a83364109a03990113c04940b8605be80d8c367c110a01b10130807fe044e034480d8c367c110a056306d781bb41b5603d106cc835d41b4601050127809940732028f0217810f40a9a061f009280da411b6028b02bb836d403620ad503d0807fc0a660db080ffc2034169a0b1303f582be40d7e06cd0344825840e5d01b186cf8207410d20bd905eb806b61b5a01a187c3836da02e7019d0082803b401ce002b00168016400ae005b004f802740136009300458018c004a0017000a8004c002201b100ff8225c1142088d0232808c4046a0233038580fdc08e2017300cd81fc40b620dd106ef838741b7e0d4503e480c7405ae01a1009180a64052e06b500d5806b41186068903fe8200401aa017b070d8253c100a04950709838840c4a040782038182e0a6601a383108182a03370017000980044098e049b00d1405ce0136009d002d800b4005601b100ff8225c111a04650118808cc08e2002501fb81c2c046a08a100ce8041401ce0057004f8024c01160063000c8005c02e5) (ReplayFast.packedGroup 3 0x159c05cc1aa60025016d81ecc039201cb00318026c013a009f002d83584033a0d5500768066c03620d590404800ac005a001101c281ef41ada0b270591835bc06f20d5d0159808c4046a00d10208818cc0c7a0d710308c35ac0bdb08d10425410461aba0d6f06b6835640a66054502a68173c044605b700918234c052e0d710425835ac084a039101fac0ff407e308c106b440ace02e60057002c803b4033a0d53001280b6c0f66019b00318026c013a009f002d835841aaa01b106ac8072c01ce01c901c2835b4101207bd059382c8c1ade037906ae82c440f8a07a90082800ac1a6a06ff06898357c1aa2008b000b800540026001100d78035c1ab6018100d5805e40892))
def a17 : List (Nat × Nat) := [(185,0x26405602700e805c012005), (186,0x1500a704380dc050027), (205,0x5301bc07402c01580a004e005), (208,0x2fc0fe05402000f206e030815c07c028), (209,0xb883f810007f03b01b80bc03e), (214,0x2fc0fe06b02a0100079037018407c028), (216,0x1920b5056829813008803701400600280138080030017), (228,0x5300fc05602700f005c012005), (229,0xe405602700e805c012005), (255,0x32416e0a80530258110087037014008c04101f00e406a030014008003a01800a0038018006), (275,0x1f009c04001e40ec07403401700b003c010007402800c), (277,0x9a82700b803c010007402800c), (345,0x17002b014009c03c01d00c005c012005), (418,0x7003641920a804c81d80d005c02080e0050009), (444,0x3c00f207103701a008203e01c00d403a009), (463,0x7a03cc1b80db06c0354128054), (504,0x1920a604c025811c0880438158030006), (506,0x3241780b80580298130096044021c0c205f02b0100030006), (515,0xfe07802000fe07603881b80d0057028013c07c030), (520,0x3e01e00c905c02d01600ad053026012c08804382000ec06e034014008003801900c004802000e8060028006), (562,0xa783800c205e02e01600a0020), (657,0x16107f83541780b405682a014009c04001f00f206e028010007003201800a0048014), (666,0x2e00f004001f40f607103701740a0030), (699,0xc906082e016a0ad054026412c088037014008804101f00c005002000e806002800c), (758,0x3f41c20c105c02c015a040), (773,0x7f03c010007f03b01c40dc06802f014007c030), (776,0xfd06082e01600ad04c0180080018), (779,0x2d00b803c01c00d4064024010007402800c), (786,0x6482e016a0ad054029813209604381b808804101f00e005001d00c0050012006), (787,0x6a82f015a0a8050027010207c03c8184080028), (976,0x32416e0b5054029813209604381d80dc068023010407002800e8060012006), (982,0x8003f41c20df06c035c1aa0c905f82f016c0a604b025411008703e012007c006), (986,0x38419209904b0250110018), (996,0xa0838010006102e01600a0020), (1016,0x70030010006102e01600a004101f00e0060020), (1024,0x1c00c003c81840b805502080f8070009), (1026,0xb083380dc05e028013c08c00e), (1038,0x7e83701a00cd06202b411804c), (1068,0x6482e416a0ad0540298132096044021c0a004101f00e00600280100074030006), (1083,0x7e83841b00d50680304140060), (1133,0x1c20d806a83401820a805001f00c0028), (1138,0x7083601aa0d006082a014006001e80d405001d), (1151,0x3f41b80d0066831015a04c), (1152,0x3f41b80d5066832415a04c), (1153,0x32415a0a8030817405001d), (1154,0x8003f41e80dc05f82f017607c), (1157,0x10007f83f41d80df06e02fc17807c), (1158,0x9a83500e805c02c0154088014), (1159,0xd906482d015009903c817008803801900a0048014), (1160,0x7e83741aa0ba04f027012408a), (1161,0xff07e83741aa0c105f827012408a), (1163,0x45c0e406a0330190084022), (1164,0x7f038010007f03b01b80c205e02e014007c020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e302a3804940446053300fc838b41c0a0d2f072a835341042081f01ec80f5407ba0ad503a88397c1c860b47015fc25ec132502af844680b0c0c2a056301c28087c055e02bf0168817e40bea063d070140afe111a021f0703838740c5a080f03c3823cc057d03a1839b80b761052086c8168c2234043e038502fe8048c0fb102af82b181bb4020a028700e08071c0a8205c500928169c0e2d01cb80cd805cc020a002b00168016400ae005b004e8026c00c6002502c681c2403960231011a808cc055e0471015bc225c0f0e086e8157c16340f660105004e8026c01260063044680abc05a20e0f03f281edc101e078703e281ef40e6e072f0378820f417e20e330493824c407420915039c838fc0c5605b702e180494053a0e3d042580ada05a3088d016180414050e01c100e380b7c024a02cf016680b44101e078703e281cdc0e5e06f10421820f41c6603d101f280fa407c20e37071e8305c1c620a3705a5838ec0c7e0e3880e5c009400b6058d038481ecc1a8e0d8500cd805cc020a00e70015800b400b2005700318005c002a0011006b805f41bf601810102821f402f2044b022f81254093e049b00e5821bc05ba06cd036c81b6c0f120779070781f140f7a0e3703d481e8c0a4206430324838ec0bca0e388290c016c1bc60e0f0140837ec1a8e0d2506c28388c020a00ed0015800b4013e009d004d8024c002e0015016280b6405c6054700928088c033a03d901ea80f7403f2081f071e838c41042075105a68264c12f60ad480e5c37ec10fa006300e58383c0fca080f03c381f140f7a0737039781ea40de2083d05f882cbc1c66092701d08314418a60739015bc22941c6d01cb8031837ec10fa02c306e1802740136009301438070405be052102bf8177c1c7602b700e5415fe1bf6087d02ea818fc0f8a0811071c4148610fa02cf016280ab4101e0787015fc21b4054707c500d2c20a40e6d019b80b98041401ce002b00168016400ae005b004f802740136009300458018c004a0017000a80044045e08a300c4806bc01ae017d00c0809a40b020179021f8112c092a049f024d81284033602a3043781e1c034a0263012f837dc1a8a022902904069600b2006304518009400ae002b043781b641f7606c5010f80e140ac6009f004e8026c0a3e02bb015f806920a3f0063002b801641146021f01c28158c00b6009f004e8022c004a001102068093c04760e5d072b81a240a66094f013f8152c074e0e468206c027c013a008b00318009400220de106a08347c1bde0ded0330814cc0d12054b04a780e5e12a20de701d3837aa05470063002c8228c070a005702b1804140056002d004f8027401360093001280044044a02c3037680a8c04c6084503c3837dc1a8a04a5027240a8e04ca02a306e3837241b8a053301e880e640567054d021040a8e050e01c10379809860a82053280cdc228c020a0d4706fd8066c10de02dd06f181e241c1e024f071b80a041c7605e5071c819240a660547016480aac039702ad071f8067e17a6086680cdc228c0336051f01314066e114602c306e1837ec020a028700e08071c03be02df02a081714024a019b00cf80aec04ca01d90130838ec0f2e040d0151821a2033f02c306e180a1c1bf602c9015580ab41c7e0867043682f4c17b6040d071d838d4033a081103e2820a410560737039881e24072e0e3702df80f4407b2057e80cec14cc1c71019b84518203c0f0e02bd03e281cdc03b208290476821b202e700ed0015800b4005e0059002b8016c013e009d004d8024c00c6002500ce805cc1aa60d61016d835540f66080900cd806c4039602b303ce8067c1aba0879044c8356c1ade0231011a803440692092f8492818f40c6a0d6d06b8826e4163a092985a68235a124b0d5906b0835ac136e078b062a80dcc14460ab90533829ac1ae2038d814b8185a06e70d6b03c583584136e0d6f06ac80b6c1abe0d6702ba8087406e6091f030b80da4052e0a3501c6835c415720d69053682544128e0974848fc35bc1ab20d6702ba80f9407d203e106b88358c11a20b55060b8234e18360549859c82f3206930057002c8354c1aba089906b78018c00b60d6106aa81e74020a002b0012834d40dfe0d59040480b6c005a002f004f8026c0126008b000881f2c11220617046980a5c1ae208bd06b380d24123e0923034481b240a92096e8491c253c12a20d6506b480fe4123607b9821d810920a93091f06b78355410120d61004f8027401260063059381ee4163a08a506b680e440a660d6902a4825440d120975035f824fc0fd60d630490c2d640641091f86b783584013e009b00458018c0752094b050a81084114a0d69021d82c9c123606890364825ca1237095704a780e9c1ac9034986b3835c41ade0d5d06ac834d41a260d6104db81e2c0fa60c4b04958299c158a090105e380874069205c70428816f412130b2704b7424060eee09e5060e8270c115e0750845ec0e640aea021d02ddc171c0b75089181e880f6407aa03dd06b3835c412020d6283e5c35bc1ab20d6106af835ac136e078b03e580a5c1ae20c4b03e982ae414ce0a6d06b38251c0aea096d010e82c9c0fab05c702de41f4e1ade0d5905118082c1ace05c703e6c15d4043907cb86b0835ac136e0d6f06ac8088c0c2e05c7010581b041ae2056d01f580f940b7a0d63045e8359a0d83078b062581fda04170d6f0511828d41ace01c982ba816ea033f02b300738015c00b2017306a98009405b607b300e48072c00c6009b004e8027c00b60d6100ce8355401da019b00d8835641012002b001680a04033e0231011180b8c059a02cf0492822641ade0637031f835c41ada09b9058e806ae169a0b9880cfc018c00b2005700b98354c00b60d6100ce83554004a02db03d981e74056600e700e48072c0136009d004f803b4033601b106ac8357c1aa2002b00168005c002a00130008806bc01ae0d5b00c0806ac040a020b00bc811240896045f00cf807e40f9a06c083cec2024162a079b83ce81f02056700e7002b801640565) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25000b800540022018900d78035c0302020500bc8112c08be0495024f8126c094202af01f48225c1142087d02ce8350c0b0e0e0706fb80a0409ca0643031b818fc1c060e0907028152e136e0789051981ed418be06fa8272c37dc1c0e009f004e8026c01160063016280d2c0a8e05c901b5816dc13720b1d051f825bc129e095106fe81fbc1c0103e98082800ac005a0059002b8027c013a006300128004410de056301c28087c0d8a06cd036c81b6c0f0e077907dd81f140f7a07a903d180fa40c320df7070e8386c1a8a0e190272818f40d12053304a88152c0fd20e1681f4c0fa40a43031f0206c39740c920e5681f4c041401da002b00168027c013a009b00498005c002a040d014080b1405b2) (ReplayFast.packedGroup 0 0x55f0059002b8016c013e009d004d8024c00c6))))
def a18 : List (Nat × Nat) := [(185,0x5602700e805c012005), (205,0x54826407202700e805c012005), (206,0x170078032010006e0340140090030), (207,0x7f83e417c0b805b829812c036), (210,0xb805a82cc14a0a004c8258110018), (213,0x8003f41e20e806802c015a070), (228,0x17807c02000f207602c0154070035), (229,0x6402a413202700e805c012005), (261,0x5e01f00e106c832413008003b00e006a018), (304,0x9683c010007103701a00a0030), (337,0x5c02d41660b0054829814009904b0220050018), (343,0x32415209c04c80e006c02a013809003c01d00b8050012005), (345,0xb8838010006102e01600a0020), (347,0x1820b405482701320960440210030014), (351,0x7603ac1b80db068033411804c), (360,0x1920b5054829813209604402000f207603701a00a004001c00c005002000e806002800c), (366,0xbe05c02dc16a0a6052825812a036), (420,0x2e41680a604c025810007603701000700320160074012005), (441,0x10007c03901a80c105a02b4130088042018009004401c00c804802000e806002800c), (454,0x2d00fa05c01c00d4064024010007402800c), (459,0xa703381920c705a021c0dc061028011806800e), (464,0x5f02e016e0b5053029414009904b022006c018), (518,0x1f00f007002040f0041), (655,0x6482d01520a6051026412c08e04001b80d004602080e4012005), (656,0xf80780380102041), (676,0x3ec1f00f50720350168074), (677,0x1fa0f1070832416809c04c82581240880420180030014), (733,0x9a83e010007903b01d00b0038), (864,0x3f41c20d806803040c005d), (973,0x7403941600ad0548298110028), (974,0x3941920ad0548298110028), (988,0xa7838010006102f01700a0020), (997,0xf807203041680a904c022010808003b018009004401c00c804802000e806002800c), (998,0x13405a01e40aa03801a80c8048014), (1001,0xf807083641920b404c02000ec0380190090030014), (1002,0x9a83e010007903b01d00d0038), (1096,0x32415a098030817403a018), (1118,0x7c02d010007903b01840aa03801a80c8048014), (1129,0x8003f41f00f507603901b80d405e02d00f8074), (1152,0x4001fa0f406f83701b00d505f82f013809404902280f8054), (1156,0x6c03401920c605482200d2048), (1165,0x5381920c704c021c0dc06102b814003000e), (1167,0x4001f00e406a03041680ad04c017403a018), (1168,0x2980fd076833015a05c028013408800c), (1169,0xe0064831c13008704001b80c205c028008003000e), (1170,0x7c03901820b40568260110084040818009004401c00c804802000e806002800c), (1172,0xfd07883a01a00b005682040f2061), (1175,0x3e01c80c906082d01600ad054826011008404081e409004401c00c804802000e806002800c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b03f48146c03b1054380b98066c039602af0118808d404660025038580fdc04020897019782284111a041d028a8386c1c320e1d06ef8039c0056002d02a1818e4072208a502db8048c0b8e0222831cc126c004a0d45016b8016400ae0063000b8005400220e17006a825440302068900bd81adc0c43050307094150e1c360e1900128351405ae002b00168015c00b6009f004e8026c0126008b0031800440a66031d02a1815340246042101c88385c12a20689035a807641ba105158016800ac1c3a0ddf070c822f41c2a0a2900128351405ae0d7f00828016400ae005b004f8026c0126008b003180044102209b9058e81014104a096f04b6823d40c2e094f04a18229405320297070981e8c11860e1f05a6814ac17320b9f061a814541c41041d8012805cc033601cb0157808c4046a0233038580fdc065e0201044b8351405ae08a1070e82234020a002b0016800bc00b20057002d8027c01360093003180044136e0789051981ed40df6054b070d81074164e083104b7825b41c22095704a78254413b20e13070b8102411ea03d501fc810b40872043b0190814940fd1040987098027c01160ab9056082ac408120e21030ec13f411d10337830e80cda083b017300cd8072c055e0231011a808cc004a070b01fb80804112e032f00318024c0136005b002b80164005a002b04468152c1c36010506a281ed40df602d70450838741bbe0237004f8027400220621020e8171c0b9e0223010e814cc0a620291014c80a5c0ace057302bc813cc1b7e0e1f0710818b616b20a6702fe41076146609b706a28348c1c3a0ddf0082816f40b6e056d02bc80e44083a08f5070f8385c0c2e0b11053382544053209750344827540d620a0f050582ad415120a8305f1830740c570c0503a84188602e6019b00e580abc046202350119800940e1603f701008225c065e006300498026c00b60057002c800b40056088d02a58386c020a0d4503da81bec1466078904db822841c3a0ddf004f802740c5a0617014b8387c14ce0ab9061b838840c4205c702e7808740a66056702b9813ca0c430e1b070e80164013e009d02de816dc0ace05730279814cc0c4208dc8279c0064002e0011024d813cc0c55062d80128018c0126009b002d8015c00b2002d00158152c1c36010506a281ed40df60a3303c4826dc1c3a0ddf004f8027401160019000b8004402460a6b018e8088c15720ac1024d815140b8e0ab10298816f41c4204bb023f8159c0c5704ff030ac116c08da017a82a5c28cc0f1209b706a280b5c1afe0ddf008282044163a0405041281f8412de061706df819fc05320297036e8387c0fbe08468197c0804111a08a1044b804140056002d002b8027401360063001280cbc08360d4106f88190c0c6e063f06f6837cc0a960dee8303c26dc0c860647031b818fc157209d90533825b40b4f0b1d072f40cbe0402088d04508225c0056002d002d8027c013a009b003180094058e02d9017180cbc0696043702a3817240afe0de106a0837c41a3e0d7b0330808ec1bda05a70593820ec08420a3f027281b240be905f986f68347c1a820d7b0012837840cc2002b002b8016c013e009b0031826e410460421051f813940beb067f04b74169e040208a104468027401360897016380b64065e034b02a381724005a002b0171815fc04760d1f06a0835ec004a0de10330837c405c2005b00458018c0b6e05a7051f81b240cfe06b5035b825bc1b9e0de7058e807640a060dee811dc347c1a820d7b0012837840cc201050015800b4005e0059002b8016c013e009b00498022c00c609b703c4828cc0f6a06fb011d82c9c114e083104b7825b41bca094f04ec8379c0bf20def0292813f406420df501ea80fac0be905f98082835040f6a06fb0519826dc12da0943068f835ec1bc2066104b7819fc0f12081102028208c0dba07a3009281f6c0fbe028b0423837ca0477002b0082800941a820063002b81ed40df60a3303c4826dc1a3e0d7b06f0819841be2005b004f80274013600930008816f40b6e023b06f7814c40bbe0df5030380494083a05f88303c0a1c051a028b06dd837cc16b20a6705e3817f6186e0c1682fcc29ac0be205f5855c830dc1be505df804e8027c1bde0533003183f9409fe0de706e781af4129e0688811dc04141a8207b5037d828cc0f1209b7068f835ec1bc20661058e8208c12de012504a880a2c1bd60df301c88317a0403010500158016400ae009f004d8018c004a001102b180e14043e0201011d821bc0d8a06d903c381ef41c3a0e1b06a283864164e02d7031e81a24129e095107098385c07f2039102e6c0cec0845023b80318015c00b2021f01c28158c0476029f072e8395c1c3a064b031c8203c0f0e079f073140a7e0ac607b0811dc018c0136009d004f8015c00b2082f03768087c070a0563002d80094002205cd03e281ef4164e029f011d839741cae0e1d038b81e1c0e6e072f041e828fc12ce09270498810840d12091502a681adc1cca05d587f28391a0b9b0063002c80e1400ae0563004f802740136008b0012800440d8e06d9040781e5c0b62072f070d835141c320e15051f80b5c07a2068902108253c08660e130168c140c03b1029f80318015c0dda005901618087c0ac6002b00168027c013a009b004980b440c0e05c502e68173c0382029f0091817541c3207c3070a4175600c6005901c28015c0ac6009f004e8026c004a001104f98203c0f0e093103de8249c0e6e072f048a81b7c147e09670210814341cb60e55034483f940b8704ff01f4c1ad40d6e0dd68100c018c00ae0059010f80e140ac601050015800b4013e009d004d8024c004a03e9043781b140db2078707dd81ef4164e05a7018f837c41a9e020082d3c00ac005a009d004d8018c058e02e302e4815fc1a820df10272816da0aff0281011141396004a001106f08347c1bda066101c88235207d3021f01c28158c020a02c30376820bc050e01c100e380b7c024a02cf018f81c5a055f01cb00cd805cc020a00e70015800b4055d) (ReplayFast.packedGroup 2 0x19b00e580abc04620235011981c2c07ee032f01008225c1a8a02d7045083874111a0ddf0073800ac005a002f002c8015c00b6009f004e8026c0126008b003180064002e00150008810741c3208bd070a828a40a2a0e1b02a181254164e04a7047a820dc1c2203d50210810cc086a0439021d80874064e032102b3812fc0a4a045b0233811b401aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x63503228386c1c3e05438408826e4163a04050253c2e6408db0b4d05a481e8a083b0d450082826dc0f120a3303da8152c0df60e1b03198190414ce0e1e8193c009402e6) (ReplayFast.packedGroup 0 0xc9e1afe0327020e838640c7a))))
def a19 : List (Nat × Nat) := [(256,0x1920b8054829813209603b00f80700320150074012005), (285,0x1780b8053829811c07c03841920b4054829813209604001d808203801a0074012005), (335,0xc905c02d41520a604c825811008103c8100050018), (343,0x54826406c02700e805c012005), (360,0x12e05701c409e03e01800bc05400e), (403,0xc906002d01520a604c825811008403c812008003801900a004e024010007403001700a0030012005), (407,0x1920a9053026412c07602080f80700320150074012005), (411,0xbf83380dc05e028013c08c00e), (500,0x47821c09c02e), (516,0x7083701b00d0067030014008003b01c40c0057023010007c009), (566,0x7e83c41da0b40528288108024), (595,0x8003f41e20e806802d01600a505102100e0024), (626,0xe006482d014c0a204b024811c08803c8164068005), (633,0xa603f81c80e206f03200a004e005), (650,0x1f00f107003241800b4054829813209604001d80800380190074012005), (673,0x10007e83c41920b4054829814408804201c0050024), (703,0x13405a0104070035019009003a014), (723,0x1f80e906482a40f8070), (737,0x11e08703f81c40de04e), (742,0x7c038010007903b01a00c205e02c0140070020), (746,0x2e00f8078033810007f03c01c40d0030), (751,0x17007803241680a604b021c10007f03400d0012006), (762,0x7403601a00c9047822010e048), (764,0x5801e20e807003241680a604c825810007901a0074012005), (766,0x7f83f41e80ec070837017807c), (771,0x7083601aa0c9054828012a08804081e4090041), (778,0x2980e406a033019008402e014009c044006), (782,0x7f033810007f03b01c40bc050027811807c00e), (784,0x19c0c003881bc08002f), (789,0x7e83ec1e60da04f027012408a), (790,0xff07e83d01c20d505e02b40f806d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2df017180d2c0b92012500df808640afe05b70448815d40ada057900fc835ac1ace0d710410826dc146a0a6b01d880c8c13ca037701be82b04138609cc80efc35640502006300458024c013a009f06ad806cc1aa60105004d80e141ada05330196814fc0a82054502a38173c055a012500df808640afe02c50436822440ada0cfb06b5835c4041609b70360407661ab60d5300d8821d41aaa01bf01c280a0c0a820d6d015580ab40a660d730433818fc17a60d6e80d9c354c110201b300df82024058607bd06ac82c8c0397024f06b7406fe08760d5480d9c354c070a0d6d00ef815040a6602bb0132807641ade079701284066e02e601050015800b4005e0059002b8016c013a009b00498018c004a001100cd8368c1a320d3b06ba836940cc2070900e58080403660da103c3806fc1b3a02d50437808c4046e02350119822741b6602af06d780ae402460291014c80a5c121e0d9906da81cd4101606fb01c1836b412a20689035f81b240d6206b5035b825d41b52094304ea81e9414160a0f03f581fcc1426040105a382abc000a07d081c1c36cc1b5e062706da836841b4a009f004e8026c0126006301c881084114a043901c180c9c1b6204af0292820dc05990383830f8189c0a4601a08157c01641b42002500318015c0056010503c3821bc113a0db306ce8016c1b4a0d3b0016802740136009304db828cc0f6a06fb01578315406420ab9015c818d406db0291014c8189c1b31032186ce8299c14d6038d06da40abe005601050012801641a760063002b8016c1b4a07b5037d828cc136e0da103c3821bc113a0db306ce834641aea0da30330800b4005e009f004e8026c01260011015780ae402460291014c80a5c1b320db504058312c14ce092b05628104c0f5a0dad01c8810b4086a0439010e815e4182e0b5505ac80b3606420da6815cc36740c2e02230481808b40a0d02af8082834ec1b4a07b5037d828cc136e0d9d03c3823941b4a0a3304db804140f0e086f044e836cc1b3a0d3b030b8088c0d8205c706da8107c0ada03eb06d8814b40b7901bf80cd80164004a020100d9836840f0e01cb068c834ec1aea0da3033081c2400b60da500b98041401ce002b0016800bc00ae009f004e8026c0126008b0031822240ac606ed0397836bc1b560a3b051f8287410ba0db306d6821340842042f0218810cc087a061f009280da406da08cd02b5815940ae2038306da8229410a6049506d8805e4046602af0292813cc1b6e0c3904938202c037e0d988157c368403420c390493824b41006021580ec8366a02f30059002b8005c002a0011006b8060402f10201868c834ec1aea0da30330805d4031101b380e58016403360d19069d835d4004a0da3033081c2400b60da50082800ac005a0057004e8026c00c601b306d9828ec05720d9d01408080404620233015780f9a04030093004d8027400b2002d0015805cc0336005b06d2808541b5e02b906ce80a040a5601b306d98072c1a320d3b06ba800941b46066103848041401ce0057004f8022c00c60017000a8004401ae0d9f00be806041106017904378126c0942078701e680b340c620200815cc016400b6019b06d2806cc1b660a3b010a836bc03960d19069d835d4004a0da3033081c240056002f002b8027c013a009b00318004405720893011981bb40e5e0dab036281e1c07a2068904a7825441b520dad01c580fe408520437021e80b1c06d2064f032482f0c17ea0b1706d8406ce03360059010a836bc03960d19069d835d4004a0da3033081c2400b60da500b9804140056002d002b802740136009300318190c03660d9d0140814ac059e02c5011981e1c1b3e054b843d821ba0a570105016c80b7c024a09030283c07041b3103cd836281e1c0d1203cd0162406ce03360059010a836bc0c8601cb068c834ec1aea002506d1819840e12005b06d2805cc005a0057004f802740136009300318004405720231011a808cc03660889042c80b1c1b3202df021dc0a1c038101b3802c836bc0c860d19069d835d4004a0da303308016c1b4a01050015800b4005e0057004f80274013600930031800440dda01b306d58366407a203990312820040842078704648202c085e043d03978049406d203450145811e40aca0db50193836c409e60db7061c824cc11ee08fb04758366c0ea205030283836a4083b093901cdc253c0d6e032f854e8269a064f080b04dc82c7c169a052b0169c311c173102b980e58016403360d19069d835d4004a0da3033081c2400b60da500738015c002e001500088035c1b3e018100bc81254093e049b025081e82042b01cb002c8066c1a320d3b06ba800941b46066103848016c1b4a002b00168015c013a009b0031828cc0ac607b5038080abc1b3e088306d98009400c6009b004e8015c00b2002d00158066c00b60da5068c834ec1aea0da3033081c2403960a3302b181ed40e0202af008281bec0f1209b7010a8190c0c8e0637055c8299c1b6902af86ce80a04020a02310119815fc05c6039a810ac066c00b20063002b834641a760d7500128368c0cc20709002d836940ac607b50380836740502002b008281bec1466078900e58039c005a009f004e8026c0126008b000b80054002200d706cf806041106087b00bc80b1408be0495024d8128405b202e301a580494043202d300ffc15b41b6901cb802c8066c1a320d3b06ba800941b46066103848016c1b4a017300828039c00560057004f802740136009300458018c002e00150008808bc031200d706cf805f4030202690442805e40ac60495024f8126c09420daf00e580b541b420263012f81bb40f0e0213010a821341b56072f01e880e641476022680e5c367c110a056306d7807fc1b3a06ed06d580f440396028e80ffc367c049e01ff06d980aac040302ad00cf836da039701050217810cc08760125015c807640d6a086103444066e02e6002b00168016400ae005b004d8024c00c6002500cd8072c055e0231011a808cc0e1603f701008225c1142088d019780c9c1c39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x179024a8126c01160d5b00d9807641aa201df031f8191c0c6e0d6d02a1835c203bf019b002b8018c0126009b004e8027c00b2002d00b98016c1ac20d53001280b6c0f6601af0073805f402f20495024d8022c1ab601b300ec83564050201050015834d40dfe04a1024f8112c00220015006b80ed4040a0d5f00768005c03be087f043c80b1405b2) (ReplayFast.packedGroup 1 0x8de1236096d010cc28c41ad501df80318024c0136009d004f8015c00b2002d00b98066c00b60d6106a98009405b607b300d78039c02fa))))
def a20 : List (Nat × Nat) := [(188,0xa604b019806c02700f005c012005), (205,0x13202700e805c012005), (217,0x32416e0a604c02200dc068028010407203001780a805002400e806001c00c), (223,0x2580ac04c010406002a012007403000c), (229,0x1f009802080e406a018), (236,0x32416a0a604c025811006e034014008203801b00c005e02a014009c04802000e806002e00c), (239,0x3c810406c02700e805c012005), (255,0x1f80a803c81d406a028), (256,0xa80538210050027), (266,0x12e05702a00dc03e01800a805000e), (268,0x1f20d906482600c0018), (283,0xa703e41d00d0064831c188098044021c0dc057028012003000e), (358,0x14c06602a00d805c028011005000c), (361,0x7e83c41d80e80680304160070), (400,0xe106e83541680a801c00c8050024010007402800c), (403,0x3f41e20c906082b40de069), (407,0x7f83b81b60d0067831811c04e), (438,0xd5054028013808103e01e40c204001e80d405001d), (461,0x7f83b81b60d0067832410e04e), (526,0x3fc1dc0db067832410e04e), (661,0x14106482a00c203c01800a8050024010007402800c), (677,0x30416e0b405002701320960440210030014)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1050015800b4005e0057004f8027401360093004580064002e080f03c380af40f8a07bd017781be40e6e0a2505f88286c147208290421820f41c660e350434821b40b2a0aed0478823b4123a0e3f05f28375408c60b3f037e80494038e01dd01b880704037601d701b48066408fe088a806ac016400ae005b00318009403360d5306b080b6c0f66017d06ae8203c01aa0d6f00bcc2c8c02e7089903de4035600c60059002b8066c1aa6005b06b08009405b607b3004980274005a002b00b9806c40452017901188088c0f3a017d06ae8203c005e009b010882264125e0057002c8066c1aa6017d06ae8084411320063002d83584004a02db03d98024c013a002d0015805cc0362022900bc808c40446079d0068808d41ab2080f00178026c002207cb0448822f40c2e0d67014880a5c06920d710116835b401aa0b27012f819fc129e0d650140c140c09fa0505038a8355a04bf06890364808ce12de022f84a5825ca03030d71033f8253c12aa0d6502c18140c0a0a0c1f06ab805ee0fae07fc806ac066c00ae005906a98016c1ac2017d06ae8024c013a002d0015805cc0362022900bc808c404460025016d81ecc04220235006883564013600630017822640f3a07cb04488185c05220349014b835c4045a0d6d024d80a64117a0105069a81bfc101e00e7000c8005c002a00110117815cc0ace05790279835cc18720233045280e4401aa01810233805ec09ea045a8119c35c41ace0d5d069a8344c136e07d303c58299c125609010562408be0b7a021d82e380872045b080f04dc82c74188e0b4d05d1814741731022386ac83554052201c1010dc08b40445021180bc808c4045201b1002b8016403360d5300be83574101e0025016d81ecc00b60d6106a8800ac005a002f004d8024c00c6038503e281ef41ada07a9059181e8c0422063d049240846005a0057002c8066c1aa60025016d81ecc02fa0d5d04078018c0f8a01b106a881ef40f5207a3002d8358416460b2701c2835b402f200d1011a808c404520d590073800ac005e009f004e8026c01260017000a80044082207cb024d822440c2e0299014b835c4109608a501c8835a401aa095100c081a2402f606b700fcc140c1ac901798114806c400ae005900cd8354c02fa0d5d04078009405b607b3002d835841aa200e700168018c002a001100d78035c1ab601790102821e408960495024f8126c070a07c503de835b40f520b2303d1835bc04360057002d8358400b20d53003183574101e0d5b043c81ef416460d6f001681f14004a0d5103d481e8c070a0d6d06ac80b6c020a002b004f80274013600930008814cc082201f9029f808440ada012506b8822440c21022980cd8015c03620d59002c8354c02fa0d5d04078009405b607b3002d835841aa200e700168018c002a001101178226c035e00d706ad805e4070a07c503de8081404d2044b024a8127c09360d6d03d48097c0f46022900fc8086e0c6604690109c23441ae101f980168015c00b20d5306ae8203c00c607c50012835440f7a07a903d18016c1ac20b2301c2835b41ab202db004f802740136008b0008814cc0a7e054502a68173c0b7e01f9009180a64052e0d710425835ac084a092301fe81a2203f3005706ad8041400560025069a81bfc1ab2005b06b0803b4005a009b00498005c002a0125010d8224403f20d6b0410826dc146a06c106b882f3c07d603e501f78358c1ace01b3849f8278203630057002c8066c1aa6017d06ae8203c004a02db03d98016c1ac201730073800ac005a006300088221c070a02c303e281ef41ada07a9058882c9c16460d6f00d8806cc046a023300688084c04c7063d0319835ac1ae2026184658212a04270d6f06aa835b41aba009f004e8026c0126006301098048c119a029d06b88212c1ad608a501c8835a412a20689036281ad40d6e03fd04938355c1aca0425061c8140c0c3e08ce8109c35bc1aaa0d6d06af83544020a01c100e3815040b8a01250298816f40b6e05f1026e8138406de0d7106b18359c11960a7905e4826c4127e099905158306403720b3100efc2e9415a901b38073805cc0336017d00d88015c00b60d61002c8354c004a02db03d98018c1aba080f044381ef416460d6f059380b0c1aaa038506b6800ac005a009f004e8026c012600150008806bc01ae0d5b00bc81604087e044b024f8126c0c9a08cd014880a7408d20d7102998173c0b3501b1802b8016c1ac2005906a98009405b607b3003183574101e088703de82c8c1ade0b27016183554070a0d6d03e2800b4013e009d0049800540022022f00d78035c1ab6017901348126c04c60213041f8070408d2026080bec015c00b2019b06a98009405b607b3002d8358402e6002b0016800bc013a009b00498018c02fa022f0118808cc03620d590140815fc08360617011680b8c037e03db016781e74112208990492406c602fa023301178015c00b2019b06a98009405b607b3002d8358402e6002d004e8026c0126006300d98223c1ade019b002b8018c00b20d53001280b6c0f66005b06b08024c0136009d0016805cc02fa022f0119806cc0f4e040506b68221c111e00d1011a804140056009f0008818fc058e02d9016f8151c0b92061b00df82024036207c10593814c40b7a05b701b78359c03be0d6b044880e44024a0d69014380a340516095106b881a2416b20237835f81faa03bf0bcb004e8015c1ada009f0298804140056009b00498077c046e0125014680a2c0c5a0d70811bc2f2c0be20a6b06b88236416b205fc80efc015c00b60d6104db802741ada009f0298811fc00b20d53001280b6c0f660d7307f2813fc0a0204f306b28355c0aa206bd04a780766134e0a910307406ce1aa602c306aa806fc050e02df01ed405f600ae005900cd8354c004a02db03d98016c1ac20d5100b98039c005a009f004e8026c0126008b003180044035e0d5b00be805e4092a049b00d98076403be0d6f0591821fc0f7a07bf0363800341012068900df81e8c12a203470574808dc1ad1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x125021781084051e03a902d2838ca03770d4706928041407a203d501ee838cc1c6206f105e282d2c1326084f060c8001c0363081b03a84066e1bf6010503c48311405de073705128286c105208430719821a410da0871071f82f9405620b3f016481bf4033302d90092405f600b60063002c8225404920dfb0012816340f5e02c306e180a1c04ca) (ReplayFast.packedGroup 1 0x8460c1a02c306e180a1c04920dfb01328093c020a019b071b81be40d9a06db03bc806ec03bb))))
def a21 : List (Nat × Nat) := [(106,0x2700e805c012005), (185,0x7c83a01820b00548298110028), (188,0x7c83241820b00548298110028), (189,0xee07682c015e0ad053029411c02e), (190,0x2c40c806082d415209904b01e40820390130074012005), (192,0x10007f83d01c80c906382f01600ad053029413008703e01c40de018), (204,0xa082700b803c010007402800c), (205,0x7e83e01e20e607083201800bc05c02d41520a6052826412c08804001d809004101e00d806002000e806002800c), (216,0x6d02dc16a0b304f027012408a), (217,0x7a03701b00d50668324128054), (221,0xfd07883401900bc05c02dc16a09e04c82300f806102e812006801d), (236,0x2fc0fe07703841a00cf063023810007f03d01d809c03e), (238,0x2700e006402e016a09c04c825811008003c81840b8050024010407803901b00d005002000e806002800c), (239,0x3ec1d40e6072034c1840a2), (252,0x19c09803881bc05e018), (264,0x13807e83e01e20c806002f01700b5054829814a09904b02200f807903b014009004101c80c005002000e806002800c), (265,0x1820bd05682600f8018), (269,0x9682d007803801a80c8048014), (270,0xbc82d00e803801a80c8048014), (278,0x3f41e20c906082b415206f), (279,0x7403641aa0d00648318110048), (281,0x3a01aa0d00648318110048), (283,0x3b01780b0056829011e02c), (303,0x1d00d5064831814c096044021c090006), (304,0x3f41c20c105c02d4160040), (305,0x1820b805a82c013008103c81c4080018), (320,0xc1058029813008e03881bc09e018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28b003180164112a00d500128015c049201af007380044002a00d701348119c024a0385010f83a340dda056301b28081404ca024f0077803b40056002f004f8026c0126008b000c8005c038207bd03df81b1c0d9e06d90006839ac1cce0e7d039781cdc1dae0e69051f828741052083d07368073403fa0ea50434821b41d660e7103448253c15f60871073a8258418b20be5073c83afc1e96046305a083a141dea0e8b07a183a4c1e760e99079883a7c1e4a0ea9078d83abc1e260eb9078683af41e060ec5077c83b2c1dde0ed3076d83b841dce0eed076f83bdc06c2037f078283bfc0eee0aac80e0c0a2c00c60059044a80354004a00570124806bc01ce0011000a8035c04d20467009280e14043e0e8d03768158c040a02650127803b4005e009f004e8024c01160017058880a341f760e9b03e28071c18ae0f4b077a83d0c1e760f31079283c6c1e260f0d078183be4038202ef039881b140d9a06db036f820a41086083d07358399c1dae029700fe83a941d660e6904b1839b41d7e0e71073a839e41d020e89074883a5c1d420ea9075783ae41d7a0ec5076583b4c1db60ee1077683bc41dee0eeb0780816ac1e160f2d078883ccc05070f23078c40706013a0025002b806bc00c606ed014683a6c0ac6002b00178027c013600930008828fc143a096704b4825ac1d7e0ed700e081cdc0d8a068900e6c07341a96017d06a4407061e860f3b07988024c0136009f001581bcc01aa0e8d002b80094035e00e700088005401ae05e101b28081401de00ed00318005c0dbe072904148210c107a01cd073e807f41d4a0869043683acc0d120e7f043881ad40d6e0e8705f283a3c08c60acd05a082cfc1d2a0b7f074e83a9c1d5a0eb5075d83b0c03820eed077b83c041e160f11078c83c8c1e4e0f2f079983c841e720f2d014180a661e8a0f408146c018c00ae056300158027c013600930012800440d8e06d9039781cdc147e0967036f81a24039b029906c7805f41b1501c7806a8009400ae024900d78039c00220015006b809a408ce0125059382c5416220093004d8027c00560063044a81bb400b2038502b1809940de6028b010f80b0c1d1a02050127803b4005e009d00458005c1f760e9b03e280a3405de0731036281b340db606df04148210c107a0e6b073383b5c03fa0ea50434821b41d660e690438839b418b20e7107a5839d41dea0e79074083a241d220e97075083aa41d5e0eb9075e8071c17ca0297045c82544129a06610693834cc09fa02b100e640a5e0056005b004f8026c0126006300128004412ea0689045b814340cc20d2901cc805f2038f0ec107a183cec1e620f25078d83c4c1e1a0f03077c83bbc06ca00ef000c8005408c60b4100e38258c1d7e0ec5076583b4c1db60ee1077383bc41dbe0eeb01bb80d82051b00d507468018c00ae002500d781bb40ac600e700088005401ae03650102803bc01da002b00178027c0126008b000c8005c147e0a1d04b3825a412d60ebf076b80a34104e083d00fe83a9410d2086d073781cdc10e206c503668316417ca0e6b073383d2c08c60b41073483bd41cda0f43073983cec1cee0f31073d83c941d060f1b074583c4c1d260f0d074c83c0c1d460ef9075583bbc1d620ee5075b83b741d7a0ed5076283b3c1d960ec7076983b6c1dce0edf01c080d82051b00d507468015c004a01af007380044002a00d700158027c01360093003183acc051a0737036281a24052e06e3014cc14340e5a0226814bc213c05230869043682eec10e20be48146c081401da0017000a81ca410520843073e807f41d4a08690436839fc10e20e87062c82f941d1e0f4b074a83bd41d3a01c7075383b0c1d5a0ebb075a40a2e00c60059044a80354004a00570124806bc01ce0011000a8035c04d20467009280e14043e0e8d03768158c0bc20365010280994049e00ef0076800ac005e009f004e8026c01260017040781e1c05820e9b03e281ef41cfa072f039b81bcc107a0b11073f828fc143a096704b4825ac10520843075983a1c1d7e0ed700fe83a941d1e0e95074e83a9c1d5a0eb5075d83b0c033608690436823c411da091d07a583bd41e860f3b07988073c17ca0463056682d04167e01c1077683bdc1e020f0b078883c641e460f27079783ccc1e720f2d07a283d0405060b7b079040a0e01de00ed0261817740bb6056b0114c13fc1bb101cf82ca8163c1ca501c787a183cec0bc203650077803b408c60acd05a082cfc03820eed077b83c041e160f11078c83c8c1e5e0f33079c83cb41e8a0f4102f58307c183a05dd02678267416bd01c1876483b441db20019000a83b841dc60edb076f83b4c06c20ecd01c083b1a03370e0306ff805f607a202268092c0994049208950015800b400b20057002d8027c013a009b00498022c00c600250008816341bf607af01618370c050e017d0092816cc0bb20e37037c8089c0db203d103de838cc17e205a48092c225404920dfb03d780b0c1b860287013280414033606c7036781b64001a081103cb81a2405de06f9039b838e41baa0a250719808a4105207bf0577812bc046a0adb056b80704024a03e50141838f203830dc300e380b640a7e01c101648073c03390283853980f840463098f0718408a61baa0dfb0434821b410e202ad071f80776059201d7827f806ee05c201d680cdc225404920dfb03d780b0c1b86028701328093c0f8a07bd03d4808a40462023500cd8168c03ba0e37037c81b340db60779011380f6403760e3c8113c04140ddd01dd86fd81e2405de0737050d820a41c6a059504344066e112a070f01618370c050e024906fd80994049e010500cd838f403ba010503c480bbc144a0a39071980f940ad60226811ac38e4095e0b2e8118c2bb415de08690344820a4042306c5039b4066e112a02c306e180a1c04ca024f0124804140c1a021100cd807761c6e03d900ee408a61bf60827041e821a410da07370398821c40d8a0789071f81a241c6e02b104f680ea405920e35021b8088e07f604228108c22540421) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2870091837041a360d3d06bb836f41b8e0dc906e280a3c0cc20399021e8153406d205a902b2815c40a660531025d8116c09f204f7027d836e41b9a020583cb807f60d6a01c1848381fea01af0063002b80094049201af044a8035401ce0011000a8035c04d20467009281bb40ac6026500158027c0136009300e08071e1c060dff01cc8066a0383) (ReplayFast.packedGroup 1 0x49f09510127409a6143a0967034481b140e6e02658414821a4049f0bdf00e74092604ca024f0124800ac005e0059002b8027c013a009b001280064002e))))
def a22 : List (Nat × Nat) := [(107,0xb5054829813207903b010407803900e805c012005), (146,0x2c413806402d415209904b01e40820390130074012005), (190,0x38010006102c01540a003c010007402800c), (205,0x70035016c08002c0140078036010007402800c), (221,0xa082b80dc03e01800bc04c00e), (224,0x7f83b816e0b0057829811c02e), (227,0x70035016c08003c8140078036010007402800c), (230,0x70035010c08404001600a003c010007402800c), (231,0xfe07b83580f2077), (235,0x14105701fc0e203e01800bc04c00e), (238,0xc005702000fe07102080f8078030017809804000e), (254,0x7f83b816e0b0057829810e02e), (258,0x7f83b816e0af054829810e02e), (264,0x2e013209604a023c110018), (273,0x16007002000fe06102c015c0a0020), (275,0x38010006102e01600a003c010007402800c), (276,0x1a80ae03f81c40de054), (280,0x7603701a00c80620230098048), (282,0x7c03c01d20e607203200f2048), (292,0xb104e01e00e006a02e01580a905301e408203d01c8074012005), (295,0x3dc1920c705b821c0f2077), (306,0x3581700b705a829814a09604a81e40ee036), (308,0xe906c83241700b705a829814a09904b022010e07903b80d8030006), (321,0x980499), (326,0xe906a03241700b1053026412c08001e0074012005), (328,0xfd07c03d41cc0d605c02dc16a0b205302580ec036), (331,0xe006c03501a00c90630298144096049023810007901e0074012005), (332,0x27f13a41f407a)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x9960d12072f039b81efc12be02648127c1f140f7a0269017781cc40d8a082903448093c10d1
def a23 : List (Nat × Nat) := [(295,0xc905c02dc16a0b00548298132096044021c0f207701b00a0030006), (306,0x3a01920b805b82d41520a6050026412c08e044021c0f207701b00a0030006)]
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

def route (i : Nat) : Prop :=
  let r := outRef i
  if r%2=0 then r/2<6647 ∧ wantedMask i=rootMask (r/2)
  else r/2<2064 ∧ newAt (r/2)=i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, route (0+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, route (64+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, route (128+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, route (192+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, route (256+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, route (320+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, route (384+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, route (448+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, route (512+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, route (576+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, route (640+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, route (704+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, route (768+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, route (832+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, route (896+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, route (960+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, route (1024+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, route (1088+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, route (1152+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, route (1216+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, route (1280+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, route (1344+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, route (1408+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, route (1472+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, route (1536+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, route (1600+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, route (1664+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, route (1728+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, route (1792+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, route (1856+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, route (1920+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, route (1984+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, route (2048+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, route (2112+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, route (2176+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, route (2240+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, route (2304+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, route (2368+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, route (2432+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, route (2496+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, route (2560+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, route (2624+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, route (2688+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, route (2752+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, route (2816+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, route (2880+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, route (2944+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, route (3008+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, route (3072+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, route (3136+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, route (3200+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, route (3264+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, route (3328+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, route (3392+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, route (3456+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, route (3520+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, route (3584+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, route (3648+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, route (3712+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, route (3776+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, route (3840+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, route (3904+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, route (3968+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, route (4032+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, route (4096+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, route (4160+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, route (4224+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, route (4288+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, route (4352+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, route (4416+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, route (4480+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, route (4544+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, route (4608+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, route (4672+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, route (4736+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, route (4800+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, route (4864+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, route (4928+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, route (4992+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, route (5056+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, route (5120+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, route (5184+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, route (5248+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, route (5312+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, route (5376+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, route (5440+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, route (5504+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, route (5568+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, route (5632+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, route (5696+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, route (5760+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, route (5824+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, route (5888+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, route (5952+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, route (6016+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, route (6080+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, route (6144+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, route (6208+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, route (6272+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, route (6336+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, route (6400+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, route (6464+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, route (6528+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, route (6592+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, route (6656+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, route (6720+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, route (6784+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, route (6848+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, route (6912+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, route (6976+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, route (7040+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, route (7104+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, route (7168+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, route (7232+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 15, route (7296+i.val) := by
  unfold route wantedMask rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6RootBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outRoute (i : Nat) (hi : i<7311) : route i := by
  by_cases he0_57 : i<3648
  · by_cases he0_28 : i<1792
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
  · by_cases he57_86 : i<5504
    · by_cases he57_71 : i<4544
      · by_cases he57_64 : i<4096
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
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
        · by_cases he64_67 : i<4288
          · by_cases he64_65 : i<4160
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
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
      · by_cases he71_78 : i<4992
        · by_cases he71_74 : i<4736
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
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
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
    · by_cases he86_100 : i<6400
      · by_cases he86_93 : i<5952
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
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
        · by_cases he93_96 : i<6144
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
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
      · by_cases he100_107 : i<6848
        · by_cases he100_103 : i<6592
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
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
        · by_cases he107_111 : i<7104
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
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
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<7311 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<7311 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<7311 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<7311 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<7311 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<7311 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<7311 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<7311 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<7311 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<7311 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<7311 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<7311 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<7311 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<7311 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<7311 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<7311 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<7311 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<7311 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<7311 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<7311 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<7311 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<7311 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<7311 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<7311 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<7311 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<7311 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<7311 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<7311 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<7311 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<7311 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<7311 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<7311 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 16, newAt (2048+i.val)<7311 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2064) : newAt i<7311 → wantedMask (newAt i)=get4 s24 i := by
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

end C6CarryV4
open Replay ReplayFast C6CarryV4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have rr := outRoute i hi
  unfold route at rr
  dsimp only at rr
  by_cases e : outRef i % 2=0
  · rw [if_pos e] at rr
    rw [rr.2]
    exact h _ rr.1
  · rw [if_neg e] at rr
    have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
    rw [rr.2] at ne
    rw [ne]
    exact good _
