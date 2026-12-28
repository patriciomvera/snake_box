import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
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


namespace C6NextFresh
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x69cc745016805c0244759023c7471d1808c022c73f69c8011004c6e41b8c6cf1b386c700e46c66c801d605a5a716b7da9f02d40b602dc27402e00c402f05000b042b90e4835e02183640d8035f01fc35869bc2cc003000e0c082ca0b142c400b02bd0af002b69b805169b400a01bc01b else 0xc0c6f70b582d5320c6f50b502fa1bc02d20be5b3c69d42492f60bd76ee5b936c8dae4079c72e07a020307c81e908b0965089474e6e49b226b8ca2805d46b40648179061c1bc07001ba1b5da74259c13825a095c2560954254c9526c85ae26a880d2034c6b303500db03586d1041c6cc) else (if page < 3 then 0x3a50b2c350861c2c54b1434dcb1134f8d3c2c4ce382920c8517b8a3428cce3517c8a4332005ed28c8e0831e8a3131e446521584e8139c46213984cd214dbcc6e55b25350033f1cbc3460d003430d043941dac37635043910e407690dd43890e20bea0e1dbba6e51b241ad829b0a3c295 else 0x8d502a44f1139408101f7145b986ca4fb506681a4067c1c93f6cfd404f91296f3db976ca1ae86aa00ec03b40ee03c40f03f08fc13f01a7a01840a0027c09c026901702650160261010403da7900580170120fcc011cfcb3f180463f14fc46fbdb966c9c63b18f4b92192864218fc67a)) else (if page < 6 then (if page < 5 then 0x160057f4b3d0cd163932d16350dc15090db4ca858c4ca50da15f50cb4b1dc546e6db2c4ce434740143480d303490d2c3a640e83a54cdc3b540e103740bd32c714dbd26cada954b44fb60a842aa0a983140c4c3120c40fe36d0da7c093824f094127449cdc526f45b99086421340b102b else 0x726dc9071ddc6c7155c2e7005bf56f51b9d6d9db2e6bb465c493c66019ac667198c68469fd3f318392154fd062b488c6244889335189d33448513a5487532f69f93c84f105da46b52dc467d3c518091aa17ed1a917f92d846793a1448459e15190ea151459d4de859c439c5444398581) else (if page < 7 then 0x2e8d4a8540d4d35349a8354114ff4794b7a48e0b5a2d5922e2d5cb7248c4b7848d8b595408b7548d0b6e2dc54d42a791c729eca962a74a7a5360a9b46fca952a651bc2a611bb25288d02499102233892323354a724890ff24710fc246d0fb51e10fe24754851ccdb9e1ae5c806d1da80 else 0x52adccd72ddbea6c1da854c18d7b35d935135e8d8a35e0d924d28d954d40d793624d944d30d9172d9a8455d0c35337d2f232fccd133792f132f8cd055dccdd4bbccbd4bb0cd85570bce72f5cae7245c8b71e5c707165c327009bd76f19ba16d61b326bc1ab02e7d2502ec8ba02ebcba7))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x39f4e783a7d507500d50a541550b7369cd172c5c5c70d5bd96e91b354ec4e233880e1d386ce4f4f28e504f2ce564f454dd38514c94ea8e135320e124eb54c7558dcd37341cc672c1c9371e9c71716dc347011bf86f61bc86e8db696cd1af136b936736e8db936bcdb636c94b052bd383 else 0xf056b70f183c55e303c35e217875ac57775d9c2ab0ced68f5da83380cdd7655a2d68a0cd97615d8021c06a80f60194019719da873b48ecd3d754603d84f73513d4633d90f765148f81516d53f3d98f785150f8351755413e1d46155155cb7371cdb7349cb270d9ba56cd93e73a00e7f) else (if page < 11 then 0x5d0184a612571e27f4a1127f8a06280d72c5ca587860c182f5c4094d25389d461d16d31f487f41f507df1f6093c25198471cd87371e656bc61196ba60b06bd1ca87281c9d69260a061217796d01020428103441910485c8172c5c55b685ca17385c617345c95e7578e0d343500f203c2 else 0x5f38e6663797d0622d8dd6228e68643588d6370dbd36f97b45ee98655ecd7b761897b163697b6618586463b1863635d86063598ea3494d1b3460da73678dad3684daa367cdac3680da5637d8d83120c5a313cc4a3130cf1339977660ed76f33c0ce55d34bd262717362b98af72bb4aea)) else (if page < 14 then (if page < 13 then 0x458598e66196d5423d07e41fd080421508244591205bb911d659d96540210095b1d04f413504c6584fb95a74ffd5a6d69a65257f83ba4ef63bc0eef3bb0eeb62d980362d59273a04e823af57e962918a03b0ceb85fb4ebc62957e863c17ea3b0590f628ce275f457cd39a97d3398d88f else 0x66019df67bd7834c813144c693154c613174d6d3575e8535a4d957a75e793645e9935d65d13635e959f067a19e14b052af4ac12b14ac977b5e0577a5e019e25df99ce5d3926e4a759d3673d73748251f647dd20247f11f85d2996a5c7d18b45e517a460517b45f91d45cc51da6549951) else (if page < 15 then 0x66d99b867d19b450557f550397f066e54115fc99f566d5a0a66dd9f34ed93b54ecd7d75f653dd5f559a55f6d7d666a13e25f619e766919a767999a34f919a6679539d4db936a4e457bf4e4139b5f153945ef99855f097bc66097c1678d9814e3d7c45ef59844e657c367c59835f019e0 else (if page < 16 then 0x68eda5053ed4fa53dd513545d8aa544951662a551c62bd9bf533d4ce532d4ef53a54ee624d4f562659ae5269498524d49452cd4b652e186a52d54b761a54ba61bd98b52097fd510943450f543a50d9435519d472603146b51b180951c580b68499c34fa53ec502d40f5fc54125fcd7ef else 0x57615de641d5d557655dc64155e069015d657695dd6419a02578590a69055df6421a0468fda5f563958a56795a256998f567e95a563d15ab63e99fb55b956d55a557c560d8e355f9582638958863a19ed696555862c553754bd53654d15325545554672555662f9552671da3c554da3d))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x64d9939689593b689da5664f1a28695da66593964a5925648591d651594965664a165364a565a64b192a64b592f687da51596592b687965e64c1a21699162b589d626589562458c591b58c991c647d91d6481a156489a1769315e2578d5f8683da0e6459a1063ed5c857195c557115c3 else 0x4c919de4b199cd49c59af482d99e463598d65e5092658100d65159323be99263a2591838b58fc37118e96354c5e6300bd4626cafc6214a1761cc95161687f8610073a60917a910d17840d5175b0acdce3739dcf073c5cfb73fd93359ad66f64d1937688d93564e1a2459d593a695566d) else (if page < 20 then 0x164459015b456a159c551150c536149c5231484520147450c142450413e44f413c44ed13884d512fc49811f847c11e447611d046a118c44f110443e0ee1a6b599d65069a562d699d5ea69955ca69895926979570695153b693d4fd69254d168e949c6889a1a4fc1a114ee59fc4dc19ee else 0x5c6815f3b79717057815d54f93534cfd33e4a650fa43e10f34384ff63dd0f6f3d38f4c3c2ce4d3614d7c35dcd753540d4a3518ca7326899724c09172450910243090723b88bf22f88b722c48aa21805c317045bd16ec5ba16e45b616d05b016b85ad16a85a81694598165c5951650592)) else (if page < 23 then (if page < 22 then 0x50714194c152a145bd06a418564b58a15c754e14413e9d2c048211894238ecb3b1cef833fccfd33dccf430f0c5c2b38afa2af89ee27a4a151f087c01ec47f61ea961156d400050fd31e4af5207461508d6068fb21ac8ef31a7cd223150af028387ef0ff042d508575609ccee05d4c272 else 0x795de567429d0904fdd06741c06474140185999e5177355917935e4a7915e4178f5e3978d5d9c4dbde2b76312547881e1b7859d677844e887831e0b7569d59370dd4d7801dff2f4dd497520bb577d5df474cdd321ce5dea77a5de57791de0777dd1877703537765d0e0875dd574200f7) else (if page < 24 then 0x75f5e927a45e907a3dd7075bde8e7a35e8c3e75e8a7a25e88757de857579e847575e83380de8079fde7e79f5e7b79e9e7979e1e7679d5e7479cde7179c1e6f79b9e6c79ade6a79a5d2c74add2a7999d291a55d237489e637485e627984613747dd1e797de5e1781e5c796dd137448254 else 0xa402704b011204040ff008001e01d407301c408800d403200906b101400095565eb376e9eb152f1db27abddb17ab948376bddae7aaddad7aa947576b1ea87a9dea67685ea57681ea4767d39f7661ea27a85ea07a7dd957a79e9d7a71e9b7625e9a7a65e987a5dd867a59e957a51e93))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x427920f48350ac463898225b0e0b381c97f2ef884120fca2a289c80f2c0cb012094a1819e443c10e85e61790435185c4360b442cf06cd3b0385462e181c131383460117c05e149acbcd1a1c0a419ec66f04a411504141d3071c1b803e0232088c1b2090422f088421f01f007a07541c5 else 0x5b5974c5d1573d5b5d7205d1173b5ce56ad5aad72d5c917225a1d6855b9d6df5b7567e59f16a85a996a45a3968259e16c15ae56995a44c123084c204a5955e26b49c945554c453014bd41090411c14ff33fc947c1a454c6523148851f947a51d914a4a2d2894e8125f42f90bc4665197) else (if page < 28 then 0x65ed99f3ecd94064fd93e64f587f61f98ce643987d64318b8617d85e6225888627d89e6219818605d814604d8065eb97ad5f317ca5f997e45fb973c5e497915ce178f5f517255c8d76c5dad7215da56f864457f45fb17da5f497c85d517505b2d8b9601d7ff5bbd6e85b817355cb9726 else 0x2f54927037134e5da041f53689f25908d882b889251f40a1028300c634d07ed5e154a915c07f15f80c5521843d331b857246199db6961881666da2a60899446085943691d8206509a3868d581f6505a3068b5a2966699da665da0b68259986761a07671997f65f99a2668597a66cd9b1)) else (if page < 31 then (if page < 30 then 0x606d533011068d385931b3b909fc32c11c447ccee527ed2bf1044096039143250ccc525ebd527039501d42e54e44e2d3782dd920029b918057397065c1139e5f711c0288d08800217b027c5065281ca9c2e715015359090193d4284cb9429336c4cc0379204590ddc776eddb377514a3 else 0x47f96292e8863a414d2aa45ccc440a5c12850ed6ce3b6941e4c4c1175c0170950e07e75c295bd1a4835707b0eea2e909f73bd51fa09f142b39f145f421876c1f6c68b01a4188550c27b3bc4ef71ef8395460c7e5345c406343906f1074ec609e907d108d3881fccd8160791c20d9d187) else (if page < 32 then 0x33101373ba0e1f59a132210cc422233c0e931600e002d00c836740b303ad5b303740ea038d70e02ed98c56d15bf1b2181d07c4186587cfd11a185d35b50d1c03311e94978921349018a58414275be530b0430ad6548d1ef507d61433cd60258fc12a4c594f40a1988434a4fb73b70a14 else (if page < 33 then 0x535cef202bc0cd56590bf2520db7311d5971cb534f60598154f24c56608cfc318cd57618c510119507bc4d354a645d80d03228a50039cd0703a00f403cc0ab195d08b41f14b14d98e2111c453f10dcd2318c010302c02b231641e0197822e08c5201033cc2e02c95ba3b88cb80788e1e else 0x7adcc3f30e0d9b34acdbc))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x21f404508e422f0524477291438f0f1cb0b2c5c2051d0406b000c73901241a31e241df06f454301e414107fc2bd07b405507742b115045670db41c507dc00119444591934523017c06f0ff45cf29a509b06dc3d705341c11fe422314f4023067443720ec185131c497299453f0074009 else (if page < 2 then 0x16b4315216c6e5162c87f1a6c3850e1c13f04cc1190e7408d13c40ad1abcb2f201cb1d04e43950a3c91504bc10b031408f207c731017448911e41b512bc2b5100c05b008448b10e449309dc501210401508ac717004c07b063c91b1d3c21f0dec42913dc4ff141c2d116cc4510cd4895 else 0x140c36313e407f08346d7199c027005c30513543d313cc00f03b48cf1a7c39319bc7131b042b9044c0590364291145c0990914241054468f09340af06bc35f0ddc03502dc0bb013c299052c50913ec3650d5c88d13bc16900945ff07c41b900c47592c6c0f90e7c27b098470b1ca4191)) else (if page < 4 then 0x1d4c23d1e4418b142c76b139c76d04dc19f044433d0bfc33b0a742533a649770e6c5c10e0c8ff01b44e91d5427f049c317241c37304844110f8c20111cc08710f42c307a486920dc2a1003407100dc0fb0c7c3331ac400b17f40ef423c46507542250abc51f0f1426b043401b2c5402d else (if page < 5 then 0x5cc18d0d4467d0fcc117178453522e40d12c940c92c8cb112c3c2290c6cb050a35097071c15503d40610214307247c3b501a40b5051c2d904942150a5c181422451d1d34499151c0d30b7c1d3085c65521ac5e90fe472720a41e119ec0c30a8c1f518c493b17949550bcc1010d04965 else 0x1bec5f3129423b07ec25b0de442b0e3409d157c34d3d6c1310f0491702e4177014c2871a0d07913d43ab19643f1060c5271cbc22d1fdc2631e4c107073446d1ccc573070c6092c2425d1cd415d11540a305f403302fc4711e2c65d16e4851221c4df25bc4d71de44c511244cd115c02f))) else (if page < 9 then (if page < 7 then 0x6545c3094452100e4353168429b2cb411b2cac32b1cecfaf092508d09b48d72184413061c05125cc575026c0a91eb43090c3c1bb082c5bf13840631ebc8af0fec3bf3f2415f18945a513b45870f0c44713647110f7ce5113040bd02441612c3415b07cc7b30824371162463514ec5d1 else (if page < 8 then 0x1347c3192c0eb1a648f32c0c2b31ad40c703cc123237c23308440e9087423114c43670e84145055c0cf0694005103c72b211c08117e460b00a472d025c84d03fc0cd0a147e30bac0db193c03b199401f187436f0dd4927118416716140dd08fc1db0a2c4ad0d1472302ad09508dd093 else 0x227437d0da44d1134c7690d1c1050b3c089019c1cf047445b120c265089c20f0cb475f045402b10642ab12fc79502c46d9001c6631a1c689080c863004466d219c85d12d468b169c30b0b8c16d024c865172c8930a0d09119c4109010489109e4103010c90d09f43990d3c6bd2c04323)) else (if page < 11 then (if page < 10 then 0x1fd48271eac67f16545c90d0c35d01d4c6d0edc1631c143e522a46b30f9c8cb3e1c6471d6c29521dc4fd136c653195c87b05d486d0a940cb090c257029c0d50d6447f01dc057208482f20246790a7c63707bc247012c2ad196c281123c0f11f145570eec511099c969126c4b3129c2d5 else 0x15f407d1aac6a111d40e529540e710148591c84787197c39724ac66117746ad1a140190f241bf299c46911ec1891b7c92f132c4870dac1650fbc43b05bc8fb23c43ed1ba483f022c14f05e42c1025417f1afc08314dc97d02944b9180c88b0fdc171143c32106842711c7c221130c70d) else (if page < 12 then 0x14e452514cc33f037c6150b942f10e943a30f2c3e9038435518640d704ac3a71adc293066cb271c9455904ec74b1a043b3047c7cb1e7c153183c0a104f42cd113c633064c77d15fc7b11e3c76507ac1f913946491324235097c3f521c42a9119c4a309d457913ac34b18bc5ab0564073 else 0x9f043c6e7118c56d16646ef1bcc7071c2470f24043eb0ce4065))))
  (v >>> (14*(i%64))) &&& 16383
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2f02be013802909642770b000d400580e900c812308d43000678128005c06101680a8096002405b41aa025c1ff093c02f0c3c03e081c20b0c3c30f07501bb034c09a054008905000c008a81df02e008d0028059074800103082ac02dc052013c21d02c80d50338000088c1e600c401c else 0x76c30f03480860c3c12907d424a03300b107f01f00ae02ba0c3c2f30bec1ca07580a70bc025c045813607a01da098013407d8065042830f053c18c026016f02641220c3c2250278070070c1a6097428d05482de0c38176069c0a40774293084c18b01900720a5c23603701270a401e2) else (if page < 3 then 0xa481510c3c29505b826304fc2880a742140c3c08e07302a009d018a066015406202c107a412a0b800a10a5800f025403b04841ea0c3c02801d82dd0b9c06b03dc30f01d4172019c30f0bbc30f039411f07d00e10b8c23306d807404e822b02a40f50c340c3019820c05782380820102 else 0x9c30f05ec2d20074108061c08b09440250b4c0d90c3c30f0c3c10c00b0023072030f0c3c0c9045030f08d015d0c3c30f04ac01e056400e0aa802b068808a004405e0c3c30f027430f0c3c30f0c3c1e700b828503d80090bac30f0c3c1bf0b64080013413e03f02a606ac006059411c)) else (if page < 6 then (if page < 5 then 0x398205021020901542c70c3c2840c3c1af031030f091423005800830b3415605e830f097830f03c01bd0c3c09f0c3c1b109400a3097c0a207240fe05f003d07042ce07c81ee00f0162014413008bc0c8003028201281ef0c3c30f044c11e0c3c1f108b80bb06841850c3c034087c0de else 0x3cc30f0c3c30f0c3c30f040c2f80c3c30f075c30f0c3c2f9085430f045430f0c3c1200c3c2400c3c04408dc2dc0c3c30f0c3c30f03682940c3c0260c3c0aa0c3c05c07e0022031c24e08a02ca0c3c26104240d6094c0f106e0096047426a0bb00a601a412d071c30f05b01d9083c24c) else (if page < 7 then 0xc3c23e0124179026c1cf0388184074001f0a8423d07b009202f830f02702780c3c25b02442f206e813d080c1740b1030f08e41c509e41010bf00f403c83010c3c041034030f0c3c22d06d030f0c3c30f0800286034430f04bc30f039007e0c3c30f068c30f08581a404980b60c3c30f else 0xc3c015066c10f0a242cc04ec1660a7c29a0c082f409bc272037c30f063c30f0c3c30f004030f02d030f0c3c30f0bd42ab00dc0c5064c171066830f091c30f09d41240b9030f0c3c30f05a030f0bb82f70bd81eb021407303b42040ac806a02b830f00e01770c3c30f01dc07803ac30f))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x96830f0a9c05f00e82bb037414e0c3c15c0c3c2a80b240ca0c2c1cd0c3c30f08c801a05041530c3c0420b6c30f0c3c143064830f0c3c30f0c3c0db0a78057002030f0c3c30f0c3c30f05e00480c3c30f0c3c30f0c3c30f0c3c2290c3c30f06b00e0079430f0c3c30f0c3c2b7016c30f else 0x118268024c0bd011c16902cc071023c1950b140e803e42d10c3c19f052030f099c19105180b508ec23c0c3c1420a8c2cf00141440a0418d089c30f0c3c28c0c3c219090830f01741c60c3c30f090417d0b2030f0c3c30f090c118001030f015830f092c30f01600600a8830f08c430f) else (if page < 11 then 0xb5c2bf0c3c2c60c3c1a8056830f0c3c30a0c3c30f008030f0c3c30f05d430f0c3c2e8092030f0c3c30f0c3c30f0c3c30f045c30f00a8021000800b06042ff0a3c1380bf41ed0c3c30f0c3c30f05902fe00601bc031811a0c3c30f029430f0c3c2460a1c30f03ec094011430f02fc054 else 0x2300cd0c3c1e10c3c30f05f830f0c3c30f0c3c1100c3c1050c3c1390c3c2af0c3c30f0c3c30f0c3c180005030f084427a0c3c30f06f80ec068030f0c3c14b0c3c30f010c30f0c3c07f0b0830f085c1960c3c1b90c3c30f0c3c3090c3c27b0c3c30f0c3c30f01ec18306501cb0c3c30f)) else (if page < 14 then (if page < 13 then 0x9f013c042c2540c3c30f0c3c20d02b421c0c3c30f02e41d308882b00acc14c09341670994112099801b075401907f42d009b030f0c3c30f0c3c30f0c3c30f09481820b681070b0c30f0c3c30f0c3c1970c3c30f0c3c1d10c3c2f10c3c2fa0c3c30f0b7c30f07801580c3c30f0a2c30f else 0xc3c30f05fc30f0c3c30f0c1c30f0c2030f0c3c2990c3007c0c3c30f0a9430f0c3c22402e830f0c3c30f0c3c30f0c3c30f0c3c30f0c3c0ab0a442020c3c30f0bb41f709c00cf01bc2ae0af430f0c3c30f0c3c2bc02bc30f01e41fb0c3c30f0c3c30f028030f086022008842ad05ac2e5) else (if page < 15 then 0xc3c2d80c3c1450c3c30f0c3c30f0c3c0f803e823a0c3c2d40c3c30f08b030f09ac0880c3c0e703fc30f012c1190b9830f0c3c30f0c3c0330c3c30f06cc0300c3c155056c062058c1de079008104382e907102b50a0c30f0c3c30f014030f02b01900c1028002083050c182730c3c30f else (if page < 16 then 0xc3c30f0c3c00d058427f0c3c30f0c3c30f0c3c30f0c3c30f076030f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0b8830f0c3c24907f830f0c3c30f0c3c30f0c3c30f06182d606741a509f430f0c3c30f0c3c30f0b8430f0c3c30f0c3c226057c0fd0b5430f053402d0ad030f0c3c30f else 0x1e803f099030f09a430f0c3c2cb0c3c26204440d8086c21208781ad0c3c21a01f42b60c3c30f0c3c14a0c3c1dc0c3c30f078c30f0c3c0530a6030f001c30f035c30f0c3c30f095830f0c3c10d09f830f0c3c257018c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c25501b430f0c3c30f))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x3a830f0a7030f0c3c30f07e829b0c3c30f0c3c30f0c3c30f0c3c30f07cc30f0c3c30f06b830f0c3c30f02c030f09b830f0c3c30f0c3c30f0c3c30f0c3c1370c3c30f0c3c30f067030f0c3c2710c3c30f0c3c30f0c3c23f0c3c30f0c3c040084020a0c3c0900a2830f052430f0c3c30f else 0xc3c28e0c3c30f03b830f06a430f051c30f0c3c2440c3c1000c3c30f0c3c30f0c3c30f0c3c1040c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f041830f0c3c30f0c3c30f0a9030f0ac430f073830f0c3c30f049430f013030f05c00680c3c30f0c3c2060c3c30f038c30f0c3c303) else (if page < 20 then 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f else 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c0130aa40030c3c30f0c3c30f0c3c30f0c3c2b90c3c30f0c3c30f0c3c30f0c3c0390c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f)) else (if page < 23 then (if page < 22 then 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f else 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f01b81b706d430f0ba813504cc30f0c3c06c021c30f00d40c10c3c13204c418900d81570c3c12e07e4201) else (if page < 24 then 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f else 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c2760c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f else 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f) else (if page < 28 then 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f else 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c18e0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f)) else (if page < 31 then (if page < 30 then 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c0ef0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f else 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f05cc30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f) else (if page < 32 then 0xc3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c1990c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f06c830f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f09b430f0c3c30f else (if page < 33 then 0xc3c30f0c3c16a0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f0c3c30f else 0x4830f04b01c2070020e032c1b00c3c11b0c3c30f0c3c30f))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x24e103e406e029013c9814c06601700a004e02200349814c06601b00b804e0220035380bc04e007a701b80bc04fb80bc04e007a701b80a404f9c06e029013ee029013801ef014809c00fb80bc05202792840e480a403200b00500250110012480a403200d005802501100129406a02d012e501a80b404b4a0350148097280d4052025ca02d0148096d014809400ba80b40520258f84663c09e02f00f804001f00b003a3809c02e00f004001d00a0032361038c8446321078c016007002000c80580280088c026007002000c80580280088c02600b002000c80580280088c02600b0038010006402c0148c02600b003800c80580280088c02600b0038010006402c0088c02600b003801000640280089902c80e40333202100c80566403201700af702b80dc02fc80dc032017ae03700b801e5c0ae01900bcb80dc032017ae03700c805f700c805c00fb807c0320178a840e6412a01900ac5012805400e006002a01200245012805401a007002a0120024a815406a0159502a806402b2a03500c8056a80d4032015d4032015002d500e806402ba8074032015e806402a00587840e1c08e02700b803c00f005001a1a10386023009802c00e003401400483021808c02600b003801000782021008802400a0030010005,0xeaa0e940e670e030d9f0d700d410d140ce50cb70c8a0c5d0c300c1a0bb60b520b230af50ac60a980a6a0a3d0a1009fa09960932091c090608f0088c082807c4076006fc06980634060505d605a70579054c051e04ef04c0049204650438042203f3038f032b02fc02cd029e02700243021501e801bc01a60142012c00c800640000) else (0xb503a80d402b6a07501a8096d406a02500af501a809402b6a07501e80d6d407a035012fa0350128057a80d4066015b501a80cc04ba80cc04a015f406a03300accc23733081cc816407201d00d00660220097301b80d4067d80dc06a0339784b65e1299784665e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e9702b80dc03e01780a804c00ede03f017803f780fc05e02bbc056027007fe02f015809e5a1299684665a111e206d01880b6580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600f006002d0150032580ac03600f005a02a0120032580ac03600f006002d0120033680b404a00dda02d0158036d015809401be80b405602595840f781ac05e02b9502a80d403a01600ac04400aab03580bc0575606b01680aeac07602d015d580bc05a02bd602f01680afb01780b40572908cca422329083ca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260124a015006801800a404c0240044a015006801c00c00520260044a015006801c00c00520240045480e4052025e4052025004d480c4052025,0xe4c0e1d0dee0dbf0d910d620d330d060cd80ca90c7c0c4f0c390c230bbf0b910b640b4e0b380b220b0c0aa80a4409e0097c091808b408860858082b07fe07e807d207bc078e072a06c6066205fe059a056c053e051104e404ce04a0043c040d03de03af038003520325030f02f902e3027f021b01b7015300ef008b005c002f0000)) else (if page < 3 then (0xc105f810407f7e07f01f80befc0fe03f01bff01f80dc03f7e03f01b80bff80fc06e02ffe03f01d80dff01d80dc05f7e04101f80dff810407e0378203f01b80bf0417a04101ede81f407a02dbd03e80f406bf407a03500ede80f406a02dfa03d01a80b6f40fa04101efd02080f403bf408203d016fd02080f406b0407a03500ec101e80d405b7a07d01e80efe80f4076035f4076035016c101e80ec06be407202900cf901c80d40537203901b8067c80e406e019e406e02900cc101c80dc033c80dc06a019e406e035014cdc25f37094cdc233fc0ee03f01bcd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b4d816c07601f00dc06402600b5b81dc06e017b703b80dc04fdc06e02700bdb81dc07e037b701f80dc02fdc07e03700bdb80fc06e027fc06e02700bdb80dc066017ee037019805edc07e037019fe037019805e6a12d9a84a66a1199a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01c00d4048014,0xd180ce90cba0c8b0c5d0c2e0c000bd20ba50b760b480b1a0aeb0abc0a8d0a5f0a300a0209d309a509770949091b08ed08be089008630835080707d907aa077c074f072106f406c706b1069b0685065705f3058f052b04c7046303ff03d003a103730344031502e702b8028b025c022e01ff01d201bc01a60190012c00c800640000) else (0x17c09e047007ef02f813c08f9e06f027812f7817c09e04bde04f025811ef813c096047a685269a129a68466980cc03601700a004d0250112980cc02e014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220032e813408a00dda05d026811768134096045a503280d405a027012c08400ad604f026812e9212fa484a692119a4844692107a401a00b00500248118088008a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008c9024811c08ba4092047022d9024811c08b47081d1818c06602b013808e04200363815c08e007ce057023801eb813c08e007ce049023801f1c0ae049023d7024811c00f9c0ae049023cf024811c00f9c09e049023d7027812408f45081d1018806402a012008a04200251018806402a013008a04200265024811400b8a0550248116a812408a005ca05502481171409a049022cd024811400b9409a049022d5026812408b4109ad042534108cd0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f807003001050018008002080f0070030010608204082021,0xe510e230df50dc60d980d6a0d3c0d260d100cfa0c960c320bce0b6a0b3c0b0e0ae00a7c0a4e0a380a220a0c09f609e0097c091808b4085007ec07bd078f0761074b06e706b8068a065c062e05ff05d105a30575054705190503049f043b040d03de03b003820353032502f702c902b3029d0287022301bf015b00f70093002f0000))) else (if page < 6 then (if page < 5 then (0x7902c8154033840b205500cf903081640ab840b2055024ec81640ae019d903c81640afe40b205700cec81640ae049b20570248067c81640ae049d903081640af840b205700cf903081640af840b2057024d902b8154033640ae055024e102c815c0ab570a4d5c2535708cef835c0be057ab01d80bc05802b814808c016ab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016d702b811c02fae07702b811fb815c08e017d703b817c0afdc0be05700beb817c0ae047ee05f02b811ef815c0a6047d703b81640af550a4d5425f5508cd5420be40ea05902ad501a807402e01600aa0520225501a805c02c01540a404400a5501a807402e01600aa05200a5501a807402e01600aa04400a6a815408a015ea0550228056e815408a015aa0530228057a81540a6045a9846ea6103a903480b405602a014c084012a903480e405602a014c084012a903480e405a02a014c084012e605702a814ed815c0aa053a785269e12fa784a69c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de04f023e7817c09e047,0xd970d690d3b0d0d0cdf0cb00c810c530c240bf60bc80b990b6b0b3d0b0f0ae10ab30a850a6f0a590a430a1409b0094c08e80884082007bc078d075e0730070106d306a4067606480619060305ed05d705c10593052f04cb0467040303d403a60378034a031c030602f0028c022801c4019601680152013c012600c2005e002f0000) else (0xb0856ec2157b0853ec214db08526c2141b084dec2135b084bec2129b0847ec2119b08446c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083840c205f010d7c2070207f030817ebc0de03f017c0b4056027007bf817c0ae04fdf03f81840bffc0c205f00fef81840be04fc205f027807ff81840be04fdf030817c0af840be05700fff030817c0af840be057027ff030817c0b7840be05b027e102f816c0af5d081f083740c205d8103e81840bb5c06e01f00ba05a02a0130039ba07d02e8137740fa05d02afd02e815409bba07d0308177e81840ba01ddd030817409b840ba04d00efd030817409b840ba05500efd03081740ab840ba055026fd03081740b75a06d01e80bc05c02d8148095b207902c8067640b204900cec81e40b2049f20590248067640c205900cec81e40c2059f206102c8067640c2059024e102c8124033e40c2059024ec81640aa019,0xc100bfa0be40bce0bb80ba20b8c0b760b600b4a0b340b1e0b080af20a8e0a2a09c6096208fe089a086b0855082607c2079407650737070806da06ac067d064f062105f305c5059705690553052404f5049104620433040503d603a80379034b031d02ef02c102930265020101d201a301740146011700e800ba008b005d002f0000)) else (if page < 7 then (0x5c01e008003881b00d00500187882040e2069f104081c40dfe207103781b6040e206f036dbc207e20ef03881be040fe071037db81dc07e03801bc0d40660277781fc0de02fef03f81bc09ffc0de04f017ef033813c05ffc0de067027ef035813c05ffc0de06b017ff03781ac09fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02fe206f03580be040fa071036f681f40da02ded03e81b409bf40da04d016fd036819405bda07103680b7881b409a02ded03e81c40dbf40e206d016fd03881b409bc40da065016fd03681ac05bf40da06b026f103681ac05bc40da06b026da81d407a03701b00d604a0157481a4092029e903c81a4053d20790348127c81a4092029e903881a4053c40d2049014f481e40e2069f207103480a7c81c40d2049f206903280a7c81a40ca049e206903280a7881a40ca049f20710348197c81a40ce049e206903380a7c81c40d2067b303980ec06e034019c08c026b284a6c80e403a01b00d00650220092c6153b1846ec6103,0xc2b0bc70b980b690b3a0b0b0af50ac60a970a330a0409d509a70979094b091d08ef08c1089208630835080607d807aa077c074e071f06f006c1069306650636060805d905ab057d054f052104f304c504970433040403d503a603780349031b02ec02be029002620234020601d801aa017c014e012000bc00a60042002c00160000) else (0xf207703a81a6ee16fbb858eee133bb8456ee103bb03d80fc07803b81c80cc056f703b815c06fdc0ce05701bfb81fc0ee057fe07702b80dff81dc0ce037ee07302b80dff81dc0e6037fe077039815fdc0f207701bfb81e40ee057f207702b80dfc81dc0ce037fe07903b80dff81e40ee057f207703980deea163ba840e040fa07903add01e807c03a81c80c805401a7a81f40ea035f503e81d40abf40ea05501afd03a819406bea07903a80d7d40f207502af903a815406be40ea06501afa81f40f2075fa07903a80d7e81e40ea055ea07302a80d7e81d40e6055f207503980d7e81e40ea073b903c80f407603a01cc0a4032b8859ee2161b8855ee2155b8853ee214db88526e2141b884dee212fb884b6e2129b88476e2119b88446e2107b802000e206e03601a00a0030b803c010007103701b00d0050b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030,0xb480b1a0b040aee0ad80ac20aac0a480a1909eb09bc098e09600932090408d608a70878084a081c07ee07c00792077c0766073706d306a406750647061905ea05bb058d055f0530050204d404a60478044a041c03b803a2038c03760360034a0334031e030802f202dc02c602b0029a0284026e025801f40190012c00c800640000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x2fc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbf81bc0be03fff03f81dc0dffe07f03d817ffc0fe07b037ff03d81dc0dffe08103f81befa179be85c6fa161be8526fa141be84befa129be8466f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81d40da03dfa0750368177e81ec0da03dfa07b0368177e81ec0ea03dfa07b03a8177e81ec0ea06dfb03f81ec077f607f03d81aff81ec0d605bfb03e81ec077f607d03d81aff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2173bc85c6f216bbc8586f2157bc853ef214dbc8526f2141bc84def2135bc84bef212dbc84a6f211fbc8466f2111bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f904081e40d3f207903b81a7c81dc0ea059,0xc260bc20b5e0b300b010ad20aa30a750a460a300a1a0a0409ee09d809c209ac0996093208ce086a080607a207740746071806ea06bc068e06600631060205d405a505760548051a04ec04be04a80492047c04660450043a0424040e03f803e203cc03b603a0038a0374035e034802e40280021c01b8015400f0008c005d002e0000) else (0xb704b821c02fae0b704b821edc13e09700beb826412e017d705b826412f3e09904b805f5c13e09904bdb827c1320979f04c825c10fea0d505a8257641aa09904ada02701300950490210029aa0b504a80575416a095042ea82d413a095d504c825402b6a09904a80575416a09904aea826412a085b504c825410b3a09904a80575413a09904ada8274132095ce057027811e08a043003b3015809c046822810800cc8054026011208604200231814c096047022010e006c4052025011808804280130214bc0840f0010004081f80f807803801030010004081f80f00700300102040e2061020c04102079030c081e40c20418103c81c40830207903881860208103e8186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe141bf84a6fe119bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03e,0xcd40ca50c760c470c180be90bba0b8b0b5c0b2d0afe0acf0a790a4a0a1b09ec09bd098e095f0930090108d208a30874081e07c80772071c06c606b0069a063605d205a305730544051504e604b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c601b0019a0184016e01580142012c00c800640000)) else (if page < 11 then (0xef057829c11fde0af055829efc15e0ab053f602f01600ad0550290119780b005682a814808c0167602f01600ad0550290059d80b005682a814808c0167602f01600ad0550230059d80bc05802b414808c0167682f415a08ded056829411bda0bd05682afb415a0ab052de82b41560a5ea05d02b81580ab051022ba81740ac055828811402aea05d02b81560a204500aabc15a0ab015dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a604400a3a01700b00548290110028e90548224053d20b905480a7a41720a9053f302d81500a7051021804dcc0b6057029c1440860135b82bc14e027e7054829c10fce0b7054829ebc1520a7043dc82d41520a5e405a02b014a0a20420092d415a0a5012da82a414a025ad054829404b5a0a90528216d415a0a9052ef02f814009f04b023803db80bc050027412808c00e6c02e014009904b0250111700a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c8264112019b904c825403332095044806764132095044d0826412a019b904c825c0333209704480668413209700ccc825c12a019f706b82dc12fb20d704c825ed813c09804b824810c016d605b027812e092043005b5c16e09700beb825c10e017,0x10040fd50fa60f770f210ecb0e750e1f0dc90d730d440d150ce60cb70c880c320bdc0b860b570b280ad20a7c0a2609d0097a092408f508c60897084107eb07bc078d075e072f070006aa067b064c061d05ee05bf0569051304bd0467041103bb0365030f02e002b102820253022401f501c6019701680139010a00b4005e002f0000) else (0x6082f415a09dc105e82d407bfa0c105e82d70417a0b504ee082f416a0adfd05e82ec16b7a0bb05a82b70417a0bb01efe830417a0bbc105e82ec15b820bd05d82d7001720b605a02a0130038f805c82d81680a804c00e3e41720a904cfc8304172099f906082e4153820b90548267e41720b504cfc82e416a0a9b905a82a4133f20c105c82d7041720b504ce082e416a0a9f905c82dc153f20c105c82df041720b7054fc82e416e0b5b905b82d4153820b905b82d70417e0b905bfb02f81700b7059029806dec0be05c02dc16409601b7b02f816e0b2053025806dee0b705380dedc14e09701bfb82fc16e037bf05b825c06fee0b705980dedc16609701bfb82e416e037b905b825c06f720b705380dff41ea0bd05ae082f41720b5bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0b204a00d3d01700b50590290128034f405e02d41640a404a00d3d417a0b501ade82d412a035f505e82d412bea0bd05a8296f416a0a504afa82e416a035b905a825406be40ba05b02d01660a20497902e816c0b30510248065820bf05882bfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05f02c015e0aa04700bbb817c0b0057829811c02e,0xe570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520bfc0ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09d009a109720943091408e508b60887083107db07850756072706f806c9069a066b063c060d05de05af0580052a04d4047e042803d203a303740345031602e702b80289023301dd01ae0158010200ac00560000))) else (if page < 14 then (if page < 13 then (0xdb067832c097b60cf066832fe41d20d9064f403601a00c90630310111d00d8068032418c0c40246c03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20c90448127a41b20c9024f48364192089e9064831c093d20d9064831f641ae0c9063f303381900c7061021808dcc0d6064031c18408602373835c18e087d7067831c08fae0c9063811f3c1920c7023eb833c1920c7e4066032018a0c204201135419a0c5042ea832418a045d5064831410b9a0c906282175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e014004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820bd058e082fc17a0a1c105f82f41630107f830417f800bf05d02d815c09e01f7f02fc1740b6057027807dfe0bf05780fffc17e0af04fff82fc1760afbf05d82dc15ffe0c105f80ff0417e09f01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05d80fffc1820bf05de082fc1760affc05e82e81680ac04e00f3f417a0b504ede82d415a09dfd06082f407bfa0c105e82770417a0ad01efe830417a0ad,0xed40ea50e760e470df10d9b0d450cef0c990c430bed0bbe0b8f0b600b310b020ad30a7d0a2709f809c9099a096b093c08e608b708880859082a07fb07a4074e06f706a0064905f2059b056b053c050d04dd04870431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170011a00eb00bc008d005e002f0000) else (0xd906b8354193c20d906b8357841be0d906bfb03781b00d7069031812dec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adee0d704b815f5c18e09702bfb835c18e097df06b825c0afee0df06b815fdc1be0d704beb834c18e097f706c835c0afee0d906b825f641ae0c702bfb83641ae0c7df06c835c0afbe0d906b825fdc1be0d906bfe83d41ba0d5e106e83641abe80dc06c03541a40c402a6e03601aa0d206202500a9e80d806a834818809402a7a03701aa0d206202500a9e80dc06c035418809402a7a835418a095f506e835412bba0d50628257d41b20d504afa83741b20d5f506a834c12bb20d706a834fc81b40d606a034c184092f206d03501a60c2049014b6c1ae0d3029f9836c1aa0d3db06b83541a7dc0de068033c1940c60477703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e02777833c19608fef067832c18fd80dc06803341940c40467603701a00cd0650310099b80d0066832818808c02676034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c02676833411a04ded066831411bda0cd0658137b419a0cb062ee83341960c5,0x10040fd50fa60f770f210ecb0e750e1f0dc90d730d1d0cee0cbf0c900c610c320c030bd40ba50b760b470b180ae90aba0a8b0a5c0a2d09d70981092b08d5087f0850082107f207c307940765073606e0068a065b062c05fd05a7055104fb04a5044f03f903a30374034502ef0299024301ed0197014100eb00bc008d005e002f0000)) else (if page < 15 then (0x3fc1be0d7067ff837c1b60cfff06f836c1afbe0db06b833ffc1c20df02fff83841be09fe106f833c0bfc20df067827ffc1c20df067f0837c1ae05fe106f835c13ffe0e106f835f841be0d7067ff83841be0dbe106f836c19fc20df06d835ff01c00dd06d035013805cfc07003741b40cc04e0173f01ba0da06a033013805cfd06e833413bfa0dd06a8277741aa0cd02eee835419a09dfd06e835419bfa0e106e8277841ba0cd04efe83841ba0cde106e83540bbc20dd06a8277f41c20dd06af083741aa0cdfd06e836c19bfa0dd06d8357741b60d5066f083741b605de106e836c19bc20dd06d8357e81bc0dc06d834819405af807003641ac0d40640163e01b20d606a0320130058f906c82640b3f20d90648267841b209902cfc83841b2059f90708364133c20d90648167841b20c904cfc83841b20c9f906c8354133b20d50648267e41b20d5064f083641aa099f907083641abc20d906a8327641ae09902cfc83641ae099d906b8324133f20d906b8327841b20d702cf083641ae099f907083641afc20d906b8327641ae0d504cfc83641ae0d5,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba0964090e08b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a051404be04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 16 then (0x3c41de0ed074c041fe0f1077ff03c01de0ea07303380ddfc0f007783a81cc0ae0377f03bc1d40e606702b80ddfe0ef05781bffc1de0cf037ff83bc19e0aff107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833ff01e00ed075039019806cfc07803b41d40e405601b3f01da0ea072033015806cfd07683340dbe20ed05681b7c41da0cd036f883b419a0adfd07883b40dbfa0f107682b7f41e20ed066fc03c01d20e607203200d1f00f007483981c80a80347803a41cc0e406402a00d1f00e907303901900a8034748324152069f907482a40d3f20e906481a7e41d20c9054f883a4152069f107483240d3e20e906482a7e41e20e9034fc83c41d20a9f907883a4193ec0ee074039c18c0a60334001c20de06e03601a00a08003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307083741420618083841ba0618083841ba0a1e106e83440c3c20df0688187841be0d9050f0837c1ba061e106f837414301070837c1bbc20df06e8347801be0da06b033813c05efe070037c1b40ce04f017bfc1be09f02fff837c19e05fff06f833c13ffe0df06b817ffc1be0d704fef835c19e09f,0xed60ea70e770e210dcb0d750d460d170ce80cb90c8a0c5b0c2c0bfd0bce0b780b220acc0a9d0a6e0a3f0a1009e109b20983092d08d70881082b07fc07cd079e076f0740071106e206b30684065505ff05a8055104fb04a4044d03f6039f03700340031002e102b202830254022501f501c60170011a00eb00bc008d005e002f0000) else (0xf907483640f30107c83a40f30107c83a4173f20f505c81e7e41ea0d903cfc83d41d2079f907a83a41730107c83d40f30107c83d41d3f20f705c81e7e41ee0d903cfc83dc1d2079f907b83a4173f20f70748366020f907b81e6020f907b82e6020f907b83a7e41ee0f503cfc83dc1ea0b9f907b83d41b3f20f707a83a6020f907b83d7f81f00f7079039816c076f807b83c81cc0d605b01dbdc1ae0b703bff83dc16e077ff07b835c0effe0f706b82dffc1ee0f306bfc83dc1ae077f907b835c16ffe0f907b81dffc1f20f705bff83e41ee0d7fc07c03d41e40e406a01d3f01f00f50790390168074fc07a83c81c80d405a01d3d41aa0b503afe83d41aa075fd07a835416bf20f505a81d7e41ea0d503afc83d41aa0b5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0f3fa07b03d01e60d205901ca000f107703b01d00d00584001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e10107883440e30107883a40e30107883a41a30107883b40e30107883b4163e20ed07481c7c41da0e9068c041e20ed074f883bc1d20718083c41de0e9,0xda80d790d490d190cea0cbb0c8c0c5d0c2d0bfd0bce0b9f0b700b410b120ae20ab20a820a530a2409f509c60996094008ea08bb088c085d082e07ff07d007a107720743071406be0668061205e305b405850556052704f804c9049a046b043c03e6038f033802e2028b023401dd01ad017d014d011d00ed00be008f005f00300000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x4041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff06f82fc0fffe0ef05f81fffc1de0df03fff83bc1be0bfff07b82fc0fffe0f706f82fffc1ee0ef03fff83dc1de0bfff07d837c17ffe0fb07782fffc1f60f705fff83ec1ee0dfff07d83dc1df0107f837c0ff0107f837c17f0107f83bc1bf0107f83dc0ff0107f83dc17f0107f83ec1bf0107f83ec1ef0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41da0bd03efe83b41ba0bdfd07a82f40fbfa0f506e82f7f41ea0ed05efe83ec1ba0bdfd07d83b417bfa0fb0768377f41f60f505efe83ec1ea0ddfd07d83d41dbf80fb07903a81b40ba03d7f03ec1e40ea06d02e80f5fe0fb06d81effc1f60f306dfe83ec1e60dbff07e83ec177fe0fd07d836e000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f40740360170078,0xe9f0e6f0e3f0e0f0ddf0daf0d7f0d4f0d1f0cef0cbf0c680c110bba0b630b0c0add0aae0a7f0a500a2109f209c3099409650936090708d808a908790849081907e907b907890759070206ab065405fd05a605770548051904ea04bb048c045d042e03ff03d003a1034b02f502c6029702680239020a01b3015c010500ae00570000) else (0x3ae056ea8353aa054e9834ba6052e7833b9e04ee683339a04ce5832b920c8e481238e0c6e3811b8a0c4e0830382040df82fb7e03ede82f37a03cdc82e372038db82db6a0b4da80d3660b2d980cb5e0aed780bb5a0acd680b3560aad580ab520a8d480a34e0a6d3809b4a0a4cc826332018cb825b2e016ca82532a0148003fc1fc0fd07e03ec1f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a60d2066032c1948083c41c20c18083e41820818083e41c20818083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20818083f41f20c18083f41f20f18083fc182081,0x121e120811f211dc11c611b0119a1184116e11581142112c1116110010ea10d410be10a81092107c10661050103a1024100e0ff80fe20fcc0fb60fa00f8a0f740f5e0f480f320f1c0f060ef00eda0ec40eae0e980e820e6c0e560e400c480a5008580660046802700240021001e001b001800150012000f000c00090006000300000)) else (if page < 20 then (0x70835c13206102b80677c1ae09902f815c033f20cf04c81e409e019d706782640ae04f00cfc83341320790268067f419209903e8124033ae0c904c815c092019f106382640e204700cfc83041320790208067bc1820990378104033d20c104c81a4082019e106082640c204100ceb83041320570208067e417a09903c80f4033ae0bd04c815c07a019c105e826408203d00cfc82dc13207901b80678416e09903080dc033ae0b704c815c06e019c905b826409203700cfc82d413207901a80672416a09902480d4033ae0b304c815c066019c9056826409202d00cfe82a413207d0148067e415209903c80a4033e20a904c81c4052019e105482640c202900cee82a413205d01480671415209902280a40336e0a904c80dc052019c1053826408202700ce4829413204901280670414a0990208094033f20d704b81e40ae017804201008203fe07efe83f3fa07cfd83ebf607afc83e3f2078fb83dbee076fa83d3ea074f883c3e2070f783bbde06ef683b3da06cf483a3d2068f08383be0deef817bba0dcee8173b20d8ec8163ae0d6,0xc7b0c320be90ba00b570b0e0ac50a7c0a3309ea09a10958090f08c6087d083407eb07a20759071006c7067e063505ec05a3055a051104c8047f043603ed03a4035b031202c9028002690252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x18608bc3005e0022c0814608ba3005c9802fec1f20f103d81e40e3f60f906b81ec0f2057fb070835c0f606102bfc83841ae079030815fec1f20d303d81e40a7fe0e106481fc0c2049fb07083240f6061024f7838419206f0308127c41ae0c9038815c093f60f906281ec0f2045f907883040f2071020fc83bc1820790378107e41ae0c103c815c083d20d706081a40ae041d706483040ae049020fc838417a07903080f7e41c20b703c818406ff20d705b81e40ae037f106b82dc0e205701bf0835c16e06102b80dfe41820b703c810406fc20c105b8184082037d706082dc0ae04101bf0832416a06102480d7ec1820b503d810406bf60c105581ec08202bf907882a40f2071014fc838415207903080a7c41c20a90388184053f20df05481e40be029f106e82a40e205d014fc835c15207902b80a75c19e0a902b813c053f20c705481e408e029f106382a40e2047014f8831415207102280a7e41820a903c8104053be0c1054817c082029d705a82a40ae035014ff83e413207f03c8067ec1f209903d81e4033fe0f104c81fc0e2019fb07882640f607100cfc83c41320790388067dc1e209903b81c4033f20ef04c81e40de019f907682640f206d00cff838413207f0308067ec1c209903d8184033f20e104c81e40c2019f107082640e206100cf6838413206d0308067e41be09903c817c033f60d704c81ec0ae019f906b82640f205700cf8835c13207102b8067bc1ae099037815c033d20d704c81a40ae019,0x1115110010eb10c910b4109f108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 23 then (if page < 22 then (0xfe07001f80c1f00e003c0183801ac06002b7003500c0054fc06601f0099f00c803c0123801900600247f030c0fdf80c303e7c030c0f1e00c303870030c0c1c0060021ea030c0a99c0c302766030c099900c30246b03000ac040cc0600130081860c00207002d80c0036d605b015806d980b602600db0016c04001b7002d00c0034c305a00d38015c0600176182b805d800ae02000bb801580600166602b009802cc305600b3e01500780147802a00e0028c80540120051860a80146002a0080028fc05181f3e0146078f005181c380146060d6051815b50146054ce051813b3014604cc805181230c14746043c3011e0028c08180040011db028c06d680a301a57028c05d580a301654028c051c009803000628c130018e004981830c12786013c004981028c12746013,0x950092108f208c3089408650836080707e507c307a1077f075d073b071906f706d506b3068406550633060405d505a605770548052604f704d504a604770448042603f703c80399037703480326030402e202c0029e027c025a02380216020101ec01d701b501930171014f012d010b00e900ba009800760061004c002a00150000) else (0x56a2abd682aad562a0882eaa14fc417050228015500a56207a7c20781810c006a54205810108004a002000809fc4eb9d44d513bcec0f603b4d4260cc0256cac24cc98242c84238c7022ec5c224c4821989665806c016219107e0f10244a32803400a10207ebfa0f87e01e6f983b711ff983b98f817c03eee074bdb0e8fa41c788e7a21c688e63805c00e38e1bc88cf8e1bdf183798c8164032de86ca231de06c62318c0160030d906a3b10d3f5019d889f4e19c889e26053009b3a193e70325c98627920c471217fe202fdbf85d2217bf05d30b025802d740b56d415f883e0e047003abe155d54209820110008,0x767074f0737071206ed06c906a4068c06680650062c060805f005cb05a7058f0577055f0547052f051704ff04da04b6049e04790455043d0426040f03eb03d403b003990382035e033a031602f202db02c402a0027c02580234021d020601e201be019a0183016c0155013e0127011000ec00d500b1009a00760052003b00240000)) else (if page < 24 then (0x1a30cee249d18679d14677d10675d0c673cf0663121e76330890f3b198f3a198739197e42061010b31193f3019372f192f2718e4477938c77930c6e23bc98639c9463511de4a31bc740ba01d63a313e38312e36311e34310e26309e24308e22307e20306e122ffe102fee0e2fde0c2fcdfe2f5dfc2f4dfa2f3df82f2dea2ebde82eade62e9de42e8dd62e0888eea16fc447748b7a223ba45bfba05bb111c440a20115c02d5887edf16a443f6f8b576f0b4e21fb785a9b745a787813c01eb5459510eda82c98876d41656d3164e1c04e0072ca1606c915fec015ac4275f8ad2213848124012,0x725070006e806d006b806a0067b0656063e0626060e05ea05d205ba05a2057d056505400528050304eb04c704af0497047f0467044f0437041f040703ef03d703bf03a7038f0377035f0347032f031702ff02e702c2029d02780260023b021701f201cd01b5019001780160013c011700f200da00c2009e0086006e004900240000) else (0x4d0068016d0068016240132405200992019004d2019004d2009002e401200592009003d2009003e40120078e017003c500a8016500a8016a00d002d1808e1400b02021008802400a00300127207901cbab1d0fa11cb44d7d08e5f3503a80d5cb8e32267e5c71be58717133f2c38cccc0e603371a38289978c1c0c4cbc60e0bc58e02265e2c7039901c8064e086ef130f04378f02377f00376ef036d896f781b77771b644b7bb8db7bb0dae25b9681b405adb86c712bedc364eda363ed8362ed6361ec83598957641ad7631acf621ac7611abf5a1a7c49fad0d43ac8d3fac0d3bab8d37a80d1624dd4068dd3c68bd38689d34687,0x79b077a075a07450724070306e306c306a40683066306440623060205e205c305ae05990542051e050604e104c904a5048004680443042b040703e203bd03a5038003680344031f030702ef02d702b2029a0275025d0238021401ef01d701bf01a7018f016a0152013a0122010a00e500cd00b5009d008500600048003000180000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0xa204d024f1028813f0814409f4409e049a204f026fb01d80afb01980afd80fc077ec07a03bf407602be2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b84082021c202100cc101080670808403b0404201d8403a019c202100fc201f00cdd00e8057d00e8057a015006ed816eec0773e01f9d00ec680b403a00f007002400ab603bb601dec03bf00ee88146c40634202188014006002000700300114404388086880271004c2009a200dc401b0803740138803e1007f80363c01f3c05e00f9e01f007de01f007cf007801ef007801e3401b3405a00d,0x7540733071206f106d006af068e066e064d062c060c05eb05ca05a90588056705470526050504e504c504a40483046204410420040003df03bf039e037e035f034a03350320030b02b402a0028c027902670252023d022801d101bd01aa019601830170015c014901360125011200ff00ee00d900b8009700770056003600210000) else (0x8d044e8823ec411f4208f8f044c782373c15e08fcf04f823ebc13e08faf047821e7c11e087cd05682373413a08dad04e82373411a085ad046821724152089c904c8226a4132089a9044821664112085c9044821ea411208799044821e9412a08595046821708144092045021810986087a3043e182168c10bcc0a6033ee073019f503980cfa81cc0a7ec0ea073d604b015fb03580afd81ac097ec0de06bf606d035ef03681afb819c08fbc0ce047ca045012f503281176819408bd40da065b101c80d40660320108045cc0d7cc0cfac0cfcc0cbac0cb9c0cbec0b604bf605b029dd02d814ef81740b7c40c2051e2051024e102881278814409b840a204d,0x7ec07d707c207ad07980783076e074c072a070806e606c406a20680065e063c061a05f805d605b405920570054e052c050a04e804c6047d04680453043e0429040803e703c603a50384036303420321030002df02be029d027c025b023a021901f801a1018d017901650151013d0129010800e700c600a500840063004200210000)) else (if page < 28 then (0xd106783274419e0cdc3021e9830f2c1878e0c3c5061fd82ec1577e0bb055df82ec167f60bd05dde82ec1577e0bd05df88304163e20b1054e082c4153e20b1056e082c415be20b1057e082c415f620af056d9828eac1474e0a3a5051f08304143c20a104ce08284133c20a104ee0828413bc20a104fe0828413fbe0bf04fef827c11fbe09f04bdf827c12f3e097047d0827c12fba0bd04eee827411b7a09d046ee827412b7a09d04ace825411b4209d04aed02e813c09c049022b6c177b609fbb04fed8276ec13b3e09db3049cb824f401600a00470230111a20b1d1050d882874411362089a1044e88236c411b4208d,0x77c075a07380723070e06f906e406cf06ad068b066906470625060305e105bf059d057b05590537051504f304de04c904b4049f047d045b0439041703f503d303b1038f036d034b0329030702e502c302a1027f025d023b021901f701ae01990184016f015a01450130011b010600bd00a80093007e00690054003f002a00150000) else (0x99028c0f6034019fc83a4146069014ca01f20f107480e00600290130022f81700a303c81dc0afa80b4051827012bb00b8051828012c08800c6082f416a0a303881b70417a0b005182300e206d0164001fe0f6077033c17c0bd05182700fd6205181e40ee06a03200def81600a304700ba000f1076034016007903480a6e01600a304400a3f41e20c1058028c059780b005682a81480a1016460146098030812407002000b0023041700a303c80e406f820b80518264051ac0a304f026012f700b0054828c0e2069b0038014608003e81600aa05000cfc83c41700a30147083741aa0ba051827bf01f00f207202f01700b505180d2f00f804001f40f206802c00d40537807c035c1aa0b8051828011008003e81a00b002900c5e01f008003e81e40d005801c00d6c00e004001e40c205e0280067b01a00cd065031015a04cf5079834fdc1ea0f3ed07582afb41d60cbed0748397cc147e60c3eb051f5830fcc1d7ce0a3e7061f9839fac1cfca0a3e5061f98397ac1cbce0e5fb06d832fec1b60d3db069832fec1be0dbfb06e836f741b60cbdd06d834f7c1ba0dbf10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cf,0xde00da30d670cf60cad0c710c1b0bd20b6f0af10a9a0a5e09fa09be0975091f08ae0865082907ed07a4073306f706ae063e05cd051b04aa044603f003ce03ac038a036803460331031c030702f202dd02c802b3029e02890274025f024a0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))) else (if page < 31 then (if page < 30 then (0x6a033018a0a3fd07883b81d00d005801c2500a803400e006a03001480160607203501980c80420115f01f808003e81d00d806102680f3fc1ec0db06c035c1aa09602b4001820be05d82c015a0a00207602c014608c0165f01f80f1058028c11808003a017009a035f1051823c0fa06d026f703781a00cf063022409d0006082f01760b00578280081780b00518230059b80d806a83481880b502a6c02dc14009904a02200312805401a007003001780a400f2805401a007003701800bc052008ff07883841b00d706802800c10007f83841b00d706802800c1f20d50518264069f20f105802a4146099f907883b81c20d005802a40e12807c83c41d203801b80c005e0290046b831c146049023e7032018e0a30278127c41da0a3036f8834414607902ce4028c0f206102cf7035c1a00c905182380e206f017ff83b81ae0d0067832411c04ea6033014606c02e014009402dfd07603541a00cd0648230099f80f807a83c81c80b403e81e7841be0d705d027012408ae106f83681ae0ba04e0248115fe0fd06f036c1ae0d5065016bfc1e20e106c035c1aa0d005d028c14009eb005182300e206d026dc01e008003881a00a004d01800b7a01b00d7068033c1920880247203501980c804201100480140060027403041600a905302901337007e830414608003881a0059fe0d806b835419e0a304401c40de06d02476028c11e02ccc05181c40da02db803c010007f03881a009e030a905181fc0e206fa305081f40e206df907403541a00cd0648318091fc0e004001fc0ec06e03081780b805801f0082000f906e03401920a30500182000f906f028c13208902c815e000de06c03401460a00304001f20f606b82e014607d03c01d406b7804001fc0fa079034012407003701a80665006801c00dc06a03001780b4052008ff07703741b60d0067823809d0007d03d81e00be057028c0fdd5c4e7cbc4d7c6c4cf3fc5030007883b81d00b005181e40e0069,0x1657162815d2156e151714a6144313df13a3131812cf1279121511d91183112d10c910580ff50f910f550f0c0ea90e2b0def0da60d770d3b0cff0c8f0c2c0bc80b650b020aac0a4909e6095c091308a2083f07c3076d0709067f0650061405b00574053804d5043e03da0376031f02a102160198013500d100b900a1008900710000) else (0x1fe0ee070834019e0c6047013a000fd07d03d01e20d506681f2c20f004001c40d806802800c2800c004001fc08203801b80c0041d00d8064822010c08402a0130091a808604201533010c0840265a02181080349a02d00fa07901e00e006a02400a5801c008003c81840ae04f004fe83c41c20d806a82800c19a0c905802b414008e044600218108040e00510218108060ff07b03601ae0cf06302580adf00e004001fc0f206803081600ae038004c001fe0fd06d03041700b505802801380920457f83681820bf04e02481150007f83f41c20db06802800c1d00b805a82b41520880147d837c17e09c049022bf41f20f407883601920b803c5d40e406a03301900840229904b82100300179702b80e204f01f00c005e0260077f83041780b805802800812f07802000e206e0340140061580a20430210059fa0e106082e016a0b00207f83b81b60d0067831811c04ec105a02a413809904b022010801800a7e83841b00d50680304140060b883f810007f03b01b80bc03efd07883b01d00d005802040f2061e806c035419a0c90440122a414e08401b809ee016a0ad0548298110028b101e40ea06a03301900840350116302bc14c096044021c00d4105601b00780300168090019c20dc06c034014008103c81c6e01680a004e026412c0880420060029fa0f106082f01700a00207e83841820bc05c02c0081e20b805482981100690144c825c10803700bf603701a00cd062023c099f20f105c02a414c0880147f82e016e0b2053025806d300860420062d810c08401b640218108048e106482e01320960440063b01b80d0062030011804c0205c02d014009c04c82581240880420060029f20d806483181880a90440123601aa0c105a828013208800c50414608003c8167c41920a30145f81fc0bf04001fc0ec06e02f00df381980cb051f602c014608c03e81b409b4609700c805fb01b80cd065031015a04c,0x15dd157a151614b2144113d113a21373134412d3126f121911c31194115810f5106b0fd30f7d0f190ec30e7a0e170dc00d840d130cbd0c590c1d0bc70b640ae70a840a2009b0095a091e08c808570801079d073a06bd0667061105bb057f052904d3047d044e041f03f0039a033702ad024a01e701aa017b010a00db008500560000)) else (if page < 32 then (0x1f20f107403601aa0c1051822010206102b00d6360aa03500e805802b011002a000c105d82e01600a00205f02000ff07e03d81e20ee06f036c1a00b005181f80e807002e00f3c41a20c10518207fc1ec0db06c035c1aa0c602b6b83541a20c105a828c031ae0d506082d41400990440062000ff06b82e014609903481240532805c02c014608802480dc06a03001780b4011fa0d506082e01460349402e01600a303400dc06a03001780b4052008a7052019c0c802f01740b005002781340920460070023301900c105e82e01460a004b02200b8058028011805a0180046b02d814609e04c825c06fc00ce06401840bc05c02c014009e04d024811806002000700238014609802f01700b005702800e006e0088003fc1f80e806b82e01680a303c4a00f204901c00dc06a03001780b40520089402a014607902480e006e0300178022500a803c812407003701800bc052008fd06e83681aa0ba04f0248115c009803081780b805802800e004001900a0023e81bc0dc06d83481950007f83c41b00d706482e01460788003fc1f20e806c035c170078b405180b4052025d6067031c1472905701b807c030017809801d2905601b007803001680900190007e83e81e20db06682f00f99a0c5051812408b6f8b2609e04e01840436f8b2609e04e0078039f20f105c02c01520a60520222f81700a304f026006d0007f83f41e20ed06802c01580a805181e40e005001e00e005e02d01480900400088003fc1e20e806802c01460700274001fe0fd07883401600a303801840a30007883b81600a303c81c00d2029ff07c83041460369603c41da0ac05180f006002d01200330417a0b505181f2000d806802f41740a305002780c1be0dd05d02781380920456b0218108056f005702000e206e03400f805e026004d7021810802ef004302100e19c086042013b8010c0840304001fa0fa07a03c01d40e405e02b00f9800a90538210080036fc051021810807cfe051021810807ef807002000fa07903b01a00c205802a8027fc1b00d7069031812c056fd07803b40dbc00d404001f40f206102c01540a00440100053c01da0ea07203301597807c02000f206802c015c070037d406603141840a50420112000ff07e83681820b805802801380920450103f419a0bc05802b414802c,0x1a31199a193618df180617ca1767171116ae163d15a5155c14c41412134712f11226119c112b10a010220fa40f410eaa0e610df00d8c0d500d210cbd0c590bf50bb90b6d0b210abe0a75096808f70879080807cc074e071206a1064b061c059f05700541051204e30465041c03e003a4031a02c4029501fe01b5014400ee00560000) else (if page < 33 then (0x1600a303e81c40dbfe0f106082f81700a00204a02200a802800e006002d01580a404c0200070022300ff05c028c13007903b81600700270100023d81ac0b805182600f20778003d81e20e106f030414607e0288126580fd07883b41580a301e00c00557807e83d416a08003c81a00b0038fd05c028c128034ff07b828c0f20779403f41700a805182740d003801800b4052026ff06082e014607903b815fc41920b8054828fe41920b805802a4147fa0dd0308177d01780b805180d29f028ff41e20dc068028c11804c0248116f011807c02e014608003e81e40d005801c00a4041a80a303e81e40eb600a605201d80e0068028c11808003e81a00b005001680a4041700a303c81a40936007002000fa06102c0134041f00f005c02c01460680145c028c12c07903b815ee014607903881a7b01b80d0062028c11804c8c03e41e80b805181f40f207502c00e0040008be03d41ba08003e81c409a04101adf01f808003e81d00b804d02080b6900e106c835c14607902c0134052008f806b02e014609603c80da900c805181e40b0057028013c052008a403200d005802b814009e04900452019006802c01540a004d02480222005002780bc0520200060022c007f03c81840b8058028013c041d00d906803381880a304c8123a01ac0d006703241880a30440123fc1e20cf0648304146079034d801c008003081780b8058be03c41da0bd05182000fa07402e00f2c00f106082a414609904001f40c205802a80a403360070028c10007d03081600aa04900cde41fe0f106082fc1700a304481f40f206102000f00700300140080033fe0d706082e0146036f106082e014607d03c81d40b003801b80a0041700b005180640131905701a00a003e01c00c005e02d014809804000e0046a03041460a104a8053f41f20c105180d3fc1e20c105182040f206803081600a0049023811403200e8c83800c205e02e01600a0020ff078835c1a00a302380bc01ffe0f106b83401920a3017803ffc1e20d7068033c19208e0274402000f107403401600a304081e40c203001780b4040008fd07883041700a302000d22006102680c005a0200070022000f907b03601aa0c105a81e2000f906082f81600990207e03e41e20e906c03041700a304081840b005602a00d6f816008803f01ec0f1077035c1820b805182040e806102c014006a030016008001d7c08003fc1f80f607883b81b60d706802c014607e03a01c00b803c,0x1be11ba51b4f1aaa1a1219bc193e18cd185c182017e4174c16f616ba16711642160615ee157e14d9149d13d11395133112db129212561200116810f7108610080fb20f340ec30e520dee0d7d0d1a0caa0c470bf00b720acd0a4f096909200889084d079b07520716065805f40591052e04cb040c03b6035202ee029701e600d90000) else (0x3fc1e00c105f02e01600a30500264080029c1051826410c08403e81e40ea034f4060828c1320860420150069f80f807803801820bd05c02c014609904000def00f804001e40d006102b80e006ff80f807803801ae0c105e82e01600a304c825c100038,0x316028c021c01b9012200b10000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2118 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7863 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x8001000000000002410100090200000000000000000000010000020000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7864 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7864 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7864 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7864 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7864 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7864 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7864 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7864 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7864 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7864 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7864 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7864 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7864 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7864 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7864 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7864 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7864 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7864 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7864 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7864 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7864 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7864 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7864 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7864 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7864 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7864 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7864 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7864 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7864 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7864 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7864 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7864 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7864 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 6, refAt (2112+i.val)<7864 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2118) : refAt i<7864 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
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
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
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
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

theorem seedOk (f : Nat → Bool) (h : ∀ j<7864, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2118) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7864, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2118
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a5041e82544124e09af014e8261c1322108904db8257412aa0dd504a58374c127e0dd1049b8373c1266098105568097c13060fe3049680ae4125e0521039381cb4131e102f082b825ac154a02c5016080afc193e01cb04c682394136a097300e4806d40476035d00ca8068412ce097704cc80e3612de033984b18247a05730cd5063a800a4045f01410023406f615660e3107148221c110a067b03e54049e1c620e2906ea837441a8e0d43078d83ebc204a05c3055981f34155a084d01174032e1b920ab108448350c1a8e0fa1072e833a41baa0dd1006581e0c0f0e077503c5836ec155a0f9d064680d640702039501d180ea4040a01ab05528049c03770f1f078d4049e00fa0dc905588422415260e5d0674801a4051601c705598406c1db2072d055a82aac0a42025f072b4032e1b320cbd06a18351c1f42007d06e482ac421120a93072e833a415420a81053b838dc1c520c610296813cc09e204f5055682a6400d2028b05598049c0196038d01ca80e5c073e03a101d4811b4038e0f71080d83b641ce605fd055a82aac0fc202d9012f80a7400b20057082b840bc08b20457064983264193e0cd1015c834e4016e009b004c832e4009a0303062e8347c037600028065c2a6400d20a930558833a415420a81053b8351c18c2037f01c0834b4067a0339073980d6406a2035501ae82ad4152e0aa907378181c00aa013b034f82104011a00930061804dc0256012900718032401960d1f005d80c04192e0c7d062e806f4000501278559837241562108905498397419d20d4706a181c9c0f62012701bf80cf406820ab50185c1d2c1ee5012786e482acc0e4e07b1015a8350c1a8e0fa1072e832f40a5a04f1054c801a415260ab1067480e5408da109904548221410820127054b8071e00aa013b00464049e15620dc9039381ec4056a046d045480ea4074e03a501cf80e64072a0d4306a383e841cba0cbd0296813c415320069027a813cc1b420d99084482a4c19d20dd506e7817ec1ce605fd055a8115c08b20d3900e380b6400aa0059076c816841556075b026f8049a05b3039701ca8022c03730c9700594049e072e038d06a18351c1f420a99003482a4c15620ce9055082a0414ee0c61002b8049c06b2034f01a880d7415520d1f053381a7c06020655062e831b40005012785498015c155a025f01cd80ad41a860d4707d082a6400d20ab1067482a8415020a77063080c2c07560127062e806f40372067505548083e0d0206a48093c2ab404be03a901d380e6c07260a9906cc832f41a860d4707d082a0414ee004d0073839fc024e0cf1010780b94148a02b906488013c1971020f85568097c15020a77016c83344049e020f065c40eae1a860d4707d082a6400d20ab1055082a0414ee0dd50630831b401060fa3062e804ac19e200e7007240c2e1526005701d580e9c0732039705568350c1a8e0fa1055082a0414ee0e3106308092c061602d905338034c148a109b804d829a618da0eae8533c2a4c15420a81053b8318419220c85005b8299618ba009b077c429160732038f81c78034c015a0ca880e3c34e4155a0dd506e7831e414ce0a45053480994011608e5076c8168400b20057053282aac09be01c70115c0934043a01d080e3c2aac04ca0d4306a383e8415420a81053b83184036601b100e38317404560301011d8347c05ca009b06498034a11530d9f06cc82a4c11520ab5019e8059c08ae082f03064426615660ab10674838c41c520d4706a182a940f960c7904408022c0112005500a083dc4211f0599028f401f61b920aaf003e832f40eea052d03d3813c40e4e0a99014582aca00fb0aaf06e482ac421120a93072e833a41c620e2906a38350c0d7a039501cb80e8c0866108f03d383ea40eee076903b7817ac0bde05f1055683e741f920a97055a8323406b20055019e80814016601ab064b82a940cde0087004581f3400fa0fae8847c38c41c520709039181c9c155a07cf0559839e4045d1089867e834241a0e0aa9055782a941f0f076f0465c1c8c0f4d06bd855882a0c14f2037f01c080cf406b2035501ae82ad4155205ef030283694111a027583be82392045f0e5d06e48351c1a86022f00a383dc40bf605eb055a809d404ce10890208409d6155e0fa9039581c6420b204108117c351c1a86040f0204808bc04ce026d0139809d41eea0aaf0552819b40a3e0647835e81e9205170ab1082682a4c1cba0dc9072f801a411960647084780a2c14aa0709039583e1c1559108f8558833a40836108f084bc328c01110647803482ac41b920727052a83424211e0646852ac2ac419d20a83053c8351c1a8607a703d281dbc0eca077506d983e741b4a0cfd01ac817ac07020a9701ca8015401190647803482ac419d20d4706a1829540c8e039502368023400aa0f71080d83b641ce60ab5055584256053a109381db8115a11970e5d00348397c1562104d0549833a41c6e0e2906a38350c155e0d09084780a2c0c8e039501cf80e840752008d004480154193e0f71080d83b641ce60ab5055581f8404f610568323c2ac41a120e3105518351c1a86038101bf80d6406aa035d01a180cf406820e73055482ad41ee60a970302839bc07c2083d042e82ab404ce041301df83dd40ea208b908258232c0c8e069f055284246036a065c8847c2ac419d20d4706a18106c0866008d01bf801541ce60f708145c2ac41a120e5d00348397c209a0ce906a38350c21060fa5014582ad40bf60605054b80154011a039501c080d6406aa035d0554839bc1d8e03e1055284236050604088145c2ac41a12104d072e833a41b920d4706a180cf406fe039101ca8023401120055064f831d41ee2105b0145809ec1e1e0f7481efc377415260d4306a3837641f420de10558833a41c760e29047f818dc11e608f9055782ad415660d09019e8413406fe0395021980f7c1cbe00690046801541ca30e5107b840f7e15660dd506e88351c1a860f1b08128170c155a03df0133810441c9e03bb08304422e153a0e5d06e4841f42115) (ReplayFast.packedGroup 3 0x263855681cb41cba0ab10674837240bf60e7302fe820ac0b32082f055a82aac1dfe0529028f83f8c1b760263009380e0c06b2035d035081a040f620e99072b80a740517046b022b4049e156a03a902368395c08ae07a70065c0ad40f61007d854e8372420fa0ab10845836441cba03df0844818fc1bba0a9304a18350c1a8e0dd907d08251c1bc2093b06c48360c1af60ce904cf8257c1c6e0e2906ea8373c15060a79003e8032c0d7a039101ca80e7c074203a90219811b4024e006901458071c13520ab304a683dc420360ed90739817f40bd605f904d982ad412fa0aab04ca81f8412ae0da5014e8116408ae089504178268c0b4204df00de82104107e))
def a0 : List (Nat × Nat) := [(62,0x7f82f81700a304c82000d0040), (101,0x8003841bc0d806802800c205d), (147,0xb884001f80de06c03401460a004001d00d805802a8140078019), (220,0x9602b00d803c01800b4048009), (221,0x7f82e01640a604b0218108036), (222,0x10007b03d01e00b8054028c0f0068), (227,0x12805401a006e03501800b4052026), (263,0xde06e834019e0cd063031411c04e), (277,0x2ac14806b01d80ea06802c015c0aa050024811802c008), (279,0x11802c00dc05202000c8058028008), (305,0x2000f907a83c01ac0d0067832418a0c105e82e016c0b5051826411c088040014006e02f), (314,0x8003fc1f40ee06d833c17c07e), (325,0xb083f010007d03a01b00b803c), (348,0x8c01840b005701b80a4032014), (364,0x5c41580a803601a007803001680a404c024), (389,0x1fa0e106e821810804c), (412,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583280c4), (454,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e407183801be0de06e036c1b40d906b83581aa0d406983481980cb065018804c), (455,0x17109702b80dc05001800bc05a026012808001c008), (495,0x2020ff078030417c0b8058828c100029), (803,0x10007083601aa0d0062828012a060), (862,0x5c02000ff078030417c0bd051827810006802800c005e02d), (1125,0x8003841bc0d00648280132060), (1314,0xb882b80dc05001800bc05a026012808001c008), (1322,0x4001fe0f007083601a00c105e82a01460a004001a00c003801780b4052026), (1330,0x3901980c804201780b4056022009002800c004), (1332,0x1c80d406603201080520220090028012004), (1832,0x1f80f807903901780b80518218108034), (1987,0x10007f83841a00cf0648280132060), (2116,0x8003fc1a00a305002640e2051), (2117,0x3fc17c0b8058028c132040), (2118,0x17807c02000f20760340184092038), (2119,0xf506c02f41700b50500264110018), (2120,0x7303581900c706102180ae049), (2121,0x17c07e02000fa07903601700aa03c), (2122,0x17c07e02000fa07903601840aa03c), (2123,0x9402a00d005101c00c0052026), (2125,0x72033019008402f01680ac0520220090028012004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8d031b8052415620ce9063a837541b9e0d4706a183ebc0e2e07210383801a415560aa5055680c8c1a0e002900448025c03b20395001f8072c002a001900d583dc4203605a10554839cc156a085903b780dfc070a049707adc0d7411c50ec18546818dc02920ab10674831d41a120cd5076083ebc00d20f1f019182a940e42071b038682aac155a0029001e8025c05d2008f002a8406c156a0f2582578395a1e3f0a8d066a8342419d20c7506a38350c0112009700ec80bb4007a003b001483e940e0e070d038082a94155601c9000a80884203602db025782ad21d830a8d066a82ac41a1201490674831d41566104d025b83b0419e2037f020d839cc1f9600868760c2acc151a0c7501c880e5408660089083c810220c6f0ab10674823fc0c6e08f3047c82404155e0ab505598342419aa028d083f841341d2b037f012dc0e44086602628064c01f4151a0a9d012d8032411fe08f905578049e05120ab28064c096c024e0a97054e801f4151a02b500a4841f415620ce9063a8351c1a86063b06bd836241bc20dd906ee83e841526005506f58021c072a00c9068480a2404d2027d014282acc1f4a0f750552820f41cde038101a6c0d741d8d00c98546805240192034d06cf801a41f710deb882680c9406460ab3044182a94107a066f055683f2404d20aaf0636c1dbc0f4d025b809382a5c153a007d054680ad40292107d0558833a418ea0d4706a1831b40c760d7b06c4837841bb20ddd07d082a4c00aa0deb07d7801a4011e0097012d83b04209a032501918220c154a0841041e819bc155a0fc9001481954007a024b066a81e241d290ec1802a82a3402920c750558833a418da0deb07d7801a4011e0395004b8351c1a86034d068483354007a003b0781800940052001507d283dd4107a0e6f035e83a660f06052c8737c12bc096e0ab5052ac20941109034d8558833a41a8e0d4305578032414aa07a702f781dbc156a0f9d01a6833f407550deb85468052415620ce9063a82acc209a008701ca8106c19e20aaf00648367c1f72084d00348295219e30ab3055883424096e0381035e8102406b2035501ae8366420da0e6f0554431b615620ce9047f818dc11e608f9048082abc156a0ab30684841fc209a037f03c5c10cc1c9d02b5854e841f415620a9106f0839640c7608f908284049e153a107d0558801f4151a05fb0739817dc0bd60ab505498339401920d09025783354024e0637047c82acc209a028901bf80e44086610510131c2acc0292105a8093c01f4151a0a9d02f58032419aa107d0558817ec156a04af0684817dc15260ce50714838dc1ce607e102fc817f415060a7906a38350c0c760d7b06c1837841bb20a9107d0831d40292078b013183ee41b4a0069015a83c0c005201270559841340d7a04f181ca80222024f05f902f582a0c14f20da506a18351c1f4a077b006481e2c156205fb055a812bc1a1205f70549833940bfa0e73041e813c41dea104d055581af4076e01268278c17ac0192078b0558817ec156a04af0684817dc15260ce502fe839cc110a10090441820bc15560325009381af2056b0a8d063a82ac419ca003d027880e440eca038303d880d6406ba0e8d05544098e151a0c75066a82ac4156a04af068483394197a0263029683c0c007a04f101c8811840f62037f015a84134064a045705598299e105e088083c5c351c1a8602890134809f415660fa507ba81e1e107a10088278c2a3418ea0d4706a1800f403ae01ef01748415c1cae104d019283dd4156603978415822020293014100a483ebc1565019f868480afc033d0263866a82ac41a120d4706a181e0c0f0e077503c582ab41f3a026900cfc0d6405ba016181d480e0a01930aaf047f8058200fb0a9d06e4841f41562108b06bd8360c1b120d9106f0837641bba007d0480818fc019205fb02f582ad4095e04a9055782acc0e4e016183d381dd41f5100c986e482ac41202108905498350c1a8e0fa1072e833a41c620e29054b8058400aa0263065e836641b3e060d0278812dc15660faf0034804ec033e0397044082214064a0841041e820fc038e07cb05568025c0186013701ca8097c0e5e00b901c28032406b20129055483c9412ef0787029641cbe1a8e0d4301a180d041d820f72812fc2a5c15560e77012f8147c06670015015c4067e152e013b002a82ac419d20aa10540829dc18c2072d038881c7c0e5e0aa5055682aac06460c7907478042c03b2039500e580724036a01ab00d9806c4033e019d0554831740f0e069f018080d74070a0333068f80ed6076a091f80718041a09e30cbd071d838c4155e0775029681e9c0f5204f3027881c9c114a0aad0559839e4093a085104734098e1cba0a93054b8015412020d4306a383e8415620dc905418098c109a0ab307d78247c156a0497025782abc0e4e052907d481e9c1e4a0deb03b481414107e0e8a848fc39741b920ab1042682acc1f5e013b06a18351c1f4200690480833a415060a7902f7818141b4a088d04548128c1d16083d041f82ab41fc60529029381cbc0e3e0c7505558023c002a0097015c422a61eb60aae8426c240415060a790254812dc156a075b855783d6c0e9705ef0340c18141b490263854b82ac41b920dab073b813ac04c60ab30254812dc156a0f4105574098e09c204eb072e82a4c00aa016106e482ac412021089067483ebc00d20263034082ad40bde0fa9025b82204110a0325041e820fc038e0aad07f18025c0a4206c1813480ae20d030a930558833a41a8e0d43025780d3409520aaf044081e9c064a076f016c813d61f3a03ab81ac80e1204c706bf041282ad4095e07a50557401f61a860d47054e8422c1bb20fa106ee837841b220d8906bd839741b92107d0558833a407be063f0844801f4209a0325019182acc154a0faf0396819b400d2066f04408220c107a083f07e48098c152e013b01cb83f8c0a5203a786d580e8e0d820e7681cbc2a4c152e005500b0836641b3e060d0412820a415560e77028f831d4002a008f01c9c042c0201) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x901055a82ac41566107f06848413405120e948064c2a7420fa02b50064818fc1e9a090101ef40326056a0a9d083e801f4151a0d4706a1803240c6e063b06f0837641bba0a93027d80a0404ee029507ba83e940e020ab2827dc350c1a8e0fa10546818dc02920ab10674831d41baa0dd1076082abc10b20ab3082683a2c1cf200890043801a400aa0f1b081283ee420820f71027d8170c1ce6106d02048105c0866003d0844c329c06fd0e79855882acc209a0d4706a180e5408360409073c841b41f4a1025038281bec07b20aa504718341c20f3035d01c043a2e15660aaf0558833a40952049d042682ad40eea05fb03d482a5c114a0745002a83a2c15560087083683f26077e0faf820d8102a10b3) (ReplayFast.packedGroup 0 0x13ee072a0263001d80244156a00f901efc17ec1ee102778479823f411f2))))
def a1 : List (Nat × Nat) := [(62,0x1fe0be05c028c132040), (100,0x3fc1a00be05c028c140040), (147,0xf805181840b2019), (164,0x1fe0c105180e4052019), (176,0xb083c010007103701b00a0030), (207,0x78038010007103601840b005702780c005e020), (301,0x17107f83e01820b805182000fa06802c00a4040019), (303,0x2300d806a02e01680a30500270132088030815c06e029), (305,0x2f011807f83e01820b805182000fa06802c00a4040019), (315,0x4041fe0c105c02c014606101800a4040019), (346,0x3fc17c0b80518280080028), (409,0x11803081600ae05501b80d4052019), (422,0x6b83401920a304701c40de02f), (457,0x9482d00e803c01c00d4048014), (459,0x8003e41d00d806a82e016a078), (465,0x1ea0c505a028c138095), (467,0x1ea0c505e82d0146095), (469,0x17007801c40d8068028013c06002f), (474,0x13405a01cc0aa03c01c00dc06a024), (495,0x1fa0c105e8218108034), (632,0xb882a00d003801800a404c008), (634,0x5c01e00ce04302100e206c034014006002f), (637,0x5e02e211807f83e01820bd05c028c13008604202000ea06802c00e00600290130080032008), (832,0x7e83681820bd05d027812408a), (864,0x4600c205701b80a4032014), (919,0xfd06a83401920a304601c40da02d), (933,0x3f41b40c105e827812408a), (941,0x8003fc1fa0d006082f41460a004f0248114060), (963,0x10007f83e41b00d706a830416a078), (965,0x17107c02000fa079034016006a029), (1062,0x1fe0d006082f41460a004f02040f2071), (1108,0x8003fc1fa0db068028c140060), (1167,0x13405a01d00e603c01c00dc06a024), (1211,0x7f833c17c0a004f825811c01e), (1322,0x8003f41f20f606c0354170078), (1331,0x8003e41d00d805c02d40f0075), (1590,0x8003fc1c20d8068033c140060), (1656,0x1780b804001fe0f8078030417c0bd05181a00c205801c00c005e02d), (1781,0x10007f83601a00b805182801100710348164052019), (1847,0x2000f907b03601aa0b805182040e2061), (1868,0x7f835c17c0a004f825811c01e), (1888,0x3fc1e00d906082f817a0b8054028c13006102c00bc05a029), (1935,0x1f20d906082a014609803881a00c205801c00dc052026), (1938,0x2c00e005181f40e206102c01540a0019), (1965,0x10007f83d81bc0be03f01c40de02f), (2007,0x9483e00f207603a01a00b0038), (2020,0x12907c01e40ec06802c0154070035), (2108,0x17007803bc100071034014006002f), (2116,0xb803c010007103601a0060021)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6706e682abc19b602770320836041b8a00e9018b80934061e014908108100c01a60aad072d800a4209e0841001e82aa4082e07e50204841341f6100d3854e801f401920cab06c08361c1b1a0dcd06e0837141af20e6b05468399c155e0cdb013b8190401d200d3067d834141552101105524034e153a007d0064832ac1af20d8706c6837341b820d8106e2839ac151a0e6705578336c04ee0641007480c5c049a0fb901878100c00d2014908108034c155207e503bf83b140d3e0aa5032c841540396009100eb8109c09f60263055a4034e153a007d0064832ac1af20d8706c6837341b820d8106e2839ac151a0e6705578336c04ee0641007480c5c049a0fb901878100c00d20149081082a8415020a7706e88373c18c20c8d00f7800f4007600270583841340656031b074081564160a07e903f38023c05ce02ef02178033c01a60c65008d841ec18ba040d0033803e400c50b07855782a7404ee031700a48408415420a81053b8351c1a860c6100488022409f60c65083382ad418ba0aa50131806a4084e042f00e48414c1cae0d2707b983f04034901ef854e801f401920cab06bc8361c1b1a0dcd06e0836041b8a0e6b05468399c155e0cdb013b8190401d20317012683ee4061e0403003480524204201d700f780ba4082e0e4903c280b1c160a032b00488102409f6106d055a8238c0ffe1057077842c161cce0069066d82abc20420dd106e78351c1a86055907ec8023c154a04fb055a8414c1cae0b0387b983dd4160306ff079d4100e151a0e670557839ac19b6027705b583a0c16d20317081082c0416060b0506e883ee400d20b1f00a482cdc16520dd506e782a0c1a8e0d43073d815641fb200890552840c408060f9d067d83234169a0b07058482c2c161e0b13058b82c6c16420b25059582cc416720b3d042083e94107a070d05b282d4c16ce0b6305b082d7c16ba0b5b05ac82d5c16aa0b5105a782d2c16920b4705a182d14167e0b41059d82ccc166a0b2d059782c9c021e011105918141c163a0b0d058c82406162a0b108420c33ec005202bf001e8195605d202dc8187c2a34153a0dcd0557832ac1b1a0d8707338336c04ee031700348052420420dd106e78351c1a860ab30187800a4007a00970174839ec0ab2008f0044813ec156a105307b981954154a06bd05558395c19f60d0907da41af60e360f3a832ac2abc1a0a0323016e8205c057e07e50554413ee153a100d002a83992061f0ab3054682a741b9a0aaf0655836341b0e0e67066d809dc062e006900a4840841b8a0dc1055082a0414ee0a83053c8351c1a860c6107d2820f4080a0aa5068280c3c156a04fb073d81ee4012e01d90176800f4007601c9016d80b741cae0f0300138009418ce0d0b066383dd418ba0701002683bd4197205c3865f83692061f0a9d05468399c02920cdb0810840341cca030f004b83fb209f70ab3041e8220c0e020aab044383734155e0405055283414062e0d8d055a83f741cae029d01e4817f408d60457081683a7c1029040583da82162062f0d4706a180a3405120269014283e941f9e0aa48126c2a7400fa00c90655836041b0e0d8d06e6837041b8a0d79073582a341cce0aaf066d809dc0c8200e907dc801a402921021055082a0414ee0a83053c8351c1a860c61012682acc0956049f055a840341cca05ef06d283304111a0317001e800ec004e002500148003c00260c5d07d2801340ef60cb904738239402e200e1004c841b4109207e903f3804bc027200d4818bc336c00960097080780cac1fd1024d803e8032419560d8d054e837041b8a0d7907358361c1cce0dcd055783ee4151a0cdb013b819041b0200e90126801a40292102106e88373c1a8e0d43018b8012c012e00db073d81564102e008f004481f940fd207e7020283e7419f60c8d081c8034c015a0a930732817dc156a0fdd015982ab4057e0fde818bc2a7400fa00c90655836041b0e0d8d06e6837041b8a0d79073582a341cce0aaf066d809dc0c8200e900a483ee420420a83053c8351c1a86003d001d83c0c00520fa5041e80c3c156a0499018b83dc40bd60da503bd8239c11c60e1d03f281bcc0dda0f9d038680df61d9e0aa4818bc350c1a8e0fa5000a83dd40e02100507ff40c3e153a0a83053c840340bde02c306d240936153a0a8d066d809dc029210210541829e406fa04af025b80934156a0ab30806839940bde0fe906d28025c058500e985468399c155e0cdb013b83ee400d20149081082a0c14f20ab10074812bc096e0ab50559818040bde101b05498369400aa024d01618025c011e0e59004840b0e151a0d4706a1800f400760f030014800541f4a0f75014fc20f40c6d024d825b82acc1a8e0d430146809a404fa0fa50095c3dd4107a0e6e8074c2abc15620d0905468399c19b6027707dc801a40292102106a38350c01d20289013480a1415660fa505528419410b2032502788170a01d30aaf055883424151a0e67066d809dc1f72006900a48408409f606bd082680c5c1cb20325018780c8c154a08590556800a4007a0097009a8096405d20391004780b6c05ba0d0b016180afc155200e9076081c6c15260aab03008395c156900e9855282164155a0ab106848399c00d20a81053b8351c1a860883033782104107e06550094804ac049a017106a0803a41972029f015183dda11e70f3b07b9403a615620cdb055082a041baa0c61007480c0c01ca0d1f002a80d3c1ce20382842cc20f40e1a0882835ec2abc09f60ab1068482a3419b6027707dc801a402921021055082a0414ee0a83053c8351c1a860c6102e180e44072a039f01d4800f400760089004880b6c05ba0f030013800940052106506328342c198e0c5d07d282a94009a083d00e4832e404420cbf07ba836940c6f0701077a4170e0b860ab0827dc2ac41a120a8d066d809dc1f72006905598413409f6043302e1c0dfc0d7a0e70827dc2ac41566104d068482a3419b6027700a48408409f60cf1073880dfa09f70ab3054680524080e0d4706a180e4409f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13700ec80bb4007a003b00138009400520fa500f7833ec191a103907248318c19860785015d80b1c18ba004d065c805c4080607e903f38033a08070e6b00b88374c1ba2058904718035c20da0849018dc33cc025d01ef855481f940efe0ec5034f82a940cb21055007cc3414039500d3803e803241b1a0d79073582a741b820fb90546832ac1b0e) (ReplayFast.packedGroup 1 0xc9853b8351c1a860c610064832ac1af20d8106c3836341b9a0dc106e2839ac20420e67055783ee419b601490034809dc0c8200e9018b80934061e00d3004a8025c01ba))))
def a2 : List (Nat × Nat) := [(100,0x3fc1a00c105f02e01460980210100032012), (124,0xa403200d006102c012408c008), (149,0x10007f83e41b00d705c028c10c08404081c40c2054), (247,0x14807f83c41ae0d005c028c11c079030816009c008), (335,0x3fc1f20db06b835412c056), (353,0x8c03fc1f20db05182600b003801b80d4040008), (395,0x8003fc1e20b805181840b2019), (397,0x13605b01d807c03b01c00dc056026), (446,0xce064031c14604f), (514,0x8003fc1f20f106b8324170078), (637,0x7e83c41700b00518100052025), (737,0x1b409e04e024811403b), (795,0x7f83e41ec0db06b835412c056), (810,0x8c838010006102f01600a0020), (862,0x3e41d00d50668324110048), (1056,0x70026010006102c015c09e03801b8080032008), (1068,0x8003fc1f20e806b8324170078), (1145,0xe806c03541920880430210098048), (1152,0xc485d2217), (1408,0x3a01ae0d50668324110048), (1409,0xe806b83241100860420150098048), (1411,0x9404601fe0f807883801700b005182000d005002000c0052026010006402a006)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8506578187c017e0c93064c8327c19aa0cd106658034c1c1a0e09070183fdc154a0aa707ce80df4163a0e5f01418415403d60f7501718076403f200910150813ec156902e38552841540c2e0a99072f82a341a860d47030d83e841b160d910733801a41b1e0caf031182a8415020a770541829e418c201c900e5840fc033201af07d2831741fe60703002682a5c0a42051f07a8836ac1eba0cc1035581dec197206f70070820f420da0131014dc108c081101f9854e801f40c460617030f8186c0c620d9106c7818e4017e0c93064c8327c19aa00d3070682a941a860d4707d0832bc1b0a0d8b070483fdc1c060f9d058e8415405060a99072f82a9c151a0e67003482c1419b60dd106e78076403b601f3017b80224012200cf017183ab409f601f9040382ad41e0a01e880f5c0a6c032a0b1b00ed807cc05ee00cf00f5807e405c50b1d855382a94151a0e67054c82acc163a0fef055683f8c04ca01ab02908149c0e3e0dab0555839dc053605f707f282a4a163b0a8d055983b5c154e0aa5073382a641a8e0d43058c8076408c60b1b07ba81c7c1db2052107f1820f4110a0825041682ad405420eee858dc09e420750b19855382a9419b6006906a38350c01d20089055a804ec05420f71076c817dc15560a93013c80654162f03470585c072406ef01f300f34034e151a0d4306a383e841b160d9107338336c1532006905588034c162e02870257812dc156a0ab30300803a4152600dd058580ddc019d0b1786c5836441cce104d019280c8c154a0ab305468363c1b160a99039682164162b0fe3029040a1e15620d9106c2832bc1a8e0d4301bf80e041d6a035907b9837f4155100d385588362c1b220e6706a18351c1f42006905828336c1b0a0caf01ca80e64074200c90554837f41bfe0aa7055283ad406460b09058583fa41ee205fb055a8421405420ed900f380654155500bf854e801f40c46061b06c5836441cce0d4306a383e840c2e0a99003482c1419b6063106c7818e41b0a0caf030f802fc151a00d3055880a1c15520dfd06ff82a9c154a0eb5063c80c8c16120c81058580dfc072a03a907f483dc40bf60ab508428414c1db20279055542c2e19b604af025b82ad41566060103038406c01d2005507e240a1e15620a8d06c5836441cce0d4306a383e841532006905828336c1b1e0caf01ac8032405de0399014382c2c16260ab30388820f40a3e08830442836ac1cfa059901c0839bc1ced0b138558812dc209a03808585c2a3415320aad07f180afc0a420527016e836ac09d604af07d5839da050f0a8d06c78362c15320287055683f8c04d605208143c2ac41b160d91073383614195e0713009582a941c0a0aa7075a80e14209a0325042c82aca02570ab106a38350c06460283013c80e0402560ab28069c02fc151a0a9d003e818c41b220d8f031c8362c15060a7906a38350c1c1a0e03055283e7406fa00d3014383b2c04ca0279028f82acc1f4a0f7506d5820f41fea0f5c8069c350c1a8e0a9d003e8186c1f420e0307ce832341b160d91073383834154a0c79070482a9c1fee00bf05468188c0c2e0a99003482c1419b6063106c7818e4195e014907d283fbc01a602e701768402c061e0a93009d8100e0bee0f708069c350c1a8e0caf054e801f40c360fa106c5836441cce0cdb03118185c15320069058283834154a0c79070183e74191a0ff7070482a9c02920fa50783818c41b1e06390541829e405ba1053016d81e1405760ab5014d818141f060eb907ba402fe153a007d03118186c1b160d9107338350c1a8e0fa1030b82a6400d20b05066d818c41b1e063906578408401a600bf018b838341c120e0307fb82a94154e0f9d0646805241f4a040307f78025403b202ed081c80724049b01e5016d40526057e01ab016e83f8405ee02fb07f3402fe1b22102106c58399c02820d4306a383e8419b6006906c2832bc156200bf07b9838141bfa0aa507ce80c8c06b200c9006c803740732024d081c402fe1b160d9107338350c1a8e0fa1003482c1416160ab50300817ec0c0e0a9705498364415620d85075a840841b160e67066d832bc190200550059802fc0186103900a482aa216170d910558836141d6a0d8b07338350c1a8e0fa1003482c1419b60caf025782c2c1f3a0b1181ac82c3e01920b0d81cc80e0a16170ab10257837fc02920aa5017680a1420a50b09871b838a415260ef1030081f8a160b0d4306a383e8419b60d9106c2832bc1c1e0e0b07038380415620aa5055383e7406460eb501ac803240b13039901c24034e1b221021054e801f40c2e0a9906c58399c02820d4306a38186c1f420cdb03188034c062e0e09070183fdc154e0f9d0420832341f4a0403004a80bb420161053073282ad208070d4306a382a7400fa061b07d08380c1f3a0c8d070482a9c1c1a0aa507fb818c4062e0d9108108185c15320d8b07338050419b6006906c7818e41ba20dcf018780cb4064e05590047813ec156a0fdd0829817dc05ce100b054940c3e1cce0dd106e780244011204fb02ac82ad40f6e1053055980ba4085e105a8069c364420420a9d003e8185c15320d8b0733805041a860d47030d83e8419b6006903188363c0c720d8506578188c156200d300a483e7406b200c9006c8036c07321039012684134064a0323055982a9410b20aad015ac09a404ef0029001e409361562009101c2802c41ce1014985588364420420d8b07338050419b6006906c2832bc1c620e2906e88373c1bfa0dff055382a941d6a02850191802240ab207cf007482ad4095e0f7b0829403a619b60601080d83fa4152500d385588364420420a9d003e8185c15320d8b0733805041a860d47030d83e8419b6006903188363c0c720d8506578188c15060a79004b80374072a00c90554837f41bfe0aa7055283ad4050a032301bf812bc096e0ab5055981814203602c307c140326191a0f4e803ec2a7400fa0a8d0064835f41b1e0d91073580ad40c760cdb047f82abc19aa02768064c01f4151a0a9d055082a040191) (ReplayFast.packedGroup 3 0x163f00690766841fc068e0815040c82a4c0fca07e902fb83e74152e0c8d009d8033c01ba041f073d81cae1c9e0ab28140c1cac05020a8c80f8c07c403ce019505528419c0e460721054682acc02820b1d81db8201e0112073b820d8101a03e301f300f882acc0e42103b0552407c6085201f106e88373c1cbe03b7004483eec080d02e386e68186c0c3e0a83053c8351c0eca076f07ae836bc03f30d9300f5c323c09a100d38541829e41b66073b07ae402fe1a860d47054e801f40c360fa1030b82a640c460d8b06c88399c00d20b05055782a7400fa0623030d8362c1b220e6706a18351c1f420617054c801a4160a0cdb03188363c0c72))
def a3 : List (Nat × Nat) := [(62,0xff05f02e0146040), (95,0xff06882e0146040), (100,0x9702b80e204f01f00c005e026), (105,0x7f83841ba0c105f82f414605d), (116,0x12807e83e41820bd05c02c014606801b80bc052008), (149,0x5c02000ff07803601ae0b805181b80c20590280124060029), (164,0x38019c0c804001840b0057028013c09a049018008001c008), (245,0x19c0ae04f023c114086), (248,0x7883841b20cc06082e01600a304402000fa06c03401700b0055028013406e0300148098018008), (252,0x1a00ce05802b814009e0460228110086), (294,0x2c00e004001840b0050026811404000d), (315,0x11804c01600ae03801b8080032008), (320,0xe106c828c0b2055), (323,0xb803c01a20a304001a006002f), (333,0x9b83e010007903b01a00b0038), (346,0x11804c01840ae03801b8080032008), (369,0x1fe0e106f83401820bf05e82c0146088), (391,0x2500f107002e01600a304402000d006102c01340800380180098040008), (443,0xa483300d805c028013408800c), (513,0x1820bd0568218108034), (708,0x9783c00e206e03601a00a0030), (917,0x17807c028c10007d034016006a029), (925,0x9483e010007903a01a00b0038), (1027,0x7c02a010007903a01a00b003801800a404c008), (1410,0x3841a20ae05180f8052026), (1412,0xf0066030417a0b005182300d802c), (1413,0x6603200d806802e01600a004d0248110018008), (1414,0x9783c010007103701b00a0030), (1415,0x7802b810007103701b00a004f01f00c005e026), (1416,0x3c015c08003881b00a004f01f00c005e026), (1417,0x17007802e014607903701840a0030), (1418,0x3601ac0b805b028c14009e04c822006e018), (1419,0xcc06401f40d005c02c014009a04902200b4018008), (1420,0x4a01f20cc064030417a0b805802a014609903401840a003701780a4018008), (1421,0x14806401a00c20550280134092008), (1422,0xf805402000fa07903401600aa03801800a404c008), (1423,0x4001fe0f1068030417a0b0057028c10c08404001f40da06802c013407c03701800bc052008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ca8106c2ab40c220aaf06e6818c40c3e0fa9072e82a3415220de107338357c154a029306bf835dc20420dd106e7815541a860d47030d83e841a0e0261046f8072c041a039f026081ea41ca60731072a8219404e104c186a38350c0eee076f07ce80f06191a029181ac8081204e30d4306a38186c1f420cdf06f082abc1b9a06310541829e40f520db307ae822a41c2e0ab50475841fc1d4203848130c2a941a0e0aaf06e6818c40c3e06110541829e411b6080303d4836cc1ca600d307ae82aac11520739055a82a9c20fe04c103954077e153a0aaf06e6802fc1a860d47003e8186c1f420617054c818c40c3e06110311801a419b601df06bd836241bc20de503198377415620723014882a9418f2070b0556809c40f4e07a5046d8394c098e02610555409c60c620aaf06e682ac40e460aa5063c81c2c155a0d0706a18351c0c360fa1066d8185c15320069030f818440c46027102638233c11b6035d03d48394c155603c1039382a340282002900448025c01ba074f801e81d36192600ce81e0c2a4c15620e37071482acc1cbe1069004480e5408360385020580cf407820f99055a41c2e1a860d47030d83e8419b60617054c801a4155e0dcd031882a0c14f2076903d381ea40e0e070b05598397c011201d9082183dcc0e4b073903a683d7205230aaf06e6818c405220705838283b6a0523063105578373415620723030b82a640c3e0291063a82a341fc60f168391c2abc08e2104d019281e9c15660721846b8220a05230ab106a18351c0c360fa1066d8185c153200690557837340c62061f031182a0c14f2029103d381e940eca076f07ae83e740e9e074d067e8032406b20ab5055380e640df7033b01c240a46155a0a99039181c84151a0e5b059082aca03bf0d4306a382a7400fa061b07d08336c0c2e0a99003482abc1b9a00bf03188187c0c220f4d07d4807c403be0d77014882ac408e206fb0556828fc1aba0d5f039081c94151a0e5b055980504209e084d0597c0224165b041b020441bee155e061106e6818c40c3e0fa90238807c40c2e0a990541829e40e0e070b037e81bec15660aab03d48397c109a0db307ae822a40e720ab5055380edc20860b2b82138101a147f0ab105528341c155e061106e6818c40c3e0fa900f88350c1a8e061b07d08336c0c2e0a9900348188c15060a790556809c4098e08db01ae81ea41b660e5307ae82aac11520739055a82a9c20fe087f80ca80e140e53039f00e44131e155a0aa506838350c1a8e0fa1071882a8c10fd029186bb82abc0c220dcd03188187c1f5201f106a18351c0c360fa1066d8185c153200690311838c4154604c7059582a9405220ab3039381c1c0e5204cd055681edc10d608170683821fe11be01cb032e8076c0192087e846fc06ac036a087f87bf82aa210d70aa506a18351c0c360fa1066d8185c1532006903188188c0fca08df046d8234c164a0f9d083a81c2603b6103c8148c188c0c2e061f05578350c1a8e061b07d082a6400d20cdb0308837340c620fa9026382cac03e20e5f014881c9c0e0e087f043582a34099a0aad083b800a4147e0129040b804e41649029183118185c0c3e0aaf06a18351c0c360fa1054c801a419b6061106e6818c41f5204c7059582a9405220e5f00f882a0c14f2051d07d281c240dfa06fb026682aac0f52054d06d983d7411520739055a82a9c076e104300ed8109c164a0b2d020341476154a0291054c8397c1a860d4707d08336c00d20e310714841a40a3a0a8d06ad81f241fb200dd020d82cba0a3b0aa501488350c1a8e0fa1066d82a6400d20029028e804a4099a0139021181534165f0b25020482cb6109a08168595c07c41532106706ae81c840e0a0a8d072d82acc155a0b2180a0800a4209e071780448199e026e01288263c1844155e0dcd03188187c1f520d4306a38186c1f420cdb030b82a6400d2062302388131c1aba0721033381c14151a0e5b05598205c155a0141001482c94209e06d7809c804a2098f0aaf0308837340c62061f07d4807c41a860d47030d83e8419b60617054c801a40c460a83053c82a94065a0327040b82acc0fca08df046d8234c164a0717038381ca41f3a07a9083a8076c15560aad00d5836cc039e0f5d00ca80b8e0e720f7280efc02fc153a007d030882abc1b9a0631030f83d341f520e3b071b838a415060a79017181ea41b660e5307ae82aac11520ab5039c83bfc03be047105588131c154a032d01938205c102a0ab3046983b340fbe088702fb80f24106d04c7839081c140f7a0ab3082a840c420650471819184134154a072105594077e153a007d031882abc1b9a00bf07a680b8c0f520a790541836cc1eba07390553818440c3e0fa9072982aac050208a9055a8034c03e20d4306a38186c1f420cdb030b82a6403be0ab10681841fc08e2072b06418130619020b088238c2ac405020dcd039181c84151a0ab300a082134076e01fb8203807ce0866037e80f8c31d418f20a8d039182a9203bf0a9d003e818c4017e06110557837340c3e0f4d07d480b8c0f520a790541836cc1eba0e15039c82a9c0cc60e53055580a0411520ab5070b8330401a60d4306a38186c1f420cdb030b82a6400d206230550829dc1c760e3100f882c84154a019500e48076c03e60b250594807ec0d4206a7064783bb401ae00cf00f68029c06f6047100ef8205c11d604c7043281b5c10a2106d0260407ee154e0d4306a383e84191a00c900678206403f60ecd00f642ca61a860d4707d0838dc1c520a7907ce83234019204d1040c8364c164f0ecd02b681f7a164b0d4306a383e840fca07e907ce82c8e191a00ce8590c0a0420ce0723039081c14151a0e5b055982ab4028203b7082783ebc0111072b855382a94078f01950585407c6154e0281055a8350c1a8e0fa1066d801a4163e03c700f84198e19ee0d03067f82aa4154a07e503538198c102d03c7855a837441b9e0c83064082a4c0bee0a97009d80f1c1dde04630237802240ab207b7039542c7e1a860d4707d08336c163d) (ReplayFast.packedGroup 3 0x8361caa0ab3054e83974151a0e3b0714837541b9e0d4706a18077e15560015000c83dc4201a05a1055a80eec107500d3805f82a7400fa0631030f818441c760e2906ea837441b9e0a83053c8351c1a860aaf06e68077c15220e5d06f081554151a0f4d0733840841f520d5f055280a4c04e2020d03b481c1c0dfa07a905598414415560db3006983d7411520739070a82ad4154e03b7033180654107601c9011b8089c002a00190260c16841ee10271872c81efc1561020d872e82a340c2e0a990556800a40c220aaf06e6818c40c3e0fa90548837841cce0d5f055280a4c1aee102106a38350c041a0ab1072a82acc0e621069072981ea411b6077703b78237c04960f9d012e8098619f2))
def a4 : List (Nat × Nat) := [(105,0xff05c028c0c0040), (239,0x7c03c81e20e406a03041700b2052028c10c08403c8100032015), (248,0xe106c828c052009), (249,0xbc83c010007103601a00a0030), (253,0x7c03c010007903a01c40d806802c0140070030), (262,0x3c41a80b80518100050015), (304,0xa403200d0058027812408c008), (312,0x1d20b805802a4146069), (328,0x14e06701c40bc050027811805e00e), (369,0x1c20dd06d821810804c), (480,0xa703380e205e028013c08c02f), (483,0x6603200d806802e01600aa0500268124018008), (568,0x3841b20b805181c40d2029), (608,0x7a02e01640a404a0218108034), (654,0x4001fe0f807883641a00c806082f41700b605802b81460a004f02240f206802b80f8052008), (819,0x9482d80ec03e01c00dc04c016), (875,0x9782d80ec03e01c00dc04c016), (893,0x17007801f40e206e034014009a030), (898,0x8003fc1c20d70680324140060), (900,0x12f06401a00b0057028013c092008), (907,0x5b02a00ec06801f00e006e030014809802c008), (912,0x10007f83e41d00df06c02fc170078), (914,0x7f83841ba0cd06082fc12408a), (916,0xb883200d00580280124088008), (917,0x3301900a303601a00b805802a8140018008), (934,0x9702b80dc03e01800bc04c021), (935,0x25c11805702600dc05801f00e006002f013006402c008), (1077,0xff07883bc1c20c806082fc14606802c015c052008), (1087,0xf006401c40dc06c03401600aa0500268124060008), (1135,0xff07703841a00a3047015c092047), (1423,0x4001fe0f1068030417a0b0057028c10007d03681a00b004d01f00dc052008), (1425,0x9702b80dc04f01f00c005e026), (1426,0x12e07f83c41de0ae05180f8060026), (1427,0xfc07883b41d40e406602f414608d), (1428,0x25c10007e03c41dc0d0067033017a0b0057028c14009e04400f8060026), (1429,0xa483e010007903a01a00b0038), (1430,0x9483e010007903b01a00b0038), (1431,0x7c02a010007903b01a00b003801800a404c008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7501498130a0b430ab302d081c9c0e5a0aa5040fc34140e6301cb033dc08f405b905a185598220c0a5207b506bb82a941a0a037b80e5808f411be02dc8187c37541b9e0d4706a183dc41db205fd02d082aac105e0237814e8115a02a300b1006982a7400fa0631018b833541bca1021030b82a64018e014106a18351c0c360fa1066d801a4017e06230541829e40112009106ad83b5c139204fb055982ad40956030f07b981f5c15260e8f07b8817e41eba01510556800a420d210830106c108c02510151883382a941a0a0de5076b82acc09560cd508108350c1a8e0fa1066d8054420b601d7080f84054039501518552834141bca0ed70559812ac13920cd506a38350c084e042f00e4840ac05b609c507ba8271c0e0600f1835583b92016300d3054e801f40c620317066a8379420420617054c8031c02820d4306a38186c1f420cdb0034818d4017e061f031180834046e01510781800a40162067b018b840841a860d4707d08336c1c620e29006e8076408360b25040c8207c1a1209cb006482aa40efe00f1055281f2403960711041e827c40ddd00f186a18351c1f4200c9055481dfc2026070f03da8194c019e0fcf037780dec143604088058c2a7400fa0617054c805440052002707818031c0c46061f030d818c4017e00d3031a80834046e0317066a837942042014106a18351c1f420cdb003482a0c14f2003b00588025401ba013700ec8106c164a0819040f803241552077f007881cc4202607b507628194c019e0ab3075381a9c06f6100b082d83dcc156a067d030283e0a0e63077f0684838c41c520aa503e48072c107a0f1f035ac19640ddd00f1806983424153a007d031880c5c19aa0de508108185c1532014106a18351c0c360fa100348188c15420a81053b8318420ce07b705528072401e201cb0633804bc145e0d2b0263c06fc044701c1062e402c6153a007d030b82a6402a20029001383c0c018e0623030f8186c0c6200bf0069818d4041a0237018b833541bca102100a08350c1a8e0fa1066d801a414f2008900488419c09f60aa5055a83414098e08db046981f94164a066307ce80df401b201db023283234207206ef00e481344190606b506c983bc41556054d00b3802c4053a0223040a81c8e095e04568263c034c1a860d47054e801f40c360fa1066d8185c1532014100348379420420089083382a941a0a0091027d82ad419aa00bf031882064103e0a3b025781edc160d0151806382a7400fa0623030b8187c0c360631005f8034c0c6a020d011b80c5c19aa0de5081082a6402820151001e408de01a60a9d003e818c4062e0cd506f2840840c2e0a9900a08350c1a8e061b07d08336c00d200bf03118025c01b601d70174808dc01120091059282acc20ce04fb040c812dc154a0ab5068480324147602db08298072403de0a3707b9828b41e450151854e837942042007d030b82a64018e014106a18351c0c360fa1066d801a4017e063103118131c012e00db00a84131e01a60a9d003e818c4062e0cd506f2840840c2e0a990063805041a860d47030d83e8419b60069005f8188c098e067b8044802441dae09cb027d82acc10320ab50592812ac083e105a8263c2a741bca10210069801f40c620317066a8185c153200c700a08011c0c46061f030d802fc0c6a020d06a18351c1f420cdb0034818441c760e37006e804dc03b2041b0592804a402620819040f8212c1a1200c9051082aa40efe08eb050f803c40e2207b5050e82214154a089f00e58226413e20e1f0353403c6153a0ab3025b8416c080e0ab5007884032041b0317066a8379420420a9900a08350c1a8e0fa1066d801a415060aad001481414041a106700448025c01ba0137001e80ae4164a012906ae80084103e10690294819ec1565020d854c800a4062e0cd506f28408402820d4306a383e8419b60069055283414041a0129083480fc415660237073080ae41dae0089006e80bb403b20b2500e48072c1032023d050780b8405ba022107ba80a4e0e3e0e6e811bc350c1a8e0fa1066d8025c01b60e7b05928207a041b0cd506a18351c1f420cdb009a804dc02720e6100a8c0224164a09cb040c4031e153a007d031a8379401a600bf06a18351c0c360fa1030b82a640c62061f0311839741e160e55073382a34154a0ab3063d83354062e0d05072f80544155a00290834839840182013500eb8105c025201c900e58102c081201ab08118213420320aa9055a83254018e07e503008181c20e6081880a8c2a7400fa0617054c8395415660e5f006983c2c154a0d05031883974151a0317066a837941cce0d7f06bb831ec0c6a00bf06a18351c0c360fa1030f8184415420a81053b83184041a0227011b8398400760027001280a4c0956102302038109c085e01c900f78392405b61053063380aec198e02a907b9831741f82004d0825832e40fae0151054983364204d0293854e83974151a007d030b82a641caa0ab3072f8034c19aa0f0b0552837941cce0c7b011b8398400520025001383c0c0c620317001d808341a0a0d7f031a802fc1a860d47030d83e8415420a81053b82a0c14f20c61055a840341cca060103028181c1f06088d039f80054002e000f000983364198206ab03bd83174009a0cb9004c80a4c114e0833033182064096e04c70203841740e17042700e44198e1a8e0d43046981f940dda037d07ce4131e19020ab3025b83ad4080e00b7820e802da05270ab50552838a415460d43036283df40ca2019b80cd82a9a046f020d054e801f40c2e0a99072a82acc1cbe00d3078582a941a0a0631072e82a34062e0cd506f28399c1afe0c7b031a802fc1a860d47030d83e8415060a7900258075c082e01c900e58405420320407081182ad41cca060507c181cfc19b2100b082e40836153a007d030b82a641caa0ab3072f8034c1e160aa50682818c41cba0a8d018b833541bca0e67063d802fc1a860d47030d83e841556020d001d8075c082e01c900e58405420320407081180efc201a0ab48113c1bf41d6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x137004b8034c0c620317066a8379420420141031a802fc0c3e0aad07f1800a405720129001080fc420d20ab302d080a4c154a022106828072c0e4e08df06bb814a205270d5d0396814a204430a9d083482acc00fa0617054c80fac07e200d3031882a8415020a7706a38350c18c20aa506828072c039201b3011e8319c18ba02e10262808840566) (ReplayFast.packedGroup 1 0x7fb0c6101fa80ff418ba01af01b74130e153a007d03118186c1a860d4707d08185c153200c700348336c02a200dd059280bb403b2))))
def a5 : List (Nat × Nat) := [(88,0xff07883b017a0b805181a0080019), (91,0xbc82b00d803c01800b405400c), (99,0x7f83c417a0b805181a0080028), (120,0x6e036c1b00d706a831016a054), (168,0x2500ff07882f41700a304c81a0080019), (205,0xcc062828c092045), (262,0xbc82d80ec03e01c00dc04c016), (272,0x1600a403fc1c00c805c028c13208103b81a00b0057020008002a008), (273,0x51c084022009002800c004), (275,0x1fe0f1070835c1aa0d005d028c14009e), (283,0x17c07e02000fa07403601840aa03c), (329,0x3e41920b8050026412c094), (391,0x2f80fc07c830417a0b8051826412808003e81b00c2034), (445,0x2c014807f83b81a00c8051823810007703401840b00570280124040008), (510,0x2ee0ee05181f80e006f03501980920470210048014004), (609,0x1fe0f106b02f41700a304c81a0080019), (611,0x3180cc056027011c084022009002800c004), (817,0x3fc1e20ef06f035c1a40c805f828c12c056), (829,0x2c00e004001dc0c205802b814008e020), (858,0x7b03781b00d706782580ac047), (901,0xbc83200d00580280124088008), (913,0x17c07e01f40e807103601840b803c), (920,0x2c0148070032010007703401840b00570280124040008), (1039,0x1600a4038019008003b81a00c205802b8124040008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x631030f82a0c14f20d5d02618404c0e1e0fcf02908147c1ea20dab009483d741096106901ec81dec11d60e1d037b8194c1f3a0b290268803241ed20d93040c82a4c19060fac8261c2a341aba0a99055683f8c0a42072d0559812ac2105047785468350c1a8e061b07d08336c0c2e0a990034818d40c62061f03088188c15060a79009d8397c1ee20ab302fc83d7408b2036f86ae80dba08b30ab5055983b641556029d06a18351c1ee205f70549817e401ba0b25023180764012a016706f283e8415020a8305c0829e414ee0b77082f82de416fa0b8305c382a8415460beb071b838c41c520aa50682809e403960b1b00e483dcc033a0c3d01bc83e940e22083d03bd84054110a00d7006780f240b32009b004c834a418a60bd7062483a1c18a20c45061b830b418460c1906078301417f60bf305f382f7c17a20bc905e082ee417620ba707df832a4015e030f0257812641ff1037980da806ac1552077d033e81a9a011b0a8d06f282a64011a009100458397c1dae0ab28046c2a3415320c7b063c82a9420ce008d01bac397c1566036f820281cb41629035186a18351c153a007d030d83e84018e0cdb030b82a6400d20de50806813ec0276035100468024420ce0c79055240d46153a0de5053c82a0c0c0a007d031a818c41f0604fb0303818041cca0d4306a38186c1f420cdb030b82a6400d200bf03118030c01ba04c505928206401920aa903be805440166037901a08033c1ee60c8f0113c19f40d41015186a38350c19060c8107b9802c60e820007833e81a3a000b0d4306a382a7400fa061b07d08031c19b60de5030b82a6402821021005880014156a100d07328131401860e8e8002c054401620a9d06f28408400fa0617054c8031c02820d4306a38186c1f420cdb00348034c017e06310311822bc000a04af02558126415660007004b8036c1cf60b25040b4001e15660ecd031880c5c19aa0de508108185c1532014106a18351c0c360fa1066d801a40c6a061f0311838dc1c520dd106e782a0c14f2003d001d83c0c004e002907d2820f4080a0aa506828001c01120e7b02ac8205c11060fdd06bf8236c164a06630380817dc0bf201db055581f7c1eba01c9058d8068404070e1b0008c384c0d25000785528350c1a8e0fa1055082a0414ee0a7906308025401ba01d905928072c03920817080a8319c0f6e00d706548033c18ba04cd06418029c1a52037506c980dbc040604d08002c0544016200d3054e801f40c620317066a8185c153200c700a0802fc06a20ab300028025c0836105a8002c350c1a8e0a9d003e8185c153200d30063805041bca1021031880c5c02a200bf005880d441566040307d2833540c360fa1066d801a40c6a061f03088188c15420a81053b8318401120091083382a941a0a0459001e800ec20b60027063281054083e042705838317403960227000384054155600d706548004416360c8300568001208b30aa505598350c1a8e0fa1066d8075c082e01cb0727840541ee2101f02fb82a4a08070cd500148420c06f70417001e40d46115e0ecd031880c5c19aa0de508108185c1532014106a18351c0c360fa1066d801a40c460dd106e78100c01120091073d8419c0ab20aa506bb8341406a204590556800a4007a00db009a8075c164a037b00944116602820cdb0034839ec01120317041e811dc08b103518552805041a860d4707d08336c00d20aa10540829dc18c202e9017780bdc0752003d001d82c9403960027001483194102e0a2f062e803240716035100e0806fa08ef0a3d023ac1c1c11050459866d8050400d20089083382a941a0a0e7b066a8351c1a861053072b83dcc1eea07d7038082a4c11160e8f041583dc208070167066a8185c1532014106a18351c0c360fa1066d801a40c6a0631031182a0c14f20097006e80bb408c6003d059283c0c00520fa5041e8100c1ee205f907ae811640e1a0701038382a9420520aaa822cc350c1a8e0fa503bd83bd40de60aab070e8384c053a08eb03d88116408ee102e8201c350c1a8e0617054c8335402820097001e800a41f4a00250013800ec05da00c300b38186c1f420cdb031a8187c0c220aa10540829dc15060a79063080b0c002a000f000983d741eea0c5d02ff8089c009a0a93002a802cc01720c9d004c80b6c05320cb880a8c02c401a60a9d003e818c4062e0cd506f2840840c2e0a990063805041a860d47030d83e8419b60635005f8187c0c22062300a88025c018600dd0085804dc03b202ed020d8118c098604c5055a8059c080602630388820f40b42047503eb82a9c20a602a1050883a4c20590475854c805041a860d4707d08336c00d20a93002a811d20b430ab500b383b341a8e0d4307b883b64061e0aab02cc80a74110a10490816411d6107a0ab5059283b34062e0cd506f2840841a860d4707d0802cc01720c91064e831f4013600cf023a82844143a0a2507248205c141608750475841241446045c823ac20f40e220ab5076680c5c19aa0de5081082a641a8e0d4302028220c110a0aa5040480f2403960457022e834a4053a047507ba80ff420120227076c80b74020e0101011f8038c006a03f300944100e018e0d4306a382a7400fa061b07d08336c01620151006181314156a00d30201812ac156504c5876682a741bca0e6503008181c09f607d1005983204154d040382618054408c602ed00ec8042c01ba009500588034c19aa0a9d06f28408400fa0617054c8031c02820d4306a38186c1f420cdb0034802fc0c620ed702018287413ca04ab055a839940c0204fb07d983eda0807083d03888188c0c360b25031880c5c19aa0de508108350c1a8e0fa102028220c110a0aa504048229c1a0a01cb055a80724202a02b3006b832a40792040304ff808fc05c103c986a38350c0792082d07ba4100e156a0167024c80acc107a0de50318838ec1c520a83053c8100c015a100107ae817e4152e08370802808940201040386a38350c1526100302014059e0c060167054940ff61a520aa10540829dc07f9) (ReplayFast.packedGroup 2 0xfad040c41686107a084b020440896156a016705468350c1a8e061b07d08185c1532006906f2818c40c220623071d838dc15460a83053c81bbc0dee0f51009480f6411d60e1d07ae822640bf20db306d582a5c07720e4f0080829cc14c20a6b040b81ac410ea02250361413360c46061b059282ad402ce0a8d031a837941a860d4707d08185c1532))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x703038882aac049303b702034091e0492024700944180e0c46061b0592837941a860d4707d0818c415060a7903bd81da40efe078507ae83e7405ba05ff0064832641526) (ReplayFast.packedGroup 0 0x44b05a103018091c044a))))
def a6 : List (Nat × Nat) := [(2,0x7f83c417a0b805181a0080019), (3,0x7603701b60d0067833411804c), (8,0x6d834c1a00cd065031011804c), (70,0x9404001fe0f106082e016c0a305002780d00300148098048018), (88,0x7e83b01b60d0067833411804c), (168,0x7e83b01b60d0067828c05a00d), (179,0xc105e828c0fa03d), (257,0x36c1a60d0066831011804c), (274,0x1780b004d826812e09603fc1f80f1077035c1a00c606082fc17a0b6051826410007d03c81a00c2058028011c08a03e01e00e006e0300148098048018), (275,0x7703781b60d0067833411c04e), (291,0x13606b82d80ae04701f00e006e026), (292,0x17807c02000fa07903401600aa038), (424,0x7f83f41e20bd05c028c0d0040), (439,0x2000ff07c83c41920b805b028c14009e04c81e006e018), (442,0x4001fe0f106483041700b6051828013c09904400e406e018), (444,0xff077036c1a00cd051815c092047), (445,0xbc82600b0038010006402c008), (484,0xf907a828c0fa075), (510,0x2ee0ee05181f80e006f035012408e004), (513,0x7c026010007903401840b005701c00dc032008), (556,0x9484001fe0fc078836c1a00c806082f41740b8057028c13c09903c01a00c203e01a00c004c008), (570,0x8003e41ec0e8070835c170078), (571,0x9483fc1f80f1068030417e0bd05c028c0d006101c80a4030008), (609,0x17806b03241700b6051828013c07d0340184070018), (610,0x2580fd07883b417a0b80518100060029), (614,0x17809b04b82580ff07e03c41a00c906082fc17a0b805181a00c20380180098048018), (720,0x17807f83dc1ae08003c81a00b0038)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd47030d83e8419b60617054c801a40c6a0631030f818440c460aa5063c8341400b20aad07f18099401360089006e8076404ba0b2500494026e154a0623030b818440c3e061b0318818d4003e002f053c82a0c010a0f5d002c82ab404ca0a8d054c83f8c18f20ab500b3837941ab60ed702908149c09d60aab0399821ac0135025d8552809941a0a0a8d06a38350c01ba01d9059282c6c03960f7500da806ac1552077d034f835dc044b052100eac13ac0a4d008582ff817e41f960a92802cc2a941a0a0c79055a8059c151a0d4306a383e8419b60a990034837940ef60059055380a8403aa0089006e804dc03b20463059282c6c1eea0703035580894039602830559820f4010a0e93022c40216156a008502578126420010085804282ad2044b0a8d054c8350c1da20247037b81bd410960f51009440756156a0aa7015082a941a0a0c7900b382a341bca0d5b076b82acc09560283058f80754152e0e4f01dc8076e08de045680eac2a9c151a0d4706a1817dc15260c81039583fc41ee9005986ce82a9418f20ab500b382a341a860d4707d08336c1bca01d302fb82a4c00aa01d5013c80164164a00dd020f802241dae0ab302558092203ab0aa50682831e4151a0d4306a383e8419b60f75038181aac0e7a0f0f07728356c1f82008900ec81164050601c880e9c2a5c0c1a005500e6c35a4038707d7077840166154a0c7906a18351c1f420cdb013c8026c1dae00590056c03740111009b855a80a74156604ab01db8101c08de008588168115c0107107f040c40166154a02790682831e41a860d4707d08336c1dae083d03888022403b201cb004d835d40159002f800f82ad402ce0a8d06a18351c0c360fa1066d8185c15320069031a837940c62061f031182a0c14f2013b00418397c010a0f71023b82acc0bee05f9076c82a4c1eba0aab014e80234039a002f041e81c440ef60885044180f240b32051f06bb835fc00b2009b00ed811a40386022705544070e1a860d4707d083234019200cf01b484002015b077b06a18351c1f421015076880de4019e019b037b83e741c3a036904754026e0ef60aa5013c83414163601c900e58030c03420ed1010181bda00b3077b0552809e41a0a0d4706a181f94164a07ff07ce8076c06fa0b1b00e48072c034201ab03458015e1c2606f68017c2a9404f20d0505468350c1a8e0fa1066d82a6400d20aad07f1800bc0fca0b25038483e72005f0aad0552809e41a0a0ab5014e8330400ae0d4306a383e8419b60069055082a0414ee0c61006180de403a601d500ed8097405ee0469002c80b140efa076507ce80b84191a0cd106658035c01320cb9002683174005e0002802cc2a8c1c620d47055682a9406f2065d068282ad4053a0cc1002b80164151a0d4307d08336c00d20aa10540829dc14f20c6100e18323c1aee04d1006b8033c0a42067d00568026c013206a706548032406d2036706688332c102e0cb9043280c0c1ff203b3068f4070e15460e3106a382ab4154a0379032e8350c1f420cdb003482a8415020a7706308070c0336003301f780f9c1f3a0c8d006b8000c14c901cd855283414154e0c81058c4070e155a0aa5013c8350c1a8e0fa1066d801a415420a81053b838c415460c6101bc8197403360f9d064680afc01ae00cf01258094c0136036700178067604220eae80cdc19f40d5100c38552809e41a0a0d4706a182c6c012701cb01bc83dca011b0ab3054680dbc1531001f85468350c1a8e061b07d08336c0c2e0a990034818d40c62061f00468030c01ba0137020d8007c18f60c79055280dd40999001f83118186c1a860d4707d08185c15320069066d8187c0c620635004680374164a041b00ec804dc01860ab5054682a0c14f20477026682a941a0a001f055683f8c04ca01cb00da806ac15520093034f835dc0a42052706d5813ac1eba0aab01bc82c6c154d00938552834140c2e061f0318818d41a860d47030d83e8415320069066d8023403b2026500e5806ac155202ed00618059c151a0de5031182a0c14f202c503be81dbc1eba05ff06d9836ac1b5e052702928024c1eea071f028e82aca01270a9305528341403920d4706a180a74163601a1017083dcc0d160c9907d64007e1a860d47030d83e840c2e0a9900348336c0c3e0631031a80234018600dd009b8106c08ee04cd05528341403b20623000f80994048e01ca800fc185c0c3e0631031a8350c1a8e061b07d082a6400d20cdb00468030c01ba010b009b8076405da041b023b81334044a0ab3055a820f4151a0711044280f24154a062305928024c02ce0de5055082a0414ee0a83053c83184003e077b047081dfc1eba0f9d02ff817e41b560c8d006482a4c152e010702928035c019e0819007183d44013603670766804a407e600b301fa831f418ba03fd00014007e0c2e061f0318818d41a860d47030d83e8415320069066d80234018600dd0085804dc03b202ed020d811dc099a0225055982ad4107a0a8d03888221407920aa506828188c164a0309004a8024c02ce0e31055182a0c14f2019d0768807340cbe01cb013c83dd41db210090080813840a3e052506bb83d440dbe001f065d8330c19a20f5d081c83a340d4206c9033e8066a033b0ab3055a80f24107a0a8d038882a941a0a016706a18351c0c360fa1030b82a640c6206230550838a415060a79063081bdc0dde0f510094804c41a7e019d013c83dd41db21009035581adc02020f5d065d817fc1526001f00e6840541a5600d700678026c08f203f301fd8347c068a0306800fc2a8415020a7706a38318403860c67000f8008c18ba01a386428000a033b0d3f0559820f4154a0623030d82c94156a016706a18351c1f420631030882a8415020e3b071b82a0c14f20c6100e48072c202a0d2b006b8033c014e0479047580fcc1c3a03f701fc80fec1eba0899073f8347c197605f906d58068c033a001f008040896154a0d0503118186c1a860d4707d08185c15320069066d82c94156a01670546812ac050601c900e583b440449) (ReplayFast.packedGroup 2 0x1d303298016c154e0f9d073680a8406c60335006780d1608ca04568184c12ac15320d4706a1804a4084604090207809ec0776026781dc8421a04bb0a990374841a40cde012903da8026e084610828049c12ac151a0d5d054c82ab41fc604c30133841a41e2e0521020d81cb40e3a008907c882aaa00b30a7905418007c010a0f5d001782a341a86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27b01b18107c084600d70067804c419e600a70072801540149036382038393420b1027b838782ad409560d4306a383e8419b60069013d810041eea06ab026e81bdc152e) (ReplayFast.packedGroup 0 0x14b0cdb054c801a41bca0a81053b837541ba60c6101848212c07aa))))
def a7 : List (Nat × Nat) := [(15,0x1fe0fc07883401820bf05e82e014606803080a4048018), (23,0x1fe0fc07883401820bf05e82e014606803080e4052018), (43,0x7b03781ba0db06c035c18c056), (44,0x1fe0fc07883401900c105f82f41700a30340184052018), (65,0x10007883b81d80d0058028c0fa06d), (66,0x1820bd0518274052025), (70,0x4001fe0f106482e016c0a305002780f0018), (73,0x3fc1ac0c906082e016c0a8051828013c07d03c81a00c203801800a404c018), (77,0x13707c02000f2068030815c070037), (82,0x2c413209503fc1f80f807883781b60d7064830417a0ba05c02d815c0a3050027013209504402000fa07903401840ac03e01e00e005e029012806002c00e), (86,0x9782a00d003801800a404c008), (97,0xa403fc1dc0db0680320146068030815c0aa008), (205,0x7703781b60d0067833418c08e), (206,0x3501980c805702a814c084022009002800c004), (209,0x83021808c02f0130058010007), (225,0x3c419a0b0056828c11802c), (230,0x1e20cd05802b414602c), (233,0x7e03c419a0bd05d02d01600a304e00f0052025), (234,0x6c83541700a004c8258110018), (237,0xbc83f010007d03a01b00b803c), (274,0x3541700a004c8258110018), (302,0x1fe0f106c035c1a00c906082e016c0a304b822010007903401840ae04801f00e004c016), (307,0x1e80c1051826410c08403e81e40ea054), (388,0x1f00c105b028c13207d03c81d80d006101f00e004c016), (418,0x9783f010007d03a01b00b803c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa1030b82a640c460a83053c8406c0c020605009e82a4c1eba02c300258036c03ae039100e58031c036a0aa903be8024a036b0cdf064680d64195200af8068802bc070900c78768806d415590093855482ac419be069f035280d740cfa0ea501c2400be1a860d47054e801f40c360fa1000282ac419be00d3030b82a640c62062300348050418ea002f006382ad4203601d300f7800a401260089004b804dc0666012907ba80fc420d2082500de4024e153a007d030b82a6403de002903188034c005e00c7055a8074c18ea014106a18351c0c360fa1003483354000a0ab106848188c1bc2106505528024c012e013700ec80bb4008e003d00948072c1392023d011080b7201270a9d080d8350c1a8e007d030d83e84000a0ab1066f8185c01260a9880f7c2a7400fa06310069800bc018e0ab500e98406c18ea0617054c805041a860d47030d83e8400d20cd5000282ac419be0d0906e783e9403de070d038881c04154a0f1f055583784002a003b004b8075c1d1e00e9058d82a4c04bb0f8107b9407be005e0d4306a383e94107a0a9d003e818c401a600c7055a8074c20360c75030b82a640282061b07d0801a419aa000505588337c1a1200bf0311809741556001500f78220c04f60de103e080a3401270e8f00748024a051b0aa506a18351c1f4a0fa1066f8025c01ba01d900238032403960f03055483b441ec5027b86a18351c1f4a0c7507d082ac419be0e31071481f2c01120097006e8011c01920f0305548194c1ec501ef880d8005418ea014100348335419be0d09025b80efc04f600890747837841d56106500f7409ee20360c7500a08025c02160395020d800ec008e0eab02098275c00aa011380898040a04bb0d4306a383e94107a0631055a8074c18ea0617054c805040c360fa1003482ac419be0d090718838a4104a0e6f04428222c04ba07cb004480e5406fe0b1307558098e06ba0ec706ba81cba04bb0ab504128350c1a8e0fa5041e8406c18ea0617054c8050419aa061b07d082ac419be0d09031882a0c14f207c104e6807bc06fe0eab01a083e341d1e0f73004b81d44058608b1012dc18141eb901ef8552828f4139a0d4306a383e9418ea0cd501c880e7c0752003d00e580b741e060a31051c81bba03a70d4706a180a3404fa0289013483dd41f4a00e7841280396107a08848063c00bc18ea0a9d003e8185c1532014106a18351c0c360fa100348001415620cdf006983424095e00a501bf80e5401120de1083282a94050a002f054e8350c1a8e007d030d83e84000a0ab1066f831d40c2e0a9900348050401a60d0902578029406fe039500448378420ca0aa5031180e6401920aa90048811b40752039f01cd80e4419aa01cb006380ae4008e0f0300734031e153a0de1083282a9418ea007d030b82a6402820d4306a38186c1f4200690069833540c4600e50073800a4007a013106e480084018d00e786a38350c1f4a083d03bf83b44015300a9037740396153a0de1063a801f40c2e0a9900a08350c1a8e061b07d0801a401a60cd5031183c0c007a013106e481434018f09cf007680c3c1e9900a9838381c041cae0aaa8017c034c19aa0d4306a382a7400fa061b07d08001415620cdf068482acc051204b700178096c014f037f0052c41fc067a0ddd0549400be153a0ab5001782a4c1bba06010049c3d341b020ee68017c2ad401a60ab30144831d4153a007d030b82a6402820d4306a38186c1f420069000282ac419be001f004483a3c1bc20f7107f5841bc0bf60aab07a6800642039001f855a82ac4156604b706a18351c0c360fa1066f834240c2e0a9903188188c15060a79006e80e54083600c901bf82c4c08120407084182aa40682034301ae80d5420da0fa507b981dfc11d6088d07ae818140eb208b1083880f0c152d00058069802fc1a860d47054e801f40c360fa1030b82a640c6206230541829e41bca000507a6832ac1af20d8106c3837241b8a0ee7073382a341eba0cd900348050420420317000f82a941a0a0093001782ad4201a088d074783f0c012a009700ec82a9c007a01cb0805800a4202a0fa48049c2a3420420e6700a0837541b9e0d4706a18024c012e003b016183dc420c205a7027680064155500938733837441b9e00890046c39ec0ab1002f806982a7400fa0623030d818c40c2e0a99005f83794000a0f4d0655835e41b920d8107738361c1cce001f055283414151a03170810805041a860d4707d0801a419b20dcd0559812ac08060fa500178075c05d2101f00e5807bc00b301ff016e400be01a60ab3025582a7400fa0623030d818c40c2e0a99005f83794000a0f4d0655835e41b920d8107738361c1cce001f055283414151a03170810805041a860d4707d0801a419b20dcd001e800ec04c60027020d82c1a003f0a8d018b837942042014106a18351c1f420069066c8419c01120095004b803740836003d0592800a41f4a101308058033c1ee60ec7040c8205c0fa207b5055a82acc095602628002c2a741bca09910069802fc00fa063104dc8350c1a8e061b07d08251c0c2e0a9904a88188c12b6061f03088255412be0dd504a58374c127e0dd1049b8373c12660a83053c818d4018e0069066d80014125e0a8d01a8826cc156a016704ab8007c005e008507ae8016420ce0d5d00468024c2026070f03bd826140a3e052104c683d44125600a5006e804dc164a012904cd8212c20d203d904d3825fc136a08eb070e8385c112a0e1f04bc81bdc131207b104d6825b40ca6065704c7825d41f3a04d105948259401920d9307b48074c133a0819040b81a24128604df02cc8166c1e1e0ecd034381ed40cca096f04938268c129a097d04ca8258c13560969048d402961a860a8d06ae81c3c0a420f51028f8351c1f421013055a812ac20ce0085066d82a6400d20aa10540829dc18c200890770831cc18f20c5d00548039c0602025d0052820f40f6a088b033681664074500a586a182a341aba070f029083d440a3e077b055a812ac010a016706a3802941f41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa507a680a14037a0ab502578029406fe039101cf80e84075201cb006380884047a00a90014806ac007a0aa90352804f41ee205f907ae819f40cfe0aa7015083b0c161100a986a38350c1f4a083d0054408f615060d4707818141a04430d4706a18074c1f3a02cb00d580b7403df076907d24074e0f12076f016e406f6154a0ab106a18351c0c36) (ReplayFast.packedGroup 1 0x2f86a382a7400fa061b07d08001415620cdf006983424017e0617054c8187c1ba20dcf0541829e419aa002f0548839741bc2055508108399c20a207c106bb835fc1b0e))))
def a8 : List (Nat × Nat) := [(2,0x1fe0f105c028c0d0040), (15,0x4a41fe0f8078030417e0b805181f00d006102c00e005a026), (23,0x3fc1700a304201a0080019), (44,0x2c00e004001840b0050027811c04000f), (70,0x2500f907882e01600a9053029011003801800a404c008), (73,0x17007803781b60d0063028c11c068028013805e02d), (82,0xc105181f40e206d), (83,0x2e00f0060828c10007d03881a00a0030), (87,0x2e012e07802b80e206e034014007c03001780b401c00d), (99,0x63828c092047), (114,0x8003fc1f20f406c035c170078), (115,0x10007f83f41f20d806b8354170078), (137,0x2680b403b81d007003701a809002e014), (218,0x2e012e08803c015c071034014009e03e01780b4040008), (233,0x16007f837c19e08003081600a0020), (247,0x1fe0e106f8218108056), (286,0x16c0a304f026012e019), (301,0x7f83f41b40c105f82f412408a), (302,0xfd05e02c015a0a4043021009802c), (305,0x3f41ae0d5068032414607103781b405e02d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa503e5831e4110602790141809ee03b201ca811dc377415260de1006e80e64038e0091080d82ad202570a9d003e8185c15320005006982ac41a120d4306a38186c1f420cdf001782a341cba0069001983e9402620dc903188188c15060a7907a6808ec01ba01d901ca8032401220aa9055a8194c0cb20605055283d7418f2088d00e580a0c02560ab301ae80d5404bf083d0475408ee0c2e0a990558834241a860d47030d83e8419be0a8d072e801a402620dc903188188c047602790559820f404bd027986a18351c1f42006905588337c1cbe04b70044831e41f460aa501ac809960ca60aa8812fc2a341a860d4707d082ac419be0d090718838a4110a088303e5835740ca6051f07ce836ac0b3200c901ac839dc07320e6f01c0408ee0c2e0a990558834241a860d47030d83e8419be0a8d072e801a402620dc903188188c1c620dd106e782a8c15060a7906ad83ab40a42051f037381b7c1b560f5d0660808ec20ca0aa5063c8031c01d2065f055a812bc014a009100b380e7c08da01cb013c80a0c1eea0885035f80f2408ae045d0150822541ee60243833e81cd204770d4306a383e8415620cdf0684838c41c520ab303e7812dc0ca60f9d0114c032406b20f4a8098c39741c620e2906e88373c0cc20713038882a940f9e0ab3063c8031c1cbe01cb00ec8022401af0de10756400ce1a860d47054e801f40c360fa1030b82a64005e0a8d072e801a41b92000505588337c01a60d0903188187c1c760e310541829e4006600d5006b80244156a0131029081b64014e0ab300978397c096e0b1308348106c1d56035d01aa8214411d6088d07ae8181420d60de107a6404c61a860d47054e801f40c360fa1030b82a64005e0a8d072e801a41b92000505588337c01a60d09063d836241ab60d5d07a682a940c0205fb01328031c15260a9700e580764038d00d78546837241a12039f0219804bc014e00ef073a82a9418f60e9700638072a01ab0a99037483f8a014f0e3105518351c0db2072d05528024e018e065c8019c350c1a8e0a9d003e8186c1f420617054c800bc151a0e5d003483724000a0ab1066f8034c1a1200bf03188187c0c460a81053b8374c18c2003307a883f8c0a1206eb004980e44072a039901cd80ea40866046d00978029c156a04af00528022c02ce00d5054b804ec025201310834808e4048600e107498115c054e0299015481ec405ba0c93064f8332c019e00d70747832e4069e0ffc806ac2ad402ce0e5d06a38350c0bee0a93005583dd41db20a2700e3402ae053a045701db820bc1109008b854e8001415620ab500528034c095e007d03118186c1a860d4707d08337c0c2e0a99001782a341cba0069006482aa41b9200bf07a6835ec1bc20ddd034f82a4c06ba01c7006a83e8c1ee20ed908308022c1556082f0055808da014f0d4306a382a7400fa061b07d08185c1532002f05468397400d20dc9000282ac419be00d303188188c2036013b0094841a4110a082504138029c1e9a0de106ee8071c152500a7872e837240c6606050074831ec04bd00938019800bc151a0a9d003e8185c1532061f07f181bac0a120d4306a38186c1f420e5d003483724000a0ab1066f8034c1a1200bf03188188c15060a7900488029c156a013b0110818040bf60605054983d7401260c8d015f8032406b200dd009c8082c038e02470519808120127088d066082a3415620cdf068482aa401260d77028f839dc1d72069b033e823ac154e04a3075940886153a00d300028350c1a8e007d030d83e8415620cdf004882ad4014e0617054c800bc151a0e5d0034837241a1200bf03188188c15060a7907a6835ec1b120de106ee8147c152601c7006e8032415520093034f83d74119e035d06d6808a200670d4306a382a7400fa061b07d08185c1532002f05468397400d20dc9000282ac419be00d30684802fc0c6206230541829e400660091055a8029c027601bd025b82acc01de0aa5063c808841e9a0d7b06c4837841bba0521029380224152604eb006e80764155600c9058d82aa401260f73034f83d74119e035d03ac808a6070a0f8d045940886151a0e5d06e4803bc154a0c7906a18351c0c360fa1030b82a6400d20ab1066f8188c15060a790319803a40c0205fb03028037415260f5d00648024c1aee05210293813ac1ced01bd854e8034c000a0d4306a3801f40c360fa105588337c01220ab5001782a341b920d09005f82a0c14f2037f01c083aac0682035d01ac83dcc1552069f0353835dc1af6067d029383d341b560f5c8053c2a7401a6000506a18351c00fa061b07d082ac419be0091055a800bc151a0dc90684802fc15060a7907b88406c0bf6106f055983d3409a604b70589835ec1eba0eab01ac8024a01230ab10684812bc014d003386a18351c153a007d030d83e840c2e0a99001782a341cba006906e48001415620cdf006983424017e06230541829e40732039f0219803241552012f007782a9418f2026500198072c1ee2101b076c82ad415560091058d8324c1ee600cf01ae81a7c06f20d7b07ae817e41e99012f85598397c015304b708414024604ca0a8d072e831e4073e0dc906848185c153204af0052802a401de009100e5400ce072a0d4306a382a7400fa061b07d08185c1532002f05468397400d20dc9000282ac419be0623009d802241bc2003307a6402460c2e0a9905468397404ca00a901d480e941baa0dcf06a38350c1ee20091076c816940b4e0aab01e48137c053a02290061c08ec05c900a9821980e4415660e5f082d402461a860d4707b8817ec151a0dc90077802a20067039b01ca82a64151a0e5d0034837241a86013b07f48030c012200890549800cc010a0d5b02fb804bc01da0f2c8077c2a340e5a0d5d073a4030e07360395054682a641a86013b0048802240262008506ad803bc01da0f428054c059c04ca0e5d063c811b40752039f031882a0c14f20d4706a183dc41db2030f02fc82aac0b320f5d014e8030c05b60457046981c9c076e08848017c350c005d) (ReplayFast.packedGroup 2 0x2f0546806f40a120220800fc350c1a8e003307d282a7400fa061b07d08185c1532002f05468397400d20dc9000282ac419be00d30684818c40c4601310095836241bc20ddd029082a4c0dce028d05598397c04f200dd01ca8032401220aa9000f8194c1d91028d86f08350c1a8e0fa1003482ac419be0d090718838a4047600c905548194c0cb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61b07d08185c1532002f05468397400d2000505588337c01a600bf03118397c096e012b01ca80e64011200c907d182aa40263035d034f404ae003e0d4306a3800cc1f4a) (ReplayFast.packedGroup 0 0x257))))
def a9 : List (Nat × Nat) := [(15,0x3fc1bc0c705c028c0d0040), (23,0x1fe0b805181a0080019), (25,0x3fc1bc0b805181a00ae040), (69,0x17c09704a01fe0fc07c837818c0bc05c028c0d0040), (72,0xb803c01820a303e81a00c2030), (73,0x7303581900c7061028c10c049), (83,0x1f20d9063828c132057), (84,0x17807c01e40e2068030815c070037), (85,0x2f810007e03e41ec0d805c02d410007d03601840aa03c), (97,0x2c008003081700b0057029814008e020), (106,0x31c16c0a304f026412e057), (107,0x1d00c10548298148099), (119,0x3e41920b8051828012c018), (149,0x3fc1bc0c606082fc1780b8054028c11c08604201e40d0040), (151,0x2f00f806082e014607103401840ae037), (152,0xde068033c18c08e03881bc09c02f), (222,0x2e00ff06f03181700a304b02000d0040), (272,0x2e00ff06f036018c0bc05c028c0d0040), (276,0x3c015c08003881a00a004f01f00c005e026), (285,0x9783e41e00c1058828c0d006101b80c0052026), (289,0x7d03781b80db069033c19a05a), (303,0x8003fc1f40f907703781ae07e), (306,0xd7064831c14604e), (317,0x9483200d0058028012408c008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18d011ec0b740477047b01c0408d61b9e0f4907b8808b600c205388105c3c6c1ac60ad280efc35fc1aea01bd829e8132a0343017d055d80ca4157d017d819580cb415e9013b86e0837141b4901398674804be06460086806fc374c1b9e07d706b4815e201bb015900ae82a4c1ad20ee68069c2abc05ea0f0d016d402fe063e0e6903fe8206a00fb082504768222200430cd5013e80056002a003a800fc05f40c3a0a94800cc351c1a8603ed042283e92000b0a9d071b838a414f20d4706a1801f40c460617030f8186c0c620a9907d0802fc01a600050010800bc00d20cdb000c837241e9a0033000f82ac4102a008b07668234c0fca07e9059283e7401be020b06468134401ba04c5082a82a941aba0d9302b681f7c0d0e10350336403761a860d4707ce833ec15660883039681c44154a0aad015f8036603560204800fc0c8c003e0d5d05524022e102e0ab08019c0cac1cfa0ab28017c37441b9e0a9101388155200330a8d006982a7400fa0631001782ac4062e0cd5005f800140042061b030b8188c1a8e0d43001983e940032008b0559839f41f99008b800c8350c1a8e0a9d003e8188c0c2e061b0318802fc01a60005001082a3419aa002f055880c5c00660fa5054c805041f420cdb0034840840c3e023d0541829e420aa032b05528205c20ce1031046d8234c164a0f9d03798037405de0cfb0047813ec156a04ab004583d741c260ef505558395c1b9a07b08045c2a7400fa00bf00698001400420dc5004283d3200330a8d006982a7400fa0631001782ac4062e00bf00028008420420617054c8050419aa0623030d8350c1a8e0fa100348022c0076003307d2838ec1c520dd506e78006420aa0aa5037f81c3403bd001985468034c153a007d0318800bc15620317005f8001400421021030b82a6402820cd503118186c1a860d4707d0801a40116003b001983e9419b6061f011e838dc1c520dd506e782a0c14f20ab30202839f4107a070105528205c102a088705558341411b607e5059283b34002a0019033183e7401b2023507b884034191a103902d3817dc0bf2082f055a81f7c19060a9307ae80a7420160e1b03578384c045a00e980d081a4a01170d4306a383e8419b60ab1004b8036c164a0817073d80cac15650033854c82a3402820d4306a383e8419b600690558840840052003d004b8036c026a0b2500948205c20d20e7b0559400be153a007d005f8034c000a002105468408419aa0d4306a38186c1f420617054c818c40c460dd306e78337c1cb2104d054882acc00d20141019280c8c154a08590556809a40052003d004b804d405d2008f009480fc411060471038d82aac005e0ab5080d8015415260601073183d32005f0d090792400861a860d47030d83e840c2e0a9903188187c0c460cad06c4836341bc20de503198377415220ab10549801a41a120325019184134154a0ab3042c82ab4003e0a8d066a8050418ea02690014800f4012e013501748023c0252005501f883dc420c2101b0441820ac156a0471079282aaa003f0325082680c8c154a0ab3042c82ab41532072d07f18220c0a520e7501f8800841bd60141001480ae4026a01288002c034c017e0a9d003e818c413720d4306a38186c1f420947030b82a6412a2062304ad8187c12aa095f06ea8252c1ba6093f06e8824dc1b9e0933071d838dc1c520aa30541829e41322000504cf82ac419be002f049782a341b920e5d00348007c11ae08db046882384134e099b04d7826d40116003306bd837840c660ddd049d8256412860a930074825cc1552077d03bf81e240ede0f5d04c082ab41fc6098b04c7824b41cea05270135813ac09a60dad026b8260c12fa06b304a782a5c1312092704bc8071c072a041b0048804bc13620ab507cc803bc014e08b3043b820a412d60967035183e341f12068304d482684132a068501c6403a61a860d4707d0801a415620cdf06848032406b20399011d82c4c1565003380458007c1a860d47054e801f40c360fa1030b82a64005e0a8d072e801a41b92000505588337c01a60d09005f8187c0c460a83053c83d340066013907ce8323401920359026880e6416260d93004882acc1b5e0ab507ae803a40ef60c7907f1803bc154901398546837240c2e0a99030f82a0c14f2077d03bf83d741fc60dab02934022e00fa001f046b8350c1a8e0a9d030d83e840c2e0a99001782a341cba006906e48001415620cdf0069818c41c620e2906c48356c1aba0f4d03e5800cc051a013b072f83dc41566088302fd839cc0a2e0ab502578024408da030e8019c350c1a8e061b07d082ac419be06230541829e401ba039500648024415520ab503be8096a003f0d4306a382a7400fa061b07d08185c1532002f05468397400d20dc9000282ac419be00d30684802fc0c620623001983e94003e008b07a6809e4096e0299006e80e54019201bd058982aa40a12035d0775804e205330617054c818c4151a0dc9013c8397c1a860d4707d28186c1f420e5d003482ac419be0e310714837441b9e028d014c804e40e1e0aa503e7831e41d5a0088809cc0a641562063105468372404f204b7030b82a641cbe0d4306a383e940c360fa1072e801a419be0d09031182a0c14f20521028f83d441b560f5d016181bdc109601290184804e407360423055a803241626037f0204817ec155202830754839da05870dab06e481aac1c260e7703d8817ec210102998558818c4151a0dc9013c812dc1a860d4707d28186c1f420cdf068482a0c14f20711041e81bdc0a3e0dab07ae81aac15560e7702fd839cc0bfa0ab501bf811b40155028d863d8356c0111027986a18351c1f4a0a8d0718838a415660711041e81bdc110a088300958147c1ab6022186ae81f2a02570dab035b816641ced008b800f8350c1a8e003307d282a7400fa061b07d08185c1532002f05468397400d2000505588337c01a60de10319837741526012b055981c440476022101ca811b4038e101b0045404ae00fa0a9d0319837841af6001f06a18351c0255) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd5106ab83c62071b03b900ab8104c06f3042500c440dd611ba036f83f7811fa06cf0e0707058194206c704a9024a83e7c1f26035d870783b7206b303dd01eb83c6c0c2e0f9281a8c3e6c1ece0ceb066b80b7405ea018300ac8055c1e920f5907b840d3e1bfe0eb0814ac1bf41f2a0f93048681d140ed207aa813fc0a24052a028f013f83d941e320f75070580d0e1b9a0f40818fc393c0772027302078213c1f49030f86cb83654107e030982e58170205870cad06ec8375c1ece0f49066980a7602b20182813cc36441b120278814cc29d414fa0d4a80aac14cc00c20f4880a5c052c02aa0cb8813ec36141afe027986f9837d40ce5026b86c0835fc0a4e0f1c812dc335c1a1204090212810bc0866) (ReplayFast.packedGroup 2 0xfd6112608ea81f9c354c1ada055301f8c159c0b0d03ef847781f4c103103ed83db8062611ea08168027c32ec199e004e80c3c061c194a018881cdc35ac073503e7838c80ede0e8607a481d9c17ac0bf20da481d2c3774121a03a3830081912073704ef03ba814b20733))))
def a10 : List (Nat × Nat) := [(2,0x7f82e0146040), (10,0x11804c01600aa03801a8080032008), (12,0xf907b828c0fe077), (15,0xc105f828c0fe03f), (16,0x8c02600c205501c00d4032008), (23,0xb8058028c0d2028), (25,0x74828c0d2029), (39,0x4700b804101e007402800c), (62,0x7f83f41f20f607403601aa078), (69,0x4001dc0e806802c0146070), (95,0xff07883b01d00d005801e40d2029), (105,0xa0838014608003c81700a0020), (108,0x14e06701b80bc057028013c09200e), (110,0x19a0b005181f408203d), (111,0x1e20cd05e02c015a0a3), (116,0xdc068033419408c02a8130092045), (149,0xf506982f4146095), (151,0x12805401c409203801800a4048008), (156,0x9402a00e204901c00a4048008), (157,0x1b40c105d028412408a), (165,0x8d016808203d01a807802400a), (170,0x2a414a0a2043021006a025), (190,0xf807483200d2029), (195,0x50018008002080f8078038), (196,0x7f83e41e20ee0740340160070), (208,0xf80748320150069), (222,0x6302bc152096047022010e006), (239,0x31815e0a904b023410e006), (261,0xb60468218098036), (272,0x7803a41cc0e40540264112068), (278,0x7202d01580a5051021006a02d), (282,0x1c80b4056029410c084), (285,0x2e00f004001fc0e206802f814007e030), (286,0x2e0160078038010007f03881a00c205802800fc060020), (301,0x3e01e00e004001fc0f207603881a00c205802080f0070030), (309,0x2e012c0940468218108018), (316,0xe8064830c162048), (318,0xe8064830c11a048), (319,0x7e830414408604201e40b2019), (326,0x94026411206801c00c0052026), (330,0x3841ae0d5060828814008604201f80f8060), (332,0xa2045021810800b), (334,0x14006002000fa04101c00c005a020), (353,0x2800b1057828810c08404001f4070019), (388,0x7c83d817c0b705a82c812c036), (391,0x3fc1f20be05b82d4126036), (399,0x2f00f807b82dc10c08404001f40f206801c00d4052019), (417,0x3f41c20d806a8340182060), (423,0x3a01b00d70678324110048), (424,0xe807003001700a9051022010c08404001f40e205e02c0140070028), (428,0x6082fc14408604201e40ee057), (430,0x3fc1e20e106c035c140060), (433,0x3841b00d7051028010c08404081f40f2060), (435,0x3901c20d10628308108044), (439,0x2fc0fe07883bc15e08003f81d80bc03e), (442,0x2fc0f1077837c15e08003f81d80bc03e), (444,0xbc830010004101f00f0070030), (454,0x6002000fa07903b01a00b004101f00e006a030), (460,0x640264112048), (461,0x7f838417c0a004f826410e01e), (465,0x8003f41820be05c02c015a0a0), (466,0x3f41c20c105f02e015a0a0), (473,0x3681820bd05a827812408a), (475,0x8003841b00d50680334140060), (499,0x8003841aa0d00668280132060), (502,0x7f83e41e20ee06802c0152070), (503,0x7f83f41e20ee06802c015a070), (504,0xed05f02c015e0ad053029411c02e), (505,0x3b41d00be05802bc15a0a9053021c05c028), (506,0x8003fc1ec0f307703781b607e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x430669805b419d6037f01ce80e440c62004500b4805640052002b032282b040dea052f03b5815d4027b0def06d24010e1bc20aed02ed82a2414fe0df906fa80d0410420ffb031d800fc1b4a0db906df800a40de90031857282a2414fe0df906f98050c027e014500a0804f400620aed056c82ae4159a070106f083b94105606c702738138c09ba06c3041080d0400860cab066a8155c15d20d8b048981cdc0f4e075587fd83aea06830aed041582b641bc2070106a48351415120a7f017480e440eaa0ae906e683d1c12260743039b83fec0c7606390577822041ee60da5030f818640bee07b7067f82bc415920ac10575833640682068283aac2bb415b20de1041081c0415120a7f06fc837d419aa02a5068281d541b9a0f47048981cdc0f2e0ffb031d82bbc1b4a061f06dc8209c15e206f50414c0b0405c906c380a082ae415be0d5f036141d5615d202a5057681c041a920d45041483dcc1a0202db01708245c05aa07548414c2ba4054a0aed06fa81d4415de0827016d832bc1a120d05057582b7c0f6e0e9c8413c2bb40e020917024c81d56201202a9841e82bc2054b02a901528418c0eaa0af682abc138c15720ad906f082bb40e020d4906a2838bc15120a7f0551832ac19aa0ae9048981cdc20120ffb031d818e410860da502ca818640aae0823879c8151210430701056c82a2414fe0df906fa80a1404de0ae906e68244c0e6e0639031d80ecc10130db906df81bd20feb0d13068a8345c0e1b0c4906298316c189a0c570373c3a2418b106c3856f837d41be6014300a082bb41572070d07884193615e60ae7057c8148e0c9a01a681ebc00fc007a04e706668007204db03d7013681022055f086103738148a055702ab015781b0a021b0ee305474042e02d6006900c38023e0322008e8062c33840326010b00868061c0306008f064c802ee018a00ba80a3c0c8c18f201470254804e40f67039501bf41ec61bb20dc103c7c35bc1b25078986aa83cca00c30535003082b3a0efb0d6703b2c37f41b25075f86c783d140275052186e4800e6007205208327c18ec0af308e9047183864027504e586b08317c09ca064f022c4157e1c460e3d004ec15bc0af2009d02af41d6619fe103a83a0c31bc0e7301af00e540ab6055a075e839ac18e40e67080502b741cb60bc2072b847c818ea0a0303dd0014813fe06f604088122c0914048302410102400b6005604ff00168140415a90411814180f8e050a0afc8129c2f6417a20bc905e082ee417620ba905cc82e3417220b9705cd82e94172a0baf06cc82edc17160bbf065982f1c04a30bd705ed82f3a046703e30108c084404a5021f81288087c00850231820880876043a02528000c08cc0462003b064c800020e4f02c1025180b720e13070905ff41c1e0e0e0c088379c1bcc182506ef8377830720b33059906134118e08c60c3a8387c1c3c17e9056d82b6830ca0e3f031d0190819ca0a63053107c241c4e09560f8a834cc19cc0cdb06990348401de1c8a0e43037b401ae00ee006b02a94192e0c960715033641a2e0e8605a7832781a2a09db05a502768169a0e2305d9026cc13640b4d070f85fe81c26180e0707860881bce183606ef8612816661862056d861c8118e188604630712838840ada0d19068e816620dd307b7036fc243c1029057382b9837a40add06d9839c8001a0d6f0cbb06b3814aa0d670dc303ba81ea20b5708b902d5822ca0b7f05bf056841ac618ea0141015a81abe012e008882a1c2b4415360ac7003cc150c00f106ad838f817760bba0884815ac3354056906ab838081a86107a007c834fc36a41a9a04e8834dc1f040f8a03848347c320c19020adb070381a260d160687871f81a4a0d0b0887035d8220a0d070355024b80e0a0cff0e0103b781eba0cfb0ad9054e829ec150a0ab70319815440a9e0d4f07cb419be028e0f6e8332c360c1b220f1482acc18cc0ab10663844d822740d15050380168140c15b9066182ed8197e104e088681c2c0e14073f039f00e54132618be064b026441976028e03bf81df8101a0c930c5f03248194209b704db026c82be40cb703bf05674196606aa04a5825280e0209fb03d701ec82bec09fa0ad6832bc0d5c0ca707f5057f419461ac604c8831ac0dfc1a5a03808319c354c1ab20d4a8318c33ac094a018c8001c31bc036600028317c208c112208b881b8c0dfc06e20384827cc13e408cb071102904118e08ca0c4306238118c1879061d86f7815ec0c59060b8482817e20c13056f02bb8180e1c8207e2828fc1c7c078b04db028f40c1e078a01970183411a60d5a082081d0c0e84073e01e7064b80722032b0d07019d80654055604570234811b4039205ff865080dfa0a4f0587056541386155e022d05624006e159e0a8b07898149c09c2001b057c417f619920ccd07de406061956018102fcc18040c7105c186b2817fc0a550463868b834541a2604630629838cc1c560599862d831241d120c51062c8315208c70c4b07438315c18a2046282b6c312c1c4a0e2107118314c1d0e0c5706288316418920e89068d8316a0acf0ca7064c807a403ce0d1102a0c06640a7f0cb9029ec013418b9046586278315418b20e89029e8346c08ca0e33062d414f61d0a046507158312208cb0465062783a1c18a50465868e8346408c90539854f82a8c17450533853e829fc16ed0525854382a241701051d86528324c1a620517869a803420a130437021c810ec09f7043d0277c347c06060cb88275c38ac1c42034b83ef80d2406960ac2826fc14fc09af05cd02a84134e1b3a0d990268c0b2c0f1d04cd86f083794157904cb870782464102d04c586a9815040ba605508261c15040cb607b2823dc383c11f60816823cc323408ef0cd90805405de1b360d99005cc05dc0c5d00b5805a8326c01710465862783a1418aa04638624831641c5a0e89062d411660a6204c88200c33fc03da01cf069980ff618d20eae81fdc055c19ae045701fcc11ac05b50283814180a3c151d03f78305818240fbd03f5842381dec07e9) (ReplayFast.packedGroup 4 0xde106e68244c06c6084707fd818ec0c720da506dc816540ed606f903d381bd410d20d8b051a8153a108f0ae90489837341bc205db06a482a241bf20df50669828ac14960a5b001d8121c105e0af101ec805b410760869042381e9c0dea0d8b00158141c1b72054f02ca81912108f0af106f081d9c0eda07910571811fc06a60a5d041fc3b5415d5083b86a482a241bf20df5037b81bc40ed6083780158141a105f0df906fa82086107a057583b481bda0aaf028f0577838d41a920e390544837e41bea0ad90669812b40076018f01c88155c0aea016d00b782bc4107a0769037b81be411ce09bb05288141c14e2057d86cf822620aeb0ad902ed80614030e0cad06718339c19d60cdd00ae82b0415d60ac9029781edc1c1e081702aa8153c0afa0d7f02bb4155e19fe090f047b82bac15e2031d019d8051619d603708021c35141a920ae506f981bf41bf20ee503a183dcc19fe07450577800c415da082b02ed81b1c09ce04dd002182b6419a6013f00228063c028a090f048a823dc15d60af101a0c33ac1ef10145856c82bb4110a0881041e81edc15e20aeb00b68126c19d60184809fc2bb41bf20df50014800ac0de20f8f037a8211415e2079303b381db402da049b044082b8c0f6e07c5057580cec19d60353079f80dfa00870aed02ed820ac1a8a0d4903a183dcc19fe0745057781cdc0e8e06fd071a8389c15120a7f06fc837d41bc20dcd0489840241102083d03db81f1415e20aeb019d8125c0fc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x76703b681dac02da0ae306d280ecc0c8a060f056480da40fee047f02488102406520865818e8205a10c30cff057580c7406760ceb0428c07cc081105db82e98378419fe0e2f071c837e41bea084d057880f640c2a091903c982bac067605db037a81bdc109f050b042941856109a0dcd0717838e415120a7f06fc837d41ff6063b06d2818540ed60db9042981be2109b0dcd0544829fc1eba0847847f818ea0bb70aeb018e80a3c1c4e0e2f01ee810240866037f06528339419d2050105608356c13e6052f03e78153a0b2b0dcd048c8383c0f4d055785748010c051e0d4506a482b941be606fd06fc83b940e860f7303a282bbc0e6e0747001882a2414fe0df50551820ac0bb606c70273813740aae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xaa306f0837340ba6036304358176a0aeb0df906fa80f6407ba03e102ba82bc210d70ae906a48351415460dcd01b1838d41c5e0a89053f8218412320e0f01ae8165415e2) (ReplayFast.packedGroup 0 0x222e0fbe04870297800f4110f0d5b02a7421de15d205750147835241a8a))))))
def a11 : List (Nat × Nat) := [(0,0x55413008402c011007002400c8050010005), (1,0x8302180ae049013005801c007), (13,0x3801700b4050027013209604402100c0018), (22,0x4b821c032017), (24,0x35c18605401c80dc032008), (28,0x6c02e014009904b02200b2039), (33,0x3841ae0c305a82a40f005402480dc032008), (48,0x1c00a9052818005a025), (53,0x7402c01520a404400bc04e007), (59,0x3d41e60de06c035c18c056), (60,0x12605b82bc0cc036017009c044006), (71,0xa082a00700300148098048008), (78,0x7603a81780ba05802b815a0a4051023011402f), (90,0x4b015806c01e00b4054024), (92,0x6002fc1740b6057027806e02f), (93,0x2580ac01f80f006002f016809c04800c), (98,0x13506002b015008002080f007002f01680a4048008), (133,0x6002a010004101e00e006e03001780a4048008), (134,0x70036016e0a004a02200c0018), (158,0x36817e0ab04f027012408a), (159,0x7a03841ba0d806b830c1700a903e81e00a004d02080dc032017), (162,0xb803c00fe07103601a00a0041), (163,0x7802a00fa07903881b00a004901a80c0052024), (187,0x30017e0b6057027406e02f), (192,0x8003f41820b805802b4102021), (202,0xfc078032010007d03a01c40d005802a813409203c), (264,0x15606b01d80e605e02c015c0aa046), (270,0x2ac0d603b01d40bc05802b815408c045), (271,0x2ac11806b02600bc05802b815408c045010006402c008), (280,0x2f015607c035810007903b01a00bc05802b815408c045), (281,0x15606b01fc0e605e02c015c0aa046), (288,0x29c0ce03b81b80ae050027811802e00e), (290,0x14e06701dc0dc057028013c02e00e), (296,0x325188417403a), (297,0x64a2c9888c17401e), (310,0x17807c02000fe079034015c092038), (321,0xe004c01e40b2049), (338,0x6e83540c205d), (340,0xf907b835c18607e), (341,0x7a03601aa0c404a01f40ba04d), (342,0x7e03801ba0da06a02700fa055), (343,0x2020f907b83601ae0c704c8250110018), (346,0x8c02600c205701c00dc032008), (387,0x2c80e403e81b00d0065026812406a024), (416,0x14006002000fe07102080e006e020), (421,0x3f01da0ea072033015807d), (440,0xb803c00fe07103601a00a0030), (450,0x7803200e206e03601a00b00500248118060008), (463,0xb883200d0058028012408c008), (464,0x5c41980c803601a00b80580280134092044), (479,0x17807c02000f206802c0154070035), (482,0x6c03541700a004c822010a018), (491,0x23011406a82d413005802a00e006801900b0048010004), (497,0x1f00e003c0164092019), (506,0x4001fe0f3077036c1ae07e), (507,0x7683a81c80cc05e82d413a06c), (508,0xbe838010006102e01600a0020), (509,0x7e038010007d03a01b00c205c02c0140082035), (510,0x1c80d4066032011c08402200b8048014004), (512,0x14c0a4033019007b03901b00cc06402e016009a04902201080440170090028010004), (520,0x1f00e004c0164092019), (556,0x6202b4152094046022010a004), (561,0xdde261), (562,0x7c835c1700a004c8258110018), (564,0x7d03d81e80f306d8354164072), (571,0x88018409a02f016808001c008), (572,0x88018409e04d01780b4040008), (573,0x3fc1e20ee0740384160070), (594,0x17007801fc0e206e0340140082030), (609,0x7b03b81d00e706b82a410e066), (610,0x74039c1820b505802a410e028), (612,0x3541920a404a0230110085), (613,0x3c41dc0e80708304160070), (614,0x6082c40e0028), (616,0x70037c1b40d606702780c204f), (617,0x3801be0d606702740c204f), (619,0x74030416e0b00548298110028), (620,0x5e02e016a0b2052026410a034), (621,0x38013209504281e40ea060), (623,0x74039c1820b705802a4110028), (624,0x7203801680ac05282100c0035), (626,0x35419a0b505682a4110085), (629,0x1f80ed073833015807d), (630,0x3541780b805a82c8148034), (631,0x3901a80cc06402d010807402200f007002400a), (636,0x7c835c1700a004c8220030017), (637,0xfe07d03d81c80d4066032016808402200f007002400a), (638,0x38012e08703f81e40ee060), (639,0x7c026010007903b01a00b0038010006402c008), (640,0x7c026010007903401600ae03801b8080032008), (641,0x1800b704b8100032017), (644,0x1fc0fa07b033019008402200f007002400a), (651,0x12e05701ec0dc06b01f00c005e00e), (654,0x4b815c07b03580f805e021), (655,0x7c83541700a004c822010a018), (656,0x6c030417009904b02200b2039), (657,0x14406a83240c80540240114084004), (658,0x4240c3), (659,0x7002f81600aa05302380c002e), (664,0x6a033018a0c205682a414a044), (665,0x4140c3), (668,0x4440c3), (670,0x46c084022009002800c004), (671,0xb404201d008803c01c009002800c004), (672,0x2d013409204502100e804401e00e0048014006), (673,0x9303000cc04001b00b804e006), (683,0x3e41ae0c305a82a40c005402480dc032008), (684,0x1d00c205c02c01520a6052028812408a), (687,0x7483941780ba05802b815a0a4051023011402f), (691,0xa603300f606c02e013409204201d008804201e00e0048014006), (694,0xdb625b), (697,0x3b01760b0056829011802c), (698,0x3841b00d706181e40ee037), (700,0x4001fe0f6077030417c0ba050824811407e), (702,0x3f01f60f2075036813e07a), (714,0x1e20e106f0360182060), (716,0xd8e257), (723,0x7603701aa0d0066823010a04c), (725,0x4001fa0fa076037016a07c), (735,0x7b030017c0b20530258080036), (736,0x3701820ad050027412801c), (749,0xf807083741b40d806b830c1820b5054827010007d03c813409204001c00dc032008), (750,0x8003e41ec0f406c02d4132078), (764,0x8003f41820b805802b4140040), (766,0xb7c59304f0270042019), (767,0xb803c010007103601a00a0009), (769,0x3f01e00ed072033015606c), (772,0x3f01e00e406602f01600ad05202300d802c), (773,0x7e83e41820b805802b4140040), (778,0x10007c03841b40d806b830c1820b805802700ec040), (782,0x3f817e0b6055829c13c03e), (791,0x8003f41f20f307603701b607c), (792,0xa001fc0e204101f00f0070020), (793,0x1840a90510248114089), (794,0xb803c010007103581a00a0030), (804,0x19a0c90520250110085), (805,0x7403841aa0d0064822010a048), (806,0xa203800c806002a012008a004), (807,0x10007f83d81dc0c105f02e81700b004902280fc040), (808,0x3341880a404a022010a004), (809,0x1de0e005781f80de060), (811,0x1de0e005781c40de060), (812,0x17007801fc0e2068028010406002f), (813,0x1c00b403c81d40c0055), (814,0x17807c02000f206802c015406a029), (815,0x8003f41f20f607402e016a078), (816,0x8003f41f20f607402d4152078), (817,0x7e83ec1ea0d0066831011804c), (818,0x3b01b80c406002c4098040), (822,0xef076034019e0cd063831011804c), (823,0x13405a01f40f203c01a80a4048014), (830,0x7403001700b004a810006c028), (831,0x4001fe0e106e036019e060), (833,0x17007801fc0fa071036014006002f), (834,0x8003e41ec0e806a82e012a078), (835,0x7683ac1b80d0066831011804c), (836,0x3ac1b80d0066831011804c), (837,0x7603841aa0d0066823010a04c), (839,0x7583841b80c4060010005a00d), (844,0x7783b01d00d006783341920c40460220098048), (845,0xf907803a415207103701b00b00500248118060008), (847,0x16809804a824811a014), (848,0x7f83f41f20e806c035c1aa078), (853,0x3fc1fa0f9074035c1aa078), (854,0x8003e41ec0f406a82d4132078), (855,0x8c82a00d003801800a404c008), (856,0x15009803401840ae03701800a404c019), (857,0x4001fe0e106e034013e060), (859,0x1b80cd05e028013a094), (865,0x1ae0c302400e406e019), (876,0x7603841b60d0067833411804c), (879,0x7c83c41d80e80708340160070), (883,0xe86273), (884,0x7c83c41d80e106802c0152070), (887,0xd66255), (889,0xd3e24f), (899,0xd1624d), (900,0xcee249), (902,0x1c5c1e40ea07301c80d4066), (903,0xcc6243), (904,0x5e02d41640a9052026410a034), (905,0x3801a807d03c81840b00550280110040014), (911,0x68032418c0c404401e40e2069), (915,0x16007001fc0e206102c015c0a0020), (917,0x7f83e41820be05c02c0140040), (918,0x7f83e41820be05802a4140040), (921,0x10107883a41780b0056829011802c), (922,0x7883a41820bc05c02c015a0a4050023008002c), (924,0x14806401a00b00500278124010007), (928,0xa403200d0058028013c092007), (938,0x100070837c1b40d706082e01600a004e0248114040), (940,0xa403200d005802a8134092008), (943,0x3fc1dc0cf06303041740a1049023811404e), (946,0x33c19a0b00500238118088), (958,0x33c19a0b0050027411c088), (964,0x32418c0af053025810e006), (967,0x3401600af050027c118088), (984,0x1a00c1057827c118088), (985,0x9483c010007103601a00a0030), (1018,0x71707903a81cc065), (1028,0x3601ae0d206302fc13e056), (1040,0x7f83e41c20d806b834818c056), (1041,0xe605b02b81520a70510218108037), (1043,0xd706a830c1820b504081f40f0061), (1044,0x16004001fc0c205c02c015c0a0020), (1047,0x3fc1f20e106c035c186056), (1051,0x5b0278130097049021806e019), (1053,0x1ec0e106c035c1860b604c015806e019), (1055,0x7c83b81c20d006182c0152070), (1059,0x7f83841820be05c02c0140040), (1062,0xff07083681860c105c02c0138040), (1063,0x7f03e01ee0f2073035c12e076), (1064,0x7c03c010007903b01c40d806802c0140070030), (1072,0x7c03c018608003e81e40ec0580268124082038), (1074,0x10007883b81d00d005801e40d2049), (1077,0x7c03681b00d706183041700b505802700fa07903b01800b004d0248104070037), (1083,0x3e01ba0da06c035c1860c105a82a413807d03c818009a04901c00dc032008), (1091,0x3a01700b00548290132028), (1093,0x5fc1f80ed07503a01c80cc05c02d41600a90360160070028010006402c008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7af06c781eaa121b0aed041282bbc105a0ae9037e835241a8a074903a183dcc19fe090d02898220c0f8a07b704574243615de0cd3057682ba41a920a89001e8118411fe049b025882bc415d6035d03db8370c110605d10283423fe15de015708238115c15d60349047dc378c11e30e0f0374423b6159a0d4505448005c0a1a04e88457c2bac09620ceb06a4835140e860f73019d810ae208e015b823680dfa02070043056682b9415d206fd0018835241a8a0a8906fc837d41be6028f0081810ac0d9206c703a481d1c0e8a0743039b80f0c15de0f7300ad821c410f2085d02b58334c095a01570476800ac115e06f705288281c007a050702308370c208e07a7070782baa115f028f042e82bbc095a01570476800ac0786076703b481e440dca0ae30578822bc02da0de304788061c13de0a4b041d423c602ae04ad0669821c40786018f0233800f4208e0457050b8205211db0cd306fc837d40de206f900148296c140e0769001e82bc4031e07ad80b68061a0ad70a89053f837e41bea0ad906f0837341ff6063b06d281dac1b7206f88215c040c051e0043056682b9415d206fd0018835241a8a0a8905518005c119e056b00f081d1c0e8a0743039b813a415de0f73028d814340772036302068105c085607ad03d3836441c1e0861030a41eb6051e03b9020681244084a076703b481db415c60af104578378c0c2a0cd300ab805b4030e047f0318827b409950615830a82b6208570e2f071c837e41bea0793037c81bd4005209db00238214c19a608ff056c40786159a0ae5057481bf41c4e0e3906fc837cc0d9603c3041c83dac15d6031d02058109c0856043300f083d040f4a0f2f03d682b6411e20767067582bc40a760ae280f0c2ba40dfa0f6b057580c741a0e0d4906a2838bc1c720df906fa838041c160e0705718072c03920f7300d5807840f5606f7037a823c4109d01e1857182bac15d206fd03b481db415e2087701a9814ec07120c9500f08081a0ad70ae905668005c119e028f057281bf41a920d4506fc837cc1546056b03658209410e2082d057780d8c0f4a07ab07008381c1c1e076905718235e1ee608af05784233e1a8a0a8906e38372c09d1056b85668005c051e0ae9037e8389c1a920d45071782a241bf20df5055181d1c0e8a0743027482bbc1ee609cd04ef8146c1ab60dcb05038143407720363041781bd415e2076703c881e4c15c608af06f1828741e42054f076a820541e72023502b5822e60a8a057f82bf8364a115f0cff057580c7406760353020982276086603888081c010c159a0ae5057481bf41a8a0a8906fc837d41be60103043a821a40d8e06cb000b81d1c09d20a0702abc14340de10103819480a3c00860acd057282ba40dfa00310713835241a8a0e2f06fc837cc1546010307ca81d140d9606c901e18005c08160425020b8155c15e20877044a83dac15d607cf070583d0415b20cd301a04225619560dcb001d421de15d2049d025082bac15b205c986e683daa0207032901478010c159a0ae5057481bf4006203b9020581244082e04210213810cc02b6001702ab82bc4092a010282abc37e41bea0557001d8011c0a1a05b5801483e3a0aaf0ae903b48389c1c5e0cab066980d7415b207cf047f8058e1c1607a68081c2b34002e0ae9037e8351415120af10081832ac194a0ca7066982b641bc2016303b381d8415c6053b048c8383c0f4a074702748146c0c29053b875182baa02c70ae90713838bc1bee0df502ca82bac0f9e038107518382c06ae0115835382b8a02070acd000b838bc1c720df906fa800ec008e050d0014800940de20853008a8047413b2010500818058c0dea0af1054f837ec14fa0a8703b381db415c60cf9023f8120403920d2701b2c0d940a11015b85728389c1c720df906f981b240d8e0745041c4010e15ca0ae9037e800c41a920d450717838e41bf20df3077281d1c0e8a0743039b82bbc1ee6004301478155c0aea0877056c8334c095a086100ad817640a7605c902da80ca40a020347041d81da410a505b585748383c1bc60ad902568334c0aea028f06a2838bc1c720df706fa816d415e2085300b6820ec00520501001e80c9c031e0487009a8105c030a018700948103419ba0f39022682b240aa604830240835dc0fde076d0168822460d520ae282dac2ba41c1e0de302ba80a3c1a920d45071782a8c0ed208fb01ae80d1c1b0e0327018e8154c102e0f39029ac1f9c0a89015b857481d1415de0d4506a481d0c1ee6028f037e81d1c0e6e0877056c812b40aea086107078378c19a60e3507138056c0ed208fb01ae8361c1b960347019480c9c063a054f0448820520833034903ef40d1e1bf20df5020481404082e06f50015800f202b707450577835141a92074307b980a3c15b204ad037e815d410c20de3066981d241c5e0e390578805b402b60419019480c9c068e0555029a816f410a5053582aa835141bf20df5037b81be4005205bb02d940d1e15b2052f029a82b0419c60c8101a3805641e62018482d9c15540a9e0f3906ad8114602520429809a800f208330ad90578805b4095a0cd306fc837d408120425021180614030e0ce300ae8055c1582052f0276810640dee06f90014814040b6609d30096410661c5e0e3902da8214a02b70ad90578805b415de0d4506a483dcc051e04ad02ba821841c1e0cd3067f82a7c1bf60a7d071782a1c1c720df906fa81e4c0ece076d03b582b8c083200290015800940de2085302de8224c081204250248810a4030a0187023f812041936015b01b281144111a01e68449c378c1a8a0d4907b982bbc1c6a0e27019480c9c063a081502aa822460692088b829781f7a08330aef06a2835241ee6028f056c812b410c20cd3020c81024063a088a820cc2bc415b20d4506a483dcc19fe0a9f06fd829f4150e04250248810640852018500c3811fc09020c9b064a8056c06ca045100f380144111b019702844222e15e20de30147835141a920f730577838d41c4e032901938205c102a036b01a48222c08fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf100b68126c11fe046702498061c0c62018d06f082bac19ba0595026582b240eda03748370c334c15da0043056682b9415d206fd0018835241a8a002b048682094105a091b03d782bbc107a06e100ab82bc40f56016d024d81d240e860f73047f8119c030e063102ca82baa121b0ae506fc837cc0d8e06cb03a3823b20f5f002b066982bb400860acd057282ba40dfa003106a482a241bf20df3041282bbc02ae091b048681ebc0d92076903b58005c0a1a08ed05788141c119e004706d5805b4093605af02db81e94031e0d9103228061a12370ae5041282bbc02ae0cd306a4835141bf20df304898243c122a0aeb06758060c031e046700238005c0d920743082383dca0f5f0ae9037e824340f57) (ReplayFast.packedGroup 0 0x124f09e7001e41ebe15de015705748215c107a))))
def a12 : List (Nat × Nat) := [(33,0x1ae0c305a82a40c005402480dc032008), (129,0x35c1860a903c81d80c005402480dc032008), (138,0x3b81bc0d0065031818604e), (173,0xbe83c010007103601a00a0030), (177,0x4001c20de06c0324140060), (240,0x1f00dc06b830c1680a003c81d80c005802a0124070008), (419,0x7c03781b00d7061826010007903b01a00b003801b8080032008), (434,0x3f81f40f606f032013c08402200f007002400a), (524,0x7e03b41d40e406602b00fa04d), (532,0x9b82600b0038010006402c008), (533,0xf5078037410007d03881b00d0050026810406a030), (552,0x5b02600ec05801f00e006e026010006402c008), (666,0xff07883bc1cc0b6053828810c026), (669,0xb803c018608003f81a009e030), (683,0xf606c035c1a40c604c82540ac019), (693,0x4001ec0e106d03601ae0c305c02a4138040), (703,0x7783401600af0538280118088), (729,0xe805c02d81600a905202100ec05801f00e006e028010006402c008), (730,0xff06c035c1a40c604b00dc032017), (740,0x3f41e20e106c0354182060), (778,0x8003e01c20da06c035c1860b805802700ec040), (880,0xd706182a412e07803001600a804902080dc032008), (981,0x2000e106f03701b0060), (982,0xa0030010007f02080f0070037), (983,0x3f01f20f707a83741b00d706182a40ec074030017009a04101c00dc06a020), (1083,0x7e83601aa0c304081fc0f2060), (1093,0xfc07683a81c80cc05a82a414a06c), (1094,0x7f03e81ec0cc04d024811408402200f007002400a), (1096,0x7703781a00ca063030c11c04e), (1097,0x10007e03c41a00cc06182e016a0a905301e40d2049), (1098,0x8c038414205801c0064028008), (1102,0xbc83c010007103701b00d0050), (1111,0x3d41e00e106e835418607d0340140082035), (1116,0x7783981a00b6058029c1440a0046022010c026), (1127,0x1c20c305a028412a014), (1131,0x3f81e00cc061821810808003e81e40ec07402c013c092038), (1142,0x1860b404e025c12a019), (1144,0x3e41e20ec07082c0152070), (1149,0x1f20f10760384152070), (1151,0x2f80fc07c83d41c20dd06182a410007402e0134082035), (1158,0x7a03841b00c305a025c0a8019), (1165,0x2020f907a83841b00c302c015008203801a806402c008), (1171,0x4601ae0c102c015c082038010006402c008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6905648183c0c7a05ed02d482b0400aa0acc81b6c2ba415ca06fd02ba80d741c1e0e2f071c82a2414fe036d056c824641bca059503d281d840ed6074706d283fec10da05b1042940db615d20d4906a282a8c15ca06fd07b582bbc06c60043055c804fc064e035d0578800c419a60ce700b680db41bca0ddb00c282b2403220ede81b6c2b9415d206fd01ae82bc402da0043055c8339c19a60d4906a282a8c1ed60aef01b1804fc064e05750707800c41c6a0e2f071c82a2414fe0df906f980e1c10a6090f0434821b410ba07a703d281b1c0ece076103b581d1c1b4a05ad00c28142c14be060f040b82b2406da07f682d6c005c051e018f0212800ec1d220587826e82b320a17018500c6817c40c89038786738334c064e0ae9057281bf40aea028f0577835241a8a05b104218161c091e0409056681d1c0e860737021283dcc10d60184809fc010c15720ae5057481bf400620e2706a4835141c5e0e390544829fc1bf20df506f982a8c15be0e0b033b819d41b0e0d7706c483574027e0aed02ba80cac0f9a0f6b01ae82bbc15e2036301c38214c0a1605b902de816c4081e0cd30673805b4092606f503b381db40ec2076b05718123c0e8e079306d28161c159a05ad00c2818560bd6064482d6c2bc41572019102458022408fe006901b5815aa0b0f0ce7066982bb41a920d4500ab80c7c09cf042500c64123e15de0aed05728389c1c720df906f981b2c1dca0ebe8207c2b641232063a81c3c2ba41a920d45057281bf41be60df5056f8382c0cea0d870551804fc15da067707178010c1c4e0ab9019581f341ed60aef01b180d7415e2057506ae836241aee00310544829fc070e07a703d281d9c0eda076103b581d1c15c60da502478103c194a0ce70249818840c29048f8576815d402da017b00ba82b640c2a063d0564816a41bd205e702d68161a081f0af1056f8382c1be60df5033b82ae415da032b02ba819d41aba0d8906bb8103c091e0ad9030a8188404e6040902488106c08fe008901b480dac00e20ac9030781602002f04e7000b82b320c430df906fa81bc40b5e083a8247c2bb415be0df306fa8382c0cea0d5d066980614031a05f102478124e04e605008247c2b7c1be60df50705819d41aba0d8906c3837e40de2083b02d7816dc0c89040f857882bb40aea0ab900c881094091600890204811fc00d20071013980dac1592083b031281602070f0ae5037e82bb40aea0df906fa837cc12320ad906698339c02da0185021281024081e027301dd81bdc0f2606ca809fc2ba415be0e0b06f9837d415ca06fd033b8010c1572003103e181ed415d60ce9009f80e1c10be049281c3c2ae415d60ce9057481bf41be60df5056f8382c0cea0d8906bb8361c1c6a0d4906a2838bc0f4e07a503b381da40eda074503a182b8c15e20aef07b980d4c092e033b03fd80e1c091e0395023f8022402f6017502f0c01c40ad7058105644124e15be0ae5037e837cc1bea0e0b033a835740cee003106fc8244c122a08f7043e821bc10f60ad9057881b1c0d9609270669805b40056090d00c28139c0473018f0022404fe15d20adf0705837cc1bea0ae5037e819dc0086003106fc82114027e08f7043782bc40d9603eb03c981bda027f0845055c82ba415be0e0b06f9837d40dfa067703da82bac19d207c3033a835741b0e07a703d281d9c0ed20745057182bc415de03eb024b83a8c107603950099c048c01110043857282ba40dfa0df506f98010c15be0e0b0081c357c0ce90043857282ba40dfa010302ba82bb4108a0043056c837840bc20dcd048983fec0c72096903a381cdc0ad50043808182ba415ca06fd02ba82bb4108a00430566835241a8a0df906fa82a8c027e0af101f5804cc0de20f95041282432027f0103057482b940dfa05750576821141bf20df503b4820bc0df202390370404ce02ae0cd3057281bf40aea0aed0422800c41bf20df506f9804cc07d6049b037881bdc005607670571804fc0bca088303c98124c0a1a06c882f2c1f140f6e0aeb0675818c40ba3039d07514124e19a60ae506fc837cc1226079300c381b24031e02d1800b80112027f05750576821140bca05d1041d4040e00860acd057282ba40dfa003106fc837d41be60103057680b4419a6013f0137820bc15e2016d024981b2c0d920825000b82bbc119e0157024d825940de206f70015814340ece076d002282b8c031e048704aa8061c08fe0aeb06f080dac0f6e04ca8249c2ba415ca06fd0576820bc15e2016d066982b341a8a0a8906fc837cc0e8e074505778055c0936062103b381db40f220ae3024981ebc0d8e001702748146c12aa0793049741ebe1a8a0d4903a183dcc0e8a07490416823fa09270af102338124c030e0631023f8378415d6036b076a418861a8a0d49057282ba40e860f7303a281d2419a60acd037e837e41bea06f5037b82434105a07ae8168c2b9415d206fd06a48351415120a7f06fc837d415b20de102f08373412260ffb031d818e412d2074703a281d0c0e6e0da5042682bbc1ee6076b06dc818640c420af1067f81bd40b2a07a7056482bac1c020cdf01aa8125c06760ae3034180b441e7d0969857282ba40dfa0a89053f837e41be606c903d5836ac1d79013f808182bb400860acd057282ba40dfa003106fc837d41be60cd30370804fc0d9606c904128005c15de08cf00ab825940de206f9001481da412360047057881e94031e016d0707818c415d509658574820f410aa0af103d581e9402da049b03b381db41c1e0ae305758255606a6093b8318811860916047e809fc040c0dc20cd305768010c159a0ae5057481bf400620d4906a282a241bf20df303a381d140e860aef07b98055c19fe046103638005c09d2051b009f8011c031e0927041e82bc402da049b00c3818c41226092f8575824ae0f6e08808493c2bb41bf20df5037c81e4c11090461857481d1415de015706a2835240e860f7303a48334c0dfa0df906fa820b40f5e06f1037c800a40ed20af100b68126c11fe046702308249c030d) (ReplayFast.packedGroup 3 0x5ad80b68334c051e0ae506fc837cc030a038d0212816b4159a040903e2c20ac0d8d0489857481bf406ba0af100b682ae419ce0cd306a48351415460f6b057780d8c0aea0e0f0544829fc1232059503d281db40ec2076b03a383694091200890034801c41592060f03c881024084a049100c680dd402b2058503c9c156c1581079184f78292c14b6083a8244c06440912041b00c6812040827044d020941b8615d20d4906a282a8c0dfa0f6b057780d8c1572032702ba80a3c06ba0af1070782a2414fe0ad9048c837940b2a07a503b081dac0e8e0da507fd816e4070e041b020483a440c4b05d70566416e615b20ce1066d82b04159205ed077440e1e15b20ffb055c8021c0112))
def a13 : List (Nat × Nat) := [(11,0xd50618254032015), (33,0x6b830c15206002a00dc032008), (129,0x3601a00c90630310152048), (153,0x2500b705401dc0d003801b80c0052008), (159,0x6b830c0c005402400dc032008), (284,0xa0826007002000c8058028008), (360,0x11804c0254070035010006402c008), (438,0x3dc1e20d706182800f206002a00dc032008), (451,0x128080030c1760b005402800d004001c00dc060008), (519,0x7883841860be05c02c0140040), (521,0x2f008003e81ec0f2076034016007a038), (560,0xa083f810007f03b01b80bc03e), (580,0x1ec0f106b83541860c105802a014007903401800b004101c00dc032008), (583,0x1f80f806e0360186054), (585,0x3e013008003c81a00ae03801b8080032008), (627,0xbc820008203e01e00e0060020), (645,0x14008002f81760b8058028010004101f00e0060020), (693,0x3b81860be058029811c02e), (707,0xd5061826412a034), (726,0xd8061830010007f03e81e40ec06802a012408203801b80c0032008), (732,0x80030c1760b00500100062029), (744,0xa083c010007f03881a009e030), (752,0xee06182f816008e01b80b8052027), (754,0x7c83a41860a904001fc09e04101f00f0070020), (778,0x80030417c0bb05c02d41600a0), (784,0x1ec0e106c035c1860b904c015806e019), (786,0xf90618304172034), (880,0x1e20d706a830c1500a003c818009204001c00dc032008), (968,0x3e41ec0e106c035c1860c103c810406e019), (969,0xc305d82bc15602c), (983,0x5f01f20f507083741aa0c30548200082035), (994,0x7c83601aa0d206202d4128054), (1173,0x8003e41e80f106c02e0152078), (1181,0x7f02000fe07603881b80bc04101f00f0070020), (1194,0x7f02000fe076038817809e04101f00f0070020), (1202,0x7c83dc1ea0dc06c035c1860a003e81d80c004101e00e006e020), (1204,0x8003701ae0c305e82e80c0054)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaef03ca8373415b20cab009f800c402320aed0147815d4095a0346808cc2b9415d206fd00c98371c1b96037303a282bbc0f3e0795002182ae41b9a0ad906738370c1956013f0018837e41bea0df3008c820ac0d8e001700c58064415e2016d00c28063c112a0045013780d8e005606f480c8c352415120df906fa820f4105e06f900148141c14a205af04424062e1a920a8906fc837d4093604ad0578820f4105e06f90442800a40b960506808cc2ba403260dc30544829fc1b8e0ae5037e8372c06e6073706d2835141a92074307b981d1415de079503a48010c15720dcd056c8339c1b1a0d810655804fc00620df906fa837cc159a04e900ab81b1c105a005d024d82bc4107a082f037c809bc00520507001e8063c012e018b008c8022200bb0ad905778055c15720ce700c18064408ce0087022b8411400ba034902b982b0203c30ae5057481bf403260dc706e580dcc00860ab906e682b6419ce013f001880c8c06c601e081b9c2b941bf20df30772813a40d91036386838373415b20dcb06e18363c1af20cab037e835241a8a074503a181e540a6e0aef07b9812c406e60af10417800a406c50373856c812c41bee0df500b680614073a05f301bf80dcc06a6089081b1c341c1a920a8906fc837d4107a082f037c809bc0a0e003d0527808260722037e80f0c04fc00860ab9019182ba403260dcd057281bf400620aed0147815d401e50193809f8010c15720ae5057481bf400620d4906a282a8c04120aeb0683833a406460193057680a3c0aea01e103a2814dc15de036304284078615da0ae5057481bf41bf20df30772807820a6f0d4906a281d140e860aef025cc0cec1ee500f3857682ae419d20ae5054f837ec14fa0a87056c8334c0972040902128105c0836018500c18021c0112011700368011c002e00f3066280db618ca001d800e8008e00460c5c80c9c04fc00860ab9010482bac06460ce9068382b9415d206fd0018838d41c4e0d4906a282a8c06da0ad906698016c0e8a0743057783dcc0962033b03f180dfc073a039500c28060c010e016d00b58055c02b2015d057882b24159a0ac103b4823dc0586053702b7836140f4d005b856c8334c15720aeb067482b94153e0dfb053e82a1c1bf20df3036583b940d920825041682b34002e0aef00ab812c40306019100c980e74010e0089077d804140c6a005b0037c01bc00da0497862e8038c1df1036d809f8010c15720209057580c8c19d20d07057282ba40dfa0031071a8389c1a920d4506fc837cc1226036d06cd81d1c12d206cb077281b240f5607a5041282b341b52076703b4836441c0e0aef057182bc41ee60353024b80cec070207e301ca8021c00aa005d0236c15bc1581036d85748244c027e0043055c8082415d60323068382b940dfa003106a4835141bf20df301b681b2c1dca06c903d581e94104a04e903b481d841c0e0aef02f182bc41ee6033b037040db615d20913009f8010c15720209057580c8c1a0e0ae5037e800c41c4e0d4906a2838bc0e8a0743039b82bbc1ee6033b01b681b8415e2083d0417811b40f220883052b81f2a0dc30ab90575833a41a920d4505518125c06e2039d01ca8022400d20ac90161818640c7606450669805b402ba0630830cc2a2414fe060f8307818641b4900f5807a803f408ad046d857481da4109a03e586c881e9a06db0ae5057481d1415de02090575835141a92074307b980cec0e6e07490489804fc00860ab90191833a41a0e06fd001882a2414fe0df906f98175c0bc60acd027481b1c105a085b0310809bc0052036d057881da41eba07a70471838041c160ae300d580d6c0709036d86748125c06e2046d01c880e5408ae003f019ac03cc010d0209809f8010c15720ae5057481bf400620a89053f837e41be60f6b070780d7415e2036d05768243c0f4e07a503b381db40ec2076b03a381d0c15c60da5067c80cd415b20de502dc83fec0bae05e301f280e1c012e020900ec813a40d8e0873042d8188404de002900d5800f403960c93053180da4040904e986a282a24002e04e882f9c0cec092e038a81f2c2b641bca0d4506a483dcc15c60af105778383c1c6a0e27071780cb4064604cb040a80da40fee0349030783bcc0fbd0335857482b940dfa0e0f01b682bb4121e07a703b082a2414fe07a503a381dac1b4a0767057181db406ba0af107b582bbc027e0043055c800c41bf20df506698339c02da049b019a80cb4064603e5024580da408fe084501f581bc411060513031040da606d2036b05648121e1bb6081681f2c2bc409360ae30487838d41c5e018500c6837940996015701b582b340dc207f6819ac2b9415d206fd07b582bbc06ba0af1024d805b400860ab906738334c1a8a0d49070780db415da090f03d281d0c1ee607a703b082a2414fe074703b5836940ece0ae303a4800c40b5a0ddb024380f9407d603e9019a806340dc2058580ab82b32066b0df5037e837e415da0845037882ae419ce0aef054f837ec14fa0a8700c88119c010e00890091801b4107605130442820ac105a0acd00ab83bec00b60457062e80cd41df1048780188010c15ca0ae9037e80d7415e20e0f01b682bb4121e07a703b382b8c0b5a0ddb07b582bbc0936016d055c8339c19a60d4506a481e940e860f7303b082a2414fe074703b5836940eda013f071a8389c1bf20df506f981224159a082b03638005c09ba0487001d8011404de002b037881b840322048b00438022408fe03750034801c406a60819040b80d2410ce07df02ad817cc0a6e058502d2c37b40b4906e180c28175c0c1e050a82d6c05b415720ce70564801a406d20c8d07e380222090f0af100c78121c031a047f00c2817c406d20de502eb819140c1e0ac88244c2bc40936016d055c8339c153e0dfb053e82a1c02ae018d00c88122c010e0089077d811fc0902005b0037801b418ba035f021b83be206db0ae5057481bf406ba0af107b582bbc027e0043055c800c41a920d45055180a3c0aea032701b180db40dc20ce702d6837940911) (ReplayFast.packedGroup 2 0x791036382204051e04e902e5809bc106e06f483c8c2bbc15b2082b041682b340edb015703b5c060c095b0467022b40a3e00860ab9009f80464064e0aed00c982ba415ca06fd06e38372c06e6079f03ca8373415b20ce706e1832ac00620df906f981b1c0322001705788225402da018b80c78061202330ae5057481bf403260dc706e580dcc0e8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7450577835141a92074307b98363403c20aeb06c781e7c027e0043055c80464065a081501a480c9c15da079503a48373415b20ce706e1832ac00620a8906fc837d41be6) (ReplayFast.packedGroup 0 0xc8c06440df208830415816bc0bd101e1857282ba40dfa019306e38372c06e6))))
def a14 : List (Nat × Nat) := [(14,0x2500a804201a0088038015009002800c004), (17,0x454084022009002800c004), (45,0x1f20f006e03601860c005401a00a805001c00dc032008), (46,0x7e030c1800bb05802a011808003a01a00b804d01c00d4040008), (55,0x35019008403701a80cc0520270110048014004), (121,0xf8061830015007603881a00b005401c00dc032008), (122,0x17c07e02d410007d036017006a025), (140,0x6b830c0d006002a00dc032008), (197,0x8c830010004101f00e0060020), (200,0x10007f83e41ec0e807083781b00d706a834818c0c306002a013c09803c00e006e019), (201,0x6b830c14006002a00dc032008), (240,0x6b830c10006002a00dc032008), (260,0x8c83c010007103601a00a0030), (410,0x2500a803400f407003501800a402a008), (433,0xde06c035c1a40c602b00dc032017), (436,0x10007883a01a00c303f81c00de04f), (438,0x2500a804201a009404401c00a8048014006), (441,0x3701b00c304e02600a8019), (498,0x4001c20de06c02c4140060), (566,0x3b01860bc058029011802c), (579,0x4001e20ee074034015e070), (580,0x1fc0c305401f40ec06802f013c08203801b80d4040008), (587,0x3501980c804201b80d4066022009002800c004), (598,0xa083f010007d03a01b00b803c), (604,0x19808604201f40e206d), (628,0x3541860b404e026012a019), (667,0x1c20dd06a830c0e206d), (706,0xc305a01f408203d), (722,0x7a02fc1780bb05c02d4148034), (726,0x1860ae05401fc0d004f02080e006e008), (761,0x17003f81f40e206e034014009a030), (775,0x3681820bf057827012408a), (780,0x1b40c306082fc15e09c), (880,0x2000f006d030c1820b8054028013807f03e81b00d005001c00dc032008), (949,0x7e030010007d03a01b00b804101e00e0060020), (950,0x7e030010007d03a01b00b804101c00d4060020), (968,0x7e03e41ea0d5061830010006c02e00e0060020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d702f1821cc0d8e08ff86d6813a20cef0043014282b7c1be60df5057281c040ce207c103e18224404d2010101528128c096601370018835241a8a0df9031c819140cee0d5d04f4819d41c0a0dff07b982b8c11fe09070363822140a1a083d037a82bc41c22061902d64241e0e020825042b81d741b460678847fc2b7c1be60df5033881ed415d607c1055c833a40f860ae506fc836b40eae06c70577820ac0676042b0566419de15ca07010134820241be6028506fa82b7c0ce202a506fc823dc0de20f8f042b82bc40d8e0dad033b420261bf20df50404419de050a0adf06f9837d40ce207b5057581f0415720ce903e1809a409660cd506fc821e411ee06f503cb8384405be061901d48196415910101802182b940e0204b3009b800c415120df906fa837cc0d960ee5036482094002e0aef008081a7c06e60d9906e2836ac10f2087d0142809a415be08910338821cc10ae086f0322823dc0de1067183388362c0ced08f782db821a211230adf06fa837cc1b220d89033a421f619aa003b0174821aa10f30879043dc0b3c0f0a0af0843cc21c41bf20df5037b81be4058208690578816dc0b9e0a47047c818fa10e30df906fa820f410860af10434821b6059e02c1037a421ae05ba02e501508219a10d30d490544820da10cf0df706f982b8410c70e07034940406104a0aef000b820b40e0204b3066a837dc1bf20df506f98178c09aa050d028c8155c107a0845042b8215415e20507037a80b3c0ec20285008080b7405ca079b03aa80a841b06085d834982b8202030aef01d480404195a0de106f28377415720aeb056082146064607f7819e80dfa0ec30df506f9819c415bd010185788178c15de0acd066a80bd405e2076100b68055c0202018d04de8339c0ef3054f055c41d86091a046b057880b3c1b9205e3057782b341a920d450544829fc200e0ffb031c805ec1b7e0165023f836940c1a0779057180d4c06d60aeb040b820741c1207db077b83dca0eab0dc90544829fc13d2076103aa41f8e1ff60da48283c335413fe0029013480b040a0d0557866a837e41bea06f1037c827fc0052026904fe8141e0caa00468251c2b940e020df906fa837cc0a0e0d8f06c88128c140e07e3036581b2410ba05568251c010c026e04a3017480a2415ca0701066a800c41bf20df3001d812bc002e085d036341f8e0bc609ef03fb818e41b6607e283fbc281c15ca070106fc837d41be60863043881bc40a1a06c683f1c27bc140e05e3057281c0415120a7f06fc837d41be6100707fd819e410ba06c7028681bd40f970e1103cfc36fc1b4906798544829fc1bf20df5037881bdc09e60fa68283c010c026e04a301d480bb405d2046b014482b940e0200310544829fc1bee0df906fa837cc0a0e082b0412820b410e20879042e821d4159a0aef0257828441b920a0704f781bc40dee050d0288813cc0d92067901528384415be058b04f2836cc08ae075d06d28285c13ee0ffb03cac360c0d21058b831f818e40b160cad06f08377415920ab907ed82b020a0f0289057281c0419aa0df906fa837cc0d8e06cb000b836b400760a11028d814340a2a05190503827bc0de206f507c7821a410c60e11050582bc40cf20adf0283827ec0f1a0dbf0803832b41bc20de5029d8172e064e0ab88283c27bc1c6a0e2f0544829fc1bee0df5057181e041b4a0ffb06bd837941bb206a3050c81fe209470289057281c0409660cd506a482a241bee0df906fa837cc0b960a1105368294c0946083b0578821740d9602a503cb81e74206e06f50571800ac0d4a0db702834172e05120ae50380812cc19aa0df706fc837d41be602db016e80a940d960ee503648209410ba001705778414c15c205cb0349837f415c60769816580afc0ded05cb8544837e41bea0da9034f823b4141606f8825fc2b841bee0df506f9838140cf204b586bf81a4a09670df506f9832bc1a0a049b033b82b7a095f0cd506fc837d4007a02b50253c00ac0de104a38536820ba09370d09068282bac0f6a0ade824cc0a941a920d4503a281d4405b602d5868083dca026f0ae503808010c00620d4906a282a2414fe0df906f982a8c026e0ee5041581b1c002e04dd02718126415b2091702eb80b54095604b7024f83e5415d60af102fd81cfc1bca0f5d032040b5609320ad902eb8245c054a082b0380833541a920d45055184024104e0881041e83e5415e2074503a880b5409460f730575834040f6a0adf014283f4a093302a50380833541a920d4506fc837d4154604a70259812fc09760af107ca82bac107a06ab03a281d440f6a07b907b982b7c1a020285001d8075c05d201cb017080ace047e024783c281bda026f0ae503808010c00620d4906a2837e41be60acd009b82094120e06c7036581d141b5a02a503a8813a411da0f73028d814541a0202b304428091c107a0ad9025382bc205670df906fa8127c140e0f8f05784091e120e0cd5044282204107a0af1025380b5409460aeb07aa83cac0f7207b7056f8180409350137866a837e41bea0aef0159812d4093204af0255812cc15e20aeb056c820f41bca05cb02f18401c11060405030d8188c0c2e07b903db82b7c15920ab901428341419b600690044804dc05da01d900e58091c105e06f702f4c1e1405c105cb856c82bc419aa0df906fa8064c0ed2077b03c181dfc0f0a0ae3067d8172c1f1e02b501348405a0b970ad906f2820f419aa0d490544829fc0056050702db8173c1106063b0320810140f7207b7009d817b415be049b855c82b04050a0ce1002a80b84051f02ed00434064e15e2083d066a838d41a920e390544837e41bea06f7037c80ad400520269004b80ba40326050706cf836841b7208e70471822640fca0a6f0571833ec03c302bf01704064e15e205b702e78238c110607e703dc81edc03230ac9009fc2ae402330cdb076f4010e00620ae506fc837d415d206fd002182ae4027e019306e18371c1b960dcd056c80dcc0e8a079503cf82bbc0232032d019382bb403c2049b0578820f40321) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaeb03e082ae419d207c301348128c09660137001882a2414fe0df9033b836cc121e06c704158209410ae0acd057781bc40dee0dbb0708836940bda0ac1019e80154122b037f01cac0e54010d090f856f837cc1bea0701033881ed415d607c1055c833a40f8602a50259833541bf206bf0442820f415e2090f06ae814340cea06f503cd837fc059e0ae3016f80ea40a75090f841e82bc41b660aeb055c833a4054a070102598335409d205f702fd82b0415de033d01bf81b8407520da1039b821c405bd090d86f98010c050a0df5057281c0415be0671013480404054a04b3009b8335400620df90489823e410de085f057881b1c0de206f701678005c0056050d016f80ba4008909078572837e41be6) (ReplayFast.packedGroup 1 0x243e02f60640833bc2b940e02004306fa837cc050a0adf033b824361b0e07c386c7819d20cef090d057281c0402020df3002180a141bea0adf03388241c0f6a))))
def a15 : List (Nat × Nat) := [(33,0x35c18606002a00dc032008), (128,0xf906e035c1860c102a00dc032008), (140,0x9402a00d003801b80bc052008), (155,0x7c835c18608102a00dc032008), (159,0x94030c15006801c00dc05e008), (200,0x94030c15c0a803400e006e008), (201,0x2000fc07c83c41bc0d806b830c18209803f01e00c205c01c00dc032008), (240,0x16007001840b805802b814009e020), (291,0x7f83d81b00d706903180be056), (327,0xb082a00d003801800a4048008), (345,0x7f83d81b00d706903180be047), (362,0xcc04302100c2051), (458,0xb882a00d003801800a4048008), (588,0x16007e83741aa0c304001840b0020), (589,0xf9074830c0c2051), (593,0xf906b830c18207902a00dc032008), (595,0xf606c035c1a40c602b00dc032017), (599,0x8c03d81b00d706182600c205801c00dc032008), (601,0xf906c030c0c2051), (602,0x3701a00cd065031011204c), (607,0x1d00dc06c032418604c), (643,0x6b826410007f030815c0a003801b8064028008), (683,0x1ec0d806b830c13209604001840a003801b8064028008), (709,0x25010006183041780b805001e409204001c00dc06a008), (741,0xc305401e40d2049), (756,0x2c00ff070037c1ae06102e01600a0020), (824,0x1d00d80648318188048), (827,0xf906b830c18205902a00dc032008), (828,0xf606e83601ae0c305d0270132056), (938,0x8003841be0d706183041700b004e02640c2019), (944,0xe806c030c110048), (948,0x7b03601ae0d206301840be04f), (956,0x3a01860b80580290110028), (970,0x3b01a00cd065031016204c), (975,0x37c1b40bf05d027012408a), (993,0x3601920c60620284110048), (997,0x37c1ba0bf05d027012408a), (1009,0x4001b40c105c02c014009e04e0248114040), (1019,0x17007802000fa071034014006002d), (1028,0x1b00d706182fc13e056), (1064,0x2e00f004001f40e205002480c005a029), (1070,0x3701a00ca062030c11804c), (1073,0x3841b80cd065031011804c), (1075,0xe106e030c11804c), (1076,0x30c16c09e04c025c06e019), (1077,0x5801b80c304602000fa06102f01600a0020), (1078,0x6c035c1a40c604b01fc0c205f), (1080,0x3e41ee0d806b830c13c098030817c06e019), (1084,0xf906c035c1860c105e028013c098030817c06e019), (1085,0xdf06b830c0c205f), (1086,0x1b80c304c023010007d03081780b005001c0064028008), (1096,0x6c030c162048), (1147,0x30c17e09e04c025c06e019), (1151,0x3741aa0c305a026012a019), (1155,0xf907483741b00c306082e40a8019), (1158,0x1b00c90630310142048), (1159,0x10006082f01700b003f810007e037), (1162,0x7802a010007103601a00a003801800a4048008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13703808335400620a89053f837dc1bf20df3023580ba4095e004702f18278c002e06c70412820b415de0457019d80cf4067e0ae1056081cf41ad205ed0348836941b1601938279814a2006b00eb0487819dc15ca0043008080a94094607010259804dc19aa0031057582444006a0af1041e8141c20120825041682b3408b602e5016d81e14105e09ff00c94116e15de01650578820f412220de506d9812cc08d602e9017680bdc08b604af02f18101411060adf03dc81edc0396085b033c806ac15c607e50504821c60efe08ea842dc2ae41ff605ed067382b04073b0055004340ace1bf20df50159400d615d6091106f28040401d60db30487819dc15ca004301528128c0e0204b3009b800c41bf20df3011f81b1c10560825041682b3415de016501ce81884087a02e9001a410f6054a0cd50544829fc1bf20df5017280b6c059e02c1039b827a40dea02eb87fd80b3609e60da4801ac2bbc15d604b3066a811ac05f602eb017b8115c08b606bf001a8011c0056055702948215c02f30d8b040a400d615d606bf066a800d4001e001300db832f4059a017900288322c19120ae3056480dae1c0607eb040c406de15d606bf021d810f4153e0dfb053e82a1c1972004d062e808140f7207b5056f8072c039201b7069181422040b0aeb040a820741c060e0d057180b1c190e036b0102806bc15bd06bf86a4835140fb2034907b9418b615d60df906fa827fc0f2e079d050681bdc10ae08148310c2bbc19aa0a9f06fd829f4150e0473023580ba408b6003b001e810f40876000f0009800940b9f0027029f411ce09660cd506fb837e41bea02e5016d80b1c059e02c103ce82b8c0d4a06f706b8821c2073b04b3066a8178c10b604af017480b9405b602c10310408fe1b6602a5038081afc002e023f02eb8178c09d1023f84888379409660cd506fb837e41bea0885044081ee40f6a07b7056f82ae408e603e9001d8075c05d201cb017280b6c047e02c7043881e74073a06f48239c36cc19aa0797070880b6c05ea02e9001d80d540c7609e100b68339c031903558544829fc1bce079e8075c243c0cee0ae5002180404054a04a30380812cc026e0cd50018803ac0d7e001706d68141c15e20355023982bac0f2e0e1106f28244405b602e90176800ec0bc60881031c819140f6e0619055c82b2419ce0ed28283c2b940e02083d047c82214120e088881aac36b4002e06bf015281c0409660cd506a48351415460af1023981e5c1c2202cf01aa80b6c1f2a02e9017682414007605e3026e82214159a0845017980c540c8904738259833541bee0df501f4800ec05d202e5016d821e4058e079d057180fae1ae206a481f4c37e41bea050d028381bd206ab0af106d68005c054a07010259833540f2e0e11016780b6c05ea02e90176800ec0bc604dd028682b340aae0753042280bcc0c86031583728224205e70af100bd818641d36017f81aa82b2201d7090f033b82b940086010101528128c0e0204b3009b8335400620a9f06fd829f4150e0df906fa837cc0d8e082b0412820b4159a0aef02e7805fc122608f9043782154122202db057882bac05ea046b017480bcc05d602ed01d4812bc0c5a0e11016780fac0de2002b06dd8144409ee004703c681d84001e06e503a98190c02f600eb01f4825f408be047301c180e24192a031500288142212fb0df706f980cec067a033f057082b041bfa0e4683a9c05b402ae06308372c37841bba0ab9056080154027100eb857882bbc054a017b009683a6c01d60355022b82b240676061903a982b8207d704b300148276c0dca03eb04f38141c0a52029306c48356c15be0643055c804e402f600ed8076804b20c5b0031002182b940e02067706fc837cc0d8e0137025180404121e02a502e7805fc10aa0cd502598244c05b602e9025780bf405f6048d048882bac11f20af104378209415de082b056682a7c1bf60a7d0543837d40dee06f9001480b0407d6050702888004c0ec2062d057180d4c03560205024280954190e0437821b810ec1077021303fcc086418b9062d84f382bc407d60df706fa827e40c260d7d06c881a740c860a0307844184e13f20e350717837dc1bea06a50353835cc140607f882e7c12cc19aa0df706fc837d40b9e05e3042d812bc05d202e5016d821e40f2e079d041d81be4057e039d86db80cb60d4a0ae280bfc209415de082b056680a940e0204b3066a80e741106015f0322818e402fe015701968063419ce0ab903db833ac15d5032d866a8063c05ea04af04f480b6a02bf0cad06f0837941bba0dd9044882ae415d60ac1056480cb402be033d002a801a405b2037e81cec209415de082b0566820b4054a0701025983354107a084504218215c15e2061301ce81bac058202e5017480ad40a5209e706c4818e2073b0af106fc837d40dea039d031c818fc1bc20de506ee837641122017b040482ae415d60ac1031680c8c067a0d9b06d181b82073b002b066a805b402ae039d03228202411ee051104f480b6c05ea02f300c6804a419ce09c104b7c15441571039d8656837841bca0dd904488063415720aeb056480e74064606588309c2bc415de02a503cb80b6c05ea061306df818fc0c8a016d00ab832b403190613857880b3c1c2207970152835241a8a0a89053f81e340c260da503a983dcc12de0639031f8376412e7017b0316425be05b6046b017a82bbc02da03fb00ab8411c0692018d0575832b4125f0e03040a4184e0f2e02db024680bd415e202cf070882bbc1b36075d06fe8184c02da03fb00ab818c4031a0aeb065681f6410290613857883fec0c7e0de506ec8184c15d6092785648245e06aa047e8487c19dc15ca0043008080a940e0204b3009b8335400620a9f06fd829f4150e0a89053f837e41bea0df306c681e8c1b920dc1016d811ac091a02e9001d800f4056a04af000b800ac004a0027041e8211410e206c7037a82bc41056082504168216c10aa0e11056682bbc0276000f0009832fc18ba004d065c810ec08b6048100ab817c4121d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xda50566817bc0bda05f1057782b0412fa0ce5022b80f2c0d8e023f01c181a0c06a6035705648116e1ae606a2819fc36cc1c220355057882b941bf20df3057181e3406a60d9f06de811fc02da0175056483764200e0905042a82bbc0eba06c7026e81464159a0d9300b2835a40c190323801a8243c0cee0ae5002180404054a07010259804dc19aa0031001480cfc107a06e3037582bc4058202e5017480ea4007a004702f182814002e052901498362c1ab60adf030982ae415c60ce90191814ea067f067705728010c020202a50380812cc026e0cd506fb837e41bea033f017280b6c04ae03eb815f81e7413fe0a4d037c82b8c07d60868819fc00a4006a01010075836cc121e067705728010c054a) (ReplayFast.packedGroup 0 0x33f819f81e040766))))
def a16 : List (Nat × Nat) := [(26,0xf906b830c18207002a00dc032008), (117,0xf906b830c1820bc02a00dc032008), (118,0x26c0b603b00f807003701a809402c015), (175,0x1d20d8061830416208003e814006e035), (188,0x4001e20ec07402c0112070), (191,0xc305701fc0e206f), (201,0x6c035c1700a004f8264128088), (219,0x29c14808003e41860b003f81f40f607003681840b005000f0070010004), (258,0x5382000ec074030c16007f03801840a0007), (287,0x3e41e20dd06b83541860c105e828012a08003f81e00c205801c00dc032008), (345,0x3fc1ec0d806b830c0be047), (358,0x6d035c17409c04c825c12408a), (373,0x10006d035c1820b8058028013809904b8248114040), (377,0x7f03801b40c306082fc13808003b01c40c205e02e016006e020), (394,0x12806c030c1820b103880e006a008), (401,0xf906b830c18205702a00dc032008), (406,0x3781a00ca063030c11c04e), (415,0x17e0be05c01fc0f907b83801be0dd06d03601ae0d506903401940c6062030c1820bd050027013209204502000fe07803b01c40c205e02e01600a805001c00dc032008), (426,0x1be0da06182fc17a09c), (437,0x4001e20ec06782c015e070), (462,0x12805401a007003501800b4052008), (500,0x3781b00d7061826412a08003f81840a003801b8064028008), (501,0x3d81c20de06e83601ae0d2065031818606102f815c06e019), (539,0x6901fc0fa07b02a014c084022009002800c004), (542,0x5802000dd06c035c1aa0c306082e01600a004e026410007f03081600a0019), (557,0x3b81a00cf065031815e04e), (569,0x2c00f906e83601ae0c304c02000fe06102e016006e019), (743,0x2d0108074037011007803801900b8048014004), (784,0x3f01f20dd06c035c18609804001fc0e806102e016007803801b80d4032008), (790,0x2000f907a83841ba0d806b830c16009903801b40c2019), (863,0xf1076830c0fa06d), (882,0x128061830416207102480e006a008), (937,0x14003f81f40e204101c00dc06a020), (1020,0x54c084022009002800c004), (1053,0x3480e405a02a014c084022009002800c004), (1069,0x250100061830417a0bb05c02c01500a003400e006a008), (1080,0x8003fc1f40f6077035c19e07e), (1159,0xf906b830c1820a102a00dc032008), (1163,0x17e07f02000fe076038817807c02f), (1171,0x2fc0fe06182b810007f03b01c40bc03e), (1175,0x4001e20ec074033c160070), (1207,0x3a01860b80580298110028), (1209,0x7f02fc1740b605702780fe037), (1214,0xcf06181f40e206d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43001a82bb401d604ab07ca8127c15e203eb025d82b64096e0aeb06f2812f405120cd50018837e41bea0df3077281b24002e043d028d800ec06e6013506cc8369c1b56063d02e28186c0c4608f7056483e3c0052046702f380f7402520069079c8115a08cf0df906fa8236c11a606f8822bc2ae415d60e2706a4835141dfa081d06c581f4c0893023502a9410f61bf20df3057281b2415b2043d06d3836ac1e99043d86fc837cc15ca06c9056c82a2414fe0373028a83e0a07d70cc1012bc1dec1d7100eb8021804241a0a0035057680a2419aa00310572838bc1c720df906fa8095c002e03eb0075813740a1a0519028d80f84159a0449021e80eec081a04170023800a41f1e06f505788113e10a602cf04ee80b72087b0aed014483354087a049901dc82bba08930aed01f0838bc1c720df906fa80ba4085e00470204800a4064e031d07c782ae415d6085302de83c9a087b0aed0144833541bf20df5020680414082e0af102da8011a07d70ae5012b8005c008601090682800d415da0289066a800c41c6a0e2706a4835140076018f01748105c0706040d020480c9c063a0ab905758378c077602a506d68126405b60aef03d081d0c0e6e079d040a83dcc069207df02748205c07d60137056481f9c0fd60af1081b82b8a07d70d4506a483dcc0f3a07a303d082bbc15da031d057580c9c15720de3071782a8c0ba605db01f48224c14920619041140fa60ba603cb82fb81912026f0137056c40eee15ca0df906f981b2c1066048e81c1c37e41bea057501ec80f7407c20e49012382bc204af0043008483414006a0aed01448335400620ae50717838e41bf20df506f981b240d8e02a5036782bbc07760257019182bc407b2040d020b810bc056a04af016f8213c0de90323857680a2419aa0df906fa80c8c06af02b5001e800ac1f1d0323857680a2405d20417019180d4e1096040c812bc38e40d9e0e27057682bbc0776083900848341405120cd506a4835141c5e0df906fa82a8c020a0af1012b80bd4085e040d020380f7407c20327018e81bc415720aeb0287814440a2604f706f18153c0aa2052f02cb83ce415820545017880cfe15b2033d80ac80cee19c601828178c23f405cb061b03224095e02120d05008282bc4054a0aed0144833541a920d450544829fc1bf20df5019180b6c109607a103d181d0c0e6e079d03a3827fc1ee60f8f02798144c04ae09e907ae80a160766063e812bc2bb40512040d02378109415de0cd5056c82184208a0a0f05608377c102e07e70564804de19ba011180b580612020b02a5057680a2419aa0e2f071c80f64081a042f019180b6c142a09dd0429400d600860cd5001882b941bee0df906fa837cc0e0201370259800d415b20105041e82bc402da0111036481b1c054a082b0412820b410ae0855008080b7c159a0aef00848055c050a0187023980b6c05ca046703ce80b1c08ae0ae30352814dc1af6062c8088c00d415b20105041e82bc402da0845002182b940e0204b3009b8335400620d4906a282a8c002e0111017a8123405d2018700c2832b419d60ce7066e8338c15d60ab9056482b040f6e01090142800ec09ba03e9056680b3c06ea015707ca8240c02cb07d3040e4044615ca0017001a82b64020a083d0578805b4008607010259804dc19aa003106fc837d4022202a5016f80fa408e60285013482b7c021206f503da800ac15d6004506758062a02230ae5000b800d415b20105041e82bc402da0845002181c0409660137066a800c41c6a0e2706fb837e41be606cb07728209410ae0855056682bbc02ae018700c78122c02120285001d80fa4059e02e5016e821ac0902047f015081e6c0ece044f057081a5415c60d6901a980da40fc1010986fa837cc0ce20ade8082c00d415b20043057281c0409660137066a800c41bf20df506f980bc4064606cb077281b24104a082d05668005c01d6016505778055c06e6018f008483664030601870082832b419d60ce7066e805b402220aeb055c82b2415e2086903db81f9c0de206f9023d809a404ae02dc8191c33541bee0df906fa80a9405be06f7013480b9407d602da816fc1e5c10f602de8178c00d400860ae50380812cc026e0cd50018837e41be602e900b281b240d8e02a500804059619aa0df906fa8005c01d602b50253801120203046b017a82b6410560825041682b3415de015700c18061c195a0ceb06738337402da0aeb055c82b2415e207b703f38115c0d7e08f5040e403ae002e050d02ab400d600860ae50380812cc026e0cd50544829fc1bf20df506f980404054a06770075836cc006a032300b281bdc0de207970708836ec05b60da501d9811ac0bde05ed02f8823b415de0ac1036380cf4047f082d022b40596020200eb06d98243c0cee0ae5002180a940e0204b3009b833541bee0df5041e82bc402ca02e5016d811cc058e02cf048981e740bc60ae30352835ec08790165841e82bc401d6067705728010c020202a5009b81c0419aa003106fc837cc05d2023f001d8005c0d8e082b0412820b4159a0aef00b281882047f02ed023580bd4107a0af1001a8040401d60db3048782b94008602a5009b81c0419aa00310544829fc1bf20df302f1808fc0a1a0511027981b1c1056082504168215c10aa0acd057781d840ea6016503728115c1ff6033b06d281cf415c1023f82f180ea405e202e90246820f415e20843042280c8c006a01010075836cc121e067705728010c054a04a30380812cc026e0cd50018838d41a920e2f06fc837d4154606f503cb83844059e0355019f835f41b160d9102948005c047e04dd002382b3406ae0ae303c680d4c1b3e0485023f81fec02da0175008b8043c200e0ac904828217c0b06058105778151c02ca060d0082815940892054f067480e0a06af0e1106d982a2414fe0dfd03c081d740bde0da4819fc010c107a0af10167804041c22079701d48123408d60845001a803ac1b66090f033b82b94054a04a30380812cc026e00310544829fc1bee0df906fa837cc067d) (ReplayFast.packedGroup 2 0xaed01448335400620ae506a48351415120a7f06fb837e41bea0df30551804241a0a00eb0255812dc0976049f025e83e5415d60ad905788379407d60467015281b3c0eae0745036383d74002e0473001d813a405d205fb0170818f40c820d8f06e08171c1dfa086903f283e3c08ff02bf0571411ce0a2a051b083e4119e1bee0ae506a282a8c1a92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x48b801d8005c0d8d0467857680a2419aa0e270717837dc1bf20df506f98171c0ba60869055c83e3c065602b503e480ba40cea0d05017081e14057e032c8075c010c006a) (ReplayFast.packedGroup 0 0x191c351415120a7f01d9817ec0e7a0aef07b9812ac1a021053019180ba4106a))))
def a17 : List (Nat × Nat) := [(26,0x3e41ae0c302a00dc032008), (117,0x7403601ae0c302a00dc032008), (128,0x5841f20f506a830c18008002e00e006e020), (130,0x3e01ba0d806b835418609904001fc0e806102800e006e019), (132,0x740360186048), (136,0x140060020008203801b80c005e020), (155,0xa0030c18008001c00dc05e020), (178,0x8003f41e20ee07402c015a070), (287,0x2f80fc07c83d41aa08003e81b00b803c), (299,0x3fc1fa0db06b835419405a), (322,0x4001b40c105f02e016a0a004f0248114040), (367,0x2c00df06e835c18608003081700a0020), (370,0x8003fc1820bc05c02c015e0a0), (376,0x7f83c41820bc05c02c015e0a0), (401,0xff07c03801ba0d806b83541a40c4061830417a0b504f026010c07903081600a803801b8080032008), (413,0xa0030010004101e00e005a020), (414,0xa0030010007d02080e005a020), (415,0xa0030c18008003e80e005a020), (425,0x2f00ff07c03dc1ae08003c81d00b0038), (427,0x2300ff06c035c1a40c604c01840b003801b8080032008), (449,0x5801b00d706182000f2077030814006e019), (477,0x1f00dc06c030c0ea054), (485,0x80030417c0b805a82c015a0a0), (500,0x80030417c0b505802b41520a0), (501,0x1fe0fd06d835c1aa0ca), (542,0x8003fc1fa0dc06d03601860b80580150080019), (548,0x3a01c80b405802b01520a60440218108028), (551,0x16007f03e01ee0f2073037c13208003f81d80c205802800dc040019), (555,0x2000fd07703a01860b405802980e0028), (563,0xff07c03a41c00d806b83401860c105c82d413c09804702200c205c01c00dc032008), (569,0x7f83c41820be04c8254080019), (575,0xce06181840be057), (581,0x2300f406c03541a40c406182600b005401c0080032008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b100b9c35dc1e4d000d857882a7c1bf60a7d0543812140902017500b982b240fde048301af8347c06020303062e80034197101ed857282a7c1bf60d4906a2829f4150e0aa3015e8347c08720d33069783e54079a075101e883dcc03da0c67062e40af6153e0dfb053e82a1c060203d3062e80f3403ef000d02844073e15ca0df906f9806fc0d8a02a5057582bc407b2049f056f83414153e0dfb065a80af403820c6700e78113c03ee043b014bc110c042b0f5301e6407de19820af1054f837ec150e0df902428120402ea0ac903f78120c03ee035f014b8347c060a02148241c37dc1bea0ae307018116a089f0cc1057582bc41a920d450551834ec075e0d39014b83e54090a01f705718380c0fda0efc808ec2b3415e203d906a4835141c720a89055180ebc1a720d3d07ca8120402da011d056c81634088f05d301e1c17ec0b450383857882a7c1bf60a7d054380f341a3e0357828480d1e06be048480e0c2a7c1bf60a7d054380072001f05390299814941a920d45071c82a8c001e001301dc80ec416da0f95062d82dbc0eae073f074482dd417160c5905bd8315416fe0c5105c28311417120c3705c9830b4173a0c2305d58306417660c0f05dd8301417860bfb05e582fc417a60be905ee82f8c17c20be705ea82fbc179a0bf905e28300c177a0c0d05da8305c175a0c2105d0830bc172a0c2906cf832dc17ad01bf841a80f0c15990105857682bc407b2049f056f8341405120cd50717838e41bee0df906fa81244082e0427021780ad40076003d016d8392400560025001380a94198e0d0b016380b3c15c606ed0429816f40b62011d008280c74064e0aeb055c806361c060f27008ac35dc0d49010586a482dc415e20adf029c814cc0a4a0a9f071a8389c1bf60d45053e82a1c1c720df706fc837d4039601c9063382db418ba0b6f00268070416ea0cb900df82dec1a260d19068d834a416fe0c3d06298316c09060b8507448111c17120c5907e882e3c18ae0c29062583114186e0c2f06108305c181a0c0305fc82fbc17ce0bdd05e982f2c17860bbb05d982eac173a0b9f05c982e541b320b8a8075c010c006a0aed01448335400620ae506fc837cc01d60321008a82bc4093e03d902048105c085e018d036481444054a010501a380b3c0f2e102e8082c04141a0a04a706ae82b7a031b0aed057880f64093e0289066a838bc1c720df906fa8005c008e003b0014800ac0a3206f1037a8129c089d0115801a803ac06420043057680a2400620ae500c682b6409760115028880d5c05d2041701c18102206af0cd501ab814340a320515028d815420a230ae506fc837cc0d8e083502ab40456006a0aed00218063415b204bb007580c8405120cd5001882b941bf20df506f98101c082e042f021980d5c022a0d090675814441f1e050d036480a9405b60537050780dfa0a230043001a82bb405120cd5001882b941bf20df30014827fc0a0f00470279c0b6c09ab0017015281b22022b0031002183354006a0aed00c682b6409760289007580c84080e0425009b82b24082e0357021782b941bee0df906fa837cc15d607e7026a83e3c005209ff00238005c0d9202a5016d840bc195e0cfb04fe8045209ab0031002183354006a0aed00c682b6409760289007580c84080e0425009b82b2415d607e706ed8105c06ae042f023782b9415120a7f06fc837cc0a1a04f3028881b24054a049905778129c05be0507008280b6c0f42079d03a3820641b4a0a0d03138117c142608e48253c37d41be604a681c1c37e41bea03dd01f080e0c0dee0cfb03bf82b8a031b0035007580c8400860aed0144800c415ca0df906fa806340aae04d5027480d5c1b320dad06d3836ac082e048f01dd8101c081604b7025d80f7415d60f8f0795816bc10d10321857680c840a1e0aea826ac2bb405120cd506a48351415120a7f06fb837e41bea0aa306e4814340a32051b026a83e3c0aa203dd04f382804082e040b084180f3c096e0f95057580fac1eba107c82abc2b3415da0ae50713838e41bf20df3036481b1c0d9e03c3041c415461bf20df507c7814a4005204f7800b8011a031b00eb0021800d415da0289001882b941c4e0e2f0544829fc1bf20df307728063415d60d09025b80c840f9a07cf06f08174c1abe0507028980d5c09ba0dc9027b814a409e603b28289c2bb4051202e9020b80e0c081104f786e4813dc1e990507815282bb405120cd506d1836740e6e02db0174810bc06ae108302d0819e2031b0df30572837e41dca003505768010c1a920d450544829fc1bee0aa300c6818440c3e0507025583e5407d60fd48283c00d401d6050f00c68141c0c3e08fd06f2837cc15ca0df907728010c15da0289066a800c41a920d450544829fc0a2604dd06e4817540d8e06390418820d407660aef020381cdc0e7a042f02a3c414c1ee50513857680a241bf20df5047b8100c1f1d050f83de81efc03410507830f803ac006a0aed00218335400620df906fa812ec09ee08f707c782964092504f78576812ec15ca0df306fc83b94054a0289066a837d409ba09e904f58279c0d8e0f8f041a81444080e042f016d8129e195e0d050191c19d415bd018d847e837941be60ae506fc83b9401d60043001a82bb405120cd5001880c8c031a04dd02ea81b1c0c760169041a812ec13d6032b82128101a031b08fd06f282bb405120cd506fc837d406ae018f020b805a40b8e05a902e9818f4157204bb01958100c0b420f8f037b836ec10d10169847e837941c6a0e390544829fc1546063b0322812ec1b66016902fb817ac0bf60ac106718063402da016b056481f9c09460da503c1835bc11ca0583044c829040ac104a3870b8119e0ef608e48191c23f41bca0ae50021837cc1bf20ee50152803ac006a0aed01448335400620df706fa835e41b0e0d8f03d1837241b82046701918190409760357017480b6c205e0cfb03c280cb206af0cd506fc837d406ad032386e08372400860df30572837e41dca07a3001a82bb405120cd50018835240645) (ReplayFast.packedGroup 3 0x6c00c41bee0df505788127c07b20105020480c74064e0aeb055c80034002e003b017483924058202c70167805d415c60e030352835dc1ae2086902d7816ec1e4d000d8572800d415da0af101ec800c400860289024f803ac0dfa06ff038180414081a01bf056f81024064e0ab9018e82bac1bc60e27018c830f41c5e0311062480ca41a0a0cd506a4835141bf20df3055181b14054a02db024680ba405f202f7017f80ad40076003d001580094004e0b71000782b34039e0175000680ebc1a72011d07ca812040bea016d00bd82b640ba6090b03204003615e201ed0006405d615720aed057880f641c5e0e3906fb837e41bea02c7016782b8c0dda0e03042981a940b7a))
def a18 : List (Nat × Nat) := [(6,0x1fc0f8070035c1aa0c806182600f206102c01500a004901b8080032008), (7,0x133899440e0dd06a830c0f207501a8078032015), (117,0x3601ae0c302a00dc032008), (138,0x3781a00cf065031811204e), (180,0xa003fc1e20dd06b830c1820be05c02d414007903080e006e020), (185,0x3c41700a9053023c0d2028), (198,0x3c41bc0cf06503181700a905301a409c028), (223,0xf506a830c0f2075), (224,0x6182500a803400e005400c004), (246,0x2980f406e830c0fe07b03a81c80cc06402e01500a003400f006402a006), (251,0x7f03e81ec0cc064021008803c01900a8048014005), (266,0x3d00f807503901a80cc06402a0108068022), (331,0xf403f81f00f607503901980c805b02a0108068022), (350,0x58c1e80c303f81ec0ea07203301900a803400f006402a006), (400,0x7c03a4186069), (401,0x3601a00c6062030c110048), (405,0xa083e010007903a01a00b0038), (419,0x17e07f02000fe07a03b01ac0bc04f), (427,0x17e07f02000fe07d03b01ac0cc06402f013c08402200f007002400a), (449,0x2fc1740b103f81e80c304001d80ea07203301900bc05402780d003c01c), (481,0x7e83d01820b805a82c8128034), (547,0x7e83d01820b505902a4128034), (563,0x8003fc1f40ee06d835c17c07e), (577,0xf1077030c15e04e), (593,0x8003fc1dc0dd06d835c17c07e), (595,0xd806182200c2051), (618,0x1b00d5069031018606102e8150032015), (633,0x5801c00d806a83481880c304001840b00540280080032015), (635,0x2300d506182540b0038010006402c008), (643,0x2c011807003601aa0d2062030c10006102c01500a0038010006402c008), (647,0x7c03c41d2069), (648,0x1f00d806182500ea054), (649,0x8c83e01b00d706182000d006102800e006e019), (675,0x2c00e0066021810808003e81840b0020), (683,0x1f00d806182d0128054)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb037e81bfc0e06016d002a8019415720de300068073c0fce0ac906468335415da0289042082b7c1a0a0df906fa837cc05ea02e9021780b9c026e003d0206800ac004a01bf037681b1411a6000f0566807040ba60cc300b4832a41b0e0cd9008bc153c020f052f05604027e001a00310021800d415ca00eb037e81bfc0e06016d002a80194039e07e705648323419aa0aed0144821040ffa0adf068282a7c1bf60a7d054382a2414fe0df706fc837d41be604090212811bc082e0415020e8109c085e0137001d800f403920741016d839241bca001700158009418ba02a506858331c0dda004d00d481b14038208d30464832e4034a0fd1065f8043c03ca0479009d832a415820cdd0040c18040c790065856f8341415da0289066a82a7c1bf60a7d0543837cc15d6031d024981024082e04270217810cc0076003d00e480b6c1c92002500138319c1a160c5d00d480b5c05a6035b00324015602da000d002182b9401d606ff056f834140e0606fd001a82bb405120cd5001882a7c1bf60a7d0543837e41be602c7057182104013e0409020b8109c085e0433001d800f4039601c903a080b6c1c9200170012807fc18ce02a506858331c03ea01fd062e81b140382004d010c806a41972021700708015415d6006581c48348c03c601a4802ac2b9415da01bf054f82a1c1bf60a7d056f834140812042703a08072418ce0c5d015b806a400ce0301021780b6c198e02a500e5806b4086a0431021081074082a046f06fb8043c07d608ef041880154158207d300328349c032e010700a780ac200cb0ac106ef82a7c1c6a0dfb071c837cc034a01e300f2832a4010200650083833b419de03ad01978347a01030e27071782ae40f920ce9040e40196153e0d4906a282a8c0102005f80aa8019200ab0ae50418823bc197e0dfb0544829fc1be6014d00838017c00aa01a5055c8402c08f20de3067182b2415b2061b009d82394113e063c8087c2b9415da01bf06338389c1bf60e3906fb837cc15de083908298053c01f60ae100d2838241a460695022e81f5c19ea00b505604027e00860ae5007581bf419aa0703001a82bb405120031037f80034058e0ae30420825fc12ea098d00b6826d4134a0adf0682824c412d6098f04c1826ac12f60e2706a4835141c5e0df906fa837cc1546031d018880c6406520327057583124187a0939055c8378c013e02f50174810bc05f202e7001d800f4081a0017001580094004e01bf049681bb416e206c504248003c054a0acd00ac826cc15de03af0151814bc022e081d040b835f41b0a0d8b02a78154c0ba60f39056c804dc0a8a033d0087818ac0af6018700aec05740aed010f856c82bbc159a0e35071c82a24154604a304728160c1be20569044c8167c089a058d00878061a022f0d4506a482bac1bc6043b07b982b340a5e098704a6825441346092904c982674133609b704a982a7c1bf60a7d0543823f4117608bf04b082b64026e09af04ae80cf4022e0c9b024281f6c03d201e700ee8319c1d5d048584a082b24128a095d05758378c0876097104998264c133a099b06fb825b41bf2097906fa8259c1be6096306a28265c10360d7d06c28160c0b02056f02ae83ce402ba093d049a8255c1239045582bb8060e1aea0582808bc2b64067a0941009b82b24128a0961049982b34129a095104d1824a4136e095306fb825b41bf2097906fa8259c1be60963071c82a241546018500c18045c021e015d022a824d41292095902cf826541242058d019fc156c127d02a3857782bac1582016f047e80cfa02df0aef0575838d41c4e081d040b81afc1c1207de80acc2bac1a920d450544829fc1bee03eb03ab81d4411de016507b98207415820479045082b2411ca01538314802860c4e0da4804fc2b9401d606ff056f800d415da0327055c80c7415d60de3019480c6406220031002181bf4001a02c70571805b41a0a07030144833541a920d450544829fc1bee0df906f982a8c05b60e4901528342c05920439022182b0402a608fd040e8205c1b1e0d7d06c2838241ee602a1015183e5407d6009f001d8005c0d8a089b0453823940a560f5c804fc23f415820de3057682a7c1c6a0dfb053e82a1c14fe0aa300258105c08f2040d05648186c11ca058304518223c0ac200a101788027c0ba60cb9056680c0c1e690153857582b941a920d450544829fc1bee0df906f982a8c15b20ce300c28060c02de015900a983e54159a03eb047783bf4106208e304728363c1afa06c5036d8223c0a5a044f82718369208870aeb00b282bbc20a60ae1021dc38240fae081a80b2c23bc02c90439857682b941bf20df300c781094007603d3820680c16002e01bf036240b1e15be0d05057680a2419aa0df706fa837cc059e02c7018e80ca4064e0aeb055c8378c1c060817077e81aa411fa0aef06ba835cc15920137017a80b6c20a602a5042e40b1e1a0a028902048109c085e01cb0100c08041c91016d80068010c15ca00eb037f82b7c1a0a0703037e800d415da0289066a800c41bee0df906fa805b409260409020b810bc007a0e49001581e14058e06ed057182354059f06a706be81a7202db000d002182b9401d606ff056f834140e0606fd001a82bb405120cd500188389c1a920d450717837e41bea0df3018e80c4406320329019382bac18920c3d055c8378c02ea02dd017a80ba4085e02f9015a800ec007a040d000b800ac004a002700df82dc40d8a000f015282b34059e0d8f06c5838241ee6030503768230411b208d500b640c161a8a0d4907b982b3415ca02a5055c82bac1bc608e1046e8231c02db081d01828174c15b2016d00c380614198a0c9b06718070415820c6701afc1f6c03cd0305855c8378c0a9e0169029782b641582016d017fc338c030902cf8575837e41bea02c1037682374118e08168160c230411aa081680e7c37dc1bea0ae303bf8041202eb0df706fa81e14058e011d8571804160fca0e0303534003600860ae5007581bfc15be0d05038181bf4006a0aed0144833540019) (ReplayFast.packedGroup 2 0xd05054f837ec14fa0a8706fb837e41bea0df3062e80134029a02db072480a941a160cc70164810e40d8a0cb9009b806fc197e017102068105c083e003d001581bb411a608c907e88056415820cd9004cc026401a10159853f82a2402760de30713838e407d205c1041c836940fa6052d00a7c35f41029014d86a482dc415ca001700188010c006a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2700d7801cc007a004900d14053615ca0017055c8003400620043001a803ac0dfa06ff0381805b400aa006500e781f9c15920c8d066a82bb40512084103f481ff415be) (ReplayFast.packedGroup 0 0x2d30ac107ca805660fa600738300822c20093))))
def a19 : List (Nat × Nat) := [(6,0x3f81ae0c302a00dc032008), (36,0x4c02180b004f02480e006e02f0100064010007), (42,0x1dc0de06b830c10007602a00dc032008), (47,0x9202a4144086042019006a02c0140094044004), (50,0xf807803bc1c00de064030c13008003f01d80c205401c00dc032008), (57,0x8003f41e80ec06e030415a07c), (64,0x8003f41820be05802b4140040), (76,0x12e05701b807c03b01800bc05a00e), (79,0x6f035c18608003b01a00c805401b8064010004), (80,0x7f836817e0af04f027012408a), (130,0x3fc1e20de067832818c04e), (131,0xc305a82a414a02c), (135,0xbe058028812c07e03e01ea0f1070037018608003081600a804501d80d4040015), (139,0xe806182e016a0b00548220058028), (142,0x3fc1e20de065031818604e), (166,0x26713283a01bc0d706182000ec07002a00dc05001900a802000c004), (167,0x4001e20ec07402c011e070), (169,0x3fc1b40bf057827012408a), (172,0x8003f41e80f106e030415a07c), (174,0xb005682a814808c03e810407a02c), (178,0x7f83f41e20ee07402c015a070), (180,0x4001e80f106e030c1820a204302100f802c), (182,0xd706182000fe07602a00dc032008), (183,0x8003f01dc0e806182c0158070), (186,0x3fc1e20d706181fc0c205f), (193,0x3b817c0b005782a811a02e), (231,0xff078835c18604e), (256,0x2c00e006782000f2061028013c08e019), (337,0xa003fc1f80ee074030c1600ac04001c0070020), (352,0x7f83dc1e20e806802c00fe070), (359,0x1dc0de067832818c04e), (383,0xa0030010004101f00e005a020), (386,0x1b80d5069031018607903a8150032015), (415,0xd582ec15e0ad), (431,0x2980f1076833015a05c028013408800c), (489,0x5e01f00dc06a83481880c304001e40ec05802a00e0032015), (540,0x14107c037018609804001d80b005401c0080032008), (541,0x3c41dc0e806682c015a070), (545,0x16007f83b81d00e006182c015a08003801840b0020), (551,0x6d03541740b504f025412408a), (554,0x1dc0be05e02c015e0ad055029005c02c), (578,0x2000ff07f03f41f80fb07d03c01de0ee07603ac1d40e707203801b80db06d03501980cb06501dc0ec074030c17c0ad05482900fa07002080dc05c02c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8305c3803340f0a02bb016481bb4005601e9001e8239c031e004b004b8036c05d20417009b80b6c054a00cf04348367c1b320da106da8094c18520be505f682fdc18020c0b060a8307c18560c35006882b3402420aef044c80a9c08960441021f8101c02d30cb9018c8049606060d1e8090c379415120a7f041883d7c0bf6016902e9818f415c20ab9066e838240fa20e69076f403461bca0ac9057680a2419aa0ae5071a8389c1a920d45071c837e41be6011b020380c6406520327061e82ae418820c4d062b8314c024204e90362820e41136089f040a818f41b0a0e09066e805ac1ee6100b006882b04014700a302b8404861bca0e35071c82a2414fe05d307af841f414860898808dc2b941a920d450544829fc1bf20df30551806fc077206c507ca813a40b220f5e8067c379415920aed02d7816ec023e012300678336419ba0cdb0560818ec0c820ab906c3817dc0c020f2705668392c15dd00cd86a4800c400860cd5001a82bb405120ae5007581c0c0dfe0adf00068073c0fce0ac90024832340fca07e9071c8013407aa0c5b0744831641c5e03db062480f8407ba0d05037e82a7c1c6a0dfb053e82a1c1bf20df5055180b7405ea02e9021780bec05de02f7009b800ec007a020706f2800ac004a011b0090804940dda00cf0066815140ef60783066c8336c1a6e0b95056082ae418a60c570626830fc186e0157018c80ca41a3e0301062e8004c159a052f02e98155202af0ae5000b8352416e20adf05768389c1bf20df3020380724037e0d25063381b14187a000f00a64009e00ca0e2f001a82bb4009a03db06248314407c203dd01ec8003400860ae5007581bfc15be0d05038181bf405120cd500188389c1a920df906f9805c40542077b03c281e0c05ba02e9021780bdc02ae003b001e80c84002e002500138101c03920b9505b8806fc1a4a0c670362830f4188a000f061b8053205430df906fa81bb411c601e986dc823da02af017100068073c006a0aed002680f8407b603d501ee80f6400860ae5007581bfc15be0d05038181bf405120cd50018835241a8a0df906fa837cc05ea046b0174810bc05f202e7017b800ec007a001700158009c023606ed03c281dfc02ae0de5040b820741c120f7300e281f5402ca0ac1023c83204159201dd030d80a9411d2089b0362407161a8a0d4907b982b7c1a0a0aed054f837ec14fa0a87057781afc054201dd06488326c18fe005507f080ee4080e045f018c80714080101dd86a2835241ee60a9f06fd829f4150e01e700f48319c032e018580ee83aba02af0d4906a282b64030a0187064d832b419c60cc5040b8207415820e0903ed81f4c1ee60aef01508055c056301e700ffc319c0381017180068073c009a00430572803ac0dfe0adf068281c0c0dfa0035057680a2419aa00310477823f415de01ff00b883644195a0de306ed8202c042e0ab9056480bb41fad01ff856f8341415da0289066a82b940642080504078085c05d2042f017b800ec080e01c901dc8319c03fd021786fb837cc05b61053015281a5415c101ff85728005c15b20adf017a80ba405ee003d03a08046c03820cc500c3405c6001a08fd056c823bc15de003505768013407c203dd002182b9401d606ff056f834140e0606fd0144826ac19aa003104bd837e41bea01f5001d800f4002e002b008d824a40dda0171001381e1405ba02f500c38331402ae01c080b8c37d407c20df901ee80a2419aa08ef00fa800f4005606ed001d8319c00260c6304a6805c4159901f580c780ba4088602a280b8c23f415b20961047782bbc136603e104d380f7412fe03d904da826dc15be0d050498825ac131e028904c18335412a60d4906a281b4c0f0a077f0462822f4125a098b016e825d4135e02f5017480be405ee0137019e80a8c007a01c9021d8049407fe032707b98254413420939055c80a840a5e098700f380d240909004d80068010c15ca00eb037f82b7c1a0a0703037e800d415da0289066a800c400ca0e2706a4835141c5e0df906f9801340ef6078503bf81e0c05ba0ae3017a80ba4085e02f9001d800f40812040d000b80094004e031d018880c640652032700df82e5416e20aeb0624830f4157206c506f180a94001e0acd002a83144188a0c3700a68319c02e201af0477823f415de02a3056c814bc0876033d07b98079c0eba034906d9836c40add01af8575835241a8a0aa3040b820741c120f7300f380d240faa0f9480b8c230c11b607e700b882b2202db0ae10704837dc1be6033703ec8391c1581014d86a482dc40a72053302928351416da01c105b7832d416ea0c2905bd830bc16fe0c2105c28305c17120c0d05c78300c173e0bf905d582fbc17660be70087c2eec17ba0bc3004fc2f4c17950065871a838e418aa0e87062c8314c1d120d1d062d4015619860c6300e04013602da000d002182b9401d606ff056f834140e0606fd001a82bb405120cd5001882a7c1bf60d49053e82a1c1bee0df906fa837cc00aa006500e781ff40fce0841056480124029a003b001e8005c0056002503768234c02e20c5d004f80134035203190204811bc083a042702178072405b60e4900cb80a94198e02bb057081b1403820cb907048043c035b07d1034a405c615ca0017064682bb405120cd500098318c159a0171015280b6c05ea02e7009b840e419520de5055c8336419ba05d30560806960bee064080b8c2bb415ca0df706fc837cc0d8a01bf04188103415de041502178414c19520ae1066c8382415820d69034940536191a0d050576837dc1be6018f002580ba4082e0137016d81024081a0de5015280c7406520170804fc389c187a0d4900188010c19aa0035057680a2415ca00eb038181bfc15be000d037e805b400aa006500e781f9c15920049064681ff41a0a0e2f06fb837cc013e031d018880ca4064e0c49055c8378c029a003b00c78012c05d20417009b80b6c081a02a500b8c06fc02d20ae10704820540d2607d7064182b0419b20ca880b4c35241a8a0aa3023c8414c02d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x80d04098085c15dd00cd816d80a9419be013701c5823f40242045305774009e001a01cf071c800d415da004d01ea8316c1d120c59071780f6c189203e101ee80f6400860ae5007581bfc15be0d05038181bf405120cd50018814e40a660525054f838d41bf60d49053e82a1c1bf20df5001381ff40fce07e905648323400920b7105b982de416fa) (ReplayFast.packedGroup 1 0x25c063c0096009700eb80ba40722041700e580b6c1c92040700fe80a94037e06c5027480334159207e704718033e11de))))
def a20 : List (Nat × Nat) := [(19,0xf106b830c10007002a00dc032008), (37,0x11907f83e01ec0f107003781b40d506903201880c305f028013809804001f80f207103401840b0054028013c09203801b8080032008), (38,0x6b830c10007602a00dc032008), (42,0x30c12805401a005401a006), (50,0xe5e0c3), (79,0xc70611), (81,0xec05e02c015a08c03580bc05802b), (103,0x16008083fc1e20e006a830c10007103081600a0020), (135,0xc985e9), (141,0x4001fe0dc06d030c1820b0050027013007903a815006a019), (146,0x46c0e406a0330190084022), (166,0xddc21f06d030c12805401a005400c004), (171,0x377099c43e1780a403e01b40c806182000d005802a014007001e00c8054010006), (180,0xf207203501a40cc05a024810807402200f007002400a), (182,0x1e20c303e81b40d604c), (194,0x3901980c804f026812c084022009002800c004), (210,0x80030417c0b805a82c015a040), (214,0x7e83c41b80d0066832818804c), (215,0x5302000ee074030c16007002e014008800c), (226,0xbe05e029814807e03e01e20ed07003381980c8061825010007203301840bc05802a013c07002000b8054010006), (238,0x14c066030c0e406c03301700a004f0248054018006), (244,0x1860bf04c025c06e019), (250,0x2320ff07e03b81d00e006182c01000700308160070020), (255,0x6182500a804501a007002a006), (267,0xb003b01c00d5068030c10007d03081600a0020), (336,0x8003fc1ec0ee06f035c18609803f015806e019), (344,0x2980cc06182500d805c02a014009a03400e0054018006)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3210084819cc0e3a0e050706837fc004a0f73057582b8c05d2042f017c80bf4061a0313015f80104081a01a701278005c037e0d3b03628347c054a003581988079a006301430134831d415720c77056f8328c19420c7b06fb837d41be610830217810cc004a0673033a81eec0e2a0aeb07b683d841c920381057182bc4058a002b83f980b3a004b0e0b06ff83db415c5000d857282a7c1bf60a7d0543837e41bea0df30006831ec193e0ca10651831c418ee0c7506358317415be06c3055c80c040dfe067103dd81f040f8e0675057582bb41c160dff057482b8c096e028902898009405b60e4907b680a940d9202cb037a800ac004f0017028680102004b0aed057582a7c1bf6042f01d481024080e063501bf80f5407b60d21068f4003615ca097b06fb825b41bf2097906fa8259c1be60963071a8389c1a920d45071c82a2414fe0aa300188254c00860cd5001a826ac15da028904c1803ac0dfa06ff03818263c12d60adf049880034004a04ab025b812ec093e04bd04d883e54133a0aeb04af82b64136a09b901f58073c1bca0027036981b540da2078503bf81e0c125a097f04d38262c12ea004d006d8251c01c2095900678174c0b9a094f04a880144126e007506cd832ec0eae0dc502c7826240c7a094b04688236c0c4609af045a822cc1336095b035d806fc0fa207d303ea824a40a5609a104b88250c046a056304ca836141266093f077e8248c0a960938803ac12ec093e04bd06a282a8c1a9204ab07ca812dc15d600db056c8379401c200cf02e6801440ba60ac90544829fc1eba0da5031e8223c1b0e0d8f003a823a201c30a89053f81d2a01b70ad906f282a2414fe07e7030d823a4111e013b06d28025e0c0a063c8026c2bac15b20de5056f82bb41c4e0e2f055c80c9c0f92004d056481f9c0c36003b004ac23a41146081c8026c2ae415be0d0506fb837cc191a0cdb00348022405da009500ec80b84195201c901528320c03ca0ae103e881a3200770de5004b4009e00860035057680094096e0aeb025d82b641bca000d00e7837dc15ca0d4505518352409560f9501f5812f401d606ff056f8341412d606fd04c781c0c05120cd500188389c1c5e0027036d81b7407c2084904bf801340bf600cf02e982ae4064e07c9001d82b24012f07e7030d83bf41b1e063c801dc2bb415720327057283524191a0049066d801a401120097020d802540076040b06548005c01fe00548067c2b6415120a7f0066c19040c720dc507ae4013615da04b70575812ec15b20de506a282a8c1a9204ab07ca812f4093e0cd5057282a2414fe004d06c38363c1b8a013b07ae8223c0bde08e5032081f9c0bce0ac90028801d600ea07ff045981ae4116d00758566812dc15d604bb056c837941a8a0aa306a4812ac1f2a0e27079e81f440fa60f730560808d408f20cd902a9802541fb500518564835241c5e0aa300294013612a2092d057680f84131a04b70575812ec15b20de506a282a8c1a9204ab07ca812f405120cd50572838d41c4e0e2f071c82a2414fe004d07ae83e0c0c7a05e702f7818040b1e0da5011a8252c197a052d06be835dc1aea0d7106b7825d4128e0ac902b1824fc00a2032901938154c00a7007502a2401461c4e0d4506a482a8c15da04ab07ca812ec15b204bd025b82bac1bca0a89053f83d740c7a0601011a824cc0c0e095704a182b9409d2092904ae83e0c159a094f04d2826e4093e09b504af826741362093101448260c1356095304bd837dc12da0df904bc837d412ce0df304b18264400a202a503a8822b4114a098704b88265c1e7a081904d7815240a9607e9049b824e4133209248028c180415820aed01448335415ca0d4906a2837dc1bf20df3008d81b14081608a7020a81a5c08f20f728026c2bac15b20de506a282a8c1a920f950576832ec0eae0605031e8233411a6061b045a822cc159206bb00df81f440fa6052b07b982b041b0a0479077e810540642040a8013c010c006a0aed0012812dc15d604bb056c83794001a01cf06fb82b941a8a0aa306a4812ac1f2a03eb025e8127c01d606ff056f834140e0606fd01448335400620dfb053e82a1c15120a7f06fc837d4004e01e9030b818440c46061f07ae8186c0dda013b065d818141592002901ee80ad4057e01ab07a68323400a6013500eb8096405d202e100288072c025a02550193834341a820ab901098174c04360acd0070832e2004f0ad906f282b9415120a7f06fc837cc11ce088f009d841f40c7a05a9030282294113e04e9036240096001a00430572803ac0dfe0adf068281c0c0dfa00350576800c41bee0df5002680f7407c20027057580c74019a0025057181dfc059e07f303f880e04017b0cdf05644009600620043001a82bb415ca00eb037e81c0c0dfe0adf068280034009a03dd01f080334004e0aeb018e80a2419aa0d4906a2837dc1bf20df506f982a8c004a06ed0015800f403ae02e9020b80724039602db07248101c03fa02a501c480e0408a601e3005e83e5415c20ac103ee83c02004b0ae5007581bfc15be003505768009c15d6031d0032838bc009a03db062483144001a0043068281c0c0dfa0289066a800c41c4e077b03c281e0c004900cd8144833541bf20df501c880ea4007a0e4900158012e0f0a06ec8013c00d415da004d01f080f7407b2000d0572803ac0e06004301448335400620df906fa8073c004e004b006781bb4005608690066800f4023e012303f38036c01a30ac90064c337c019100cf802582b9401d606ff056f800d415da0027018e80034039e006507178013407b60c4906288010c1a0a0703037e80a2419aa0031071381dec0f0a0025816e80ba4085e02f7001d800f4080e074100e4800941a4a0b95061e8055c188a0c368066c1bfc15be0d05038181bf419aa002b0369800f4054202e900674012e15ca00eb037f82b7c006a0aed001380c74001a01cf002680f8407ba03d90021834140e0606fd01448335400620df906fa837cc1b320da103c181bb4005601e906da8012c0079) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf506f9831ec18ee0adf001882ba41c160715033a400c618f60c77063a82ae4009a0aeb05728010c15da04b700184013615be0df506f981eec1c1a06728021c2b7c0f820041838d8042200630d4906a2800341f4a03dd00a1809a4153e0a8706fd829f418d60c71062e806a406020c77056f8328c193e0c7b064b800a415ca0df906fa837cc0062) (ReplayFast.packedGroup 1 0x38c200c0836038700448369400d2007106df815aa00eb0df306fa82b7c1c160715033a8361c1a920d450551812a41e5e074507ca400c615ca))))
def a21 : List (Nat × Nat) := [(6,0xd7061815006e019), (18,0x160068832418608003c81840ae009), (19,0x2300d5061825c12a05801c0080032016), (21,0x3fc1bc0cf06503180de04e), (24,0xc302a00dc032009), (26,0x14c06601c40d605c028013408800c), (29,0x2000ff07e83c41d00c105e02bc0e0040), (32,0x1f20e806a8324186048), (33,0xf906a830c152048), (37,0x7f83d81ae0d206302580be056), (38,0xf106182a4110048), (40,0xc305b02b814e037), (41,0x7302d815c0a7051021806e02f), (56,0x2f210007883a41be0da06182c01500a004e024811c08a03881a008003801b80c0052008), (58,0x3841aa0c304081e40e2048), (74,0x8003fc1fa0f607883b81d00be05e82c00fc070), (75,0x8003f41820be058028013a040), (94,0x6182b80e2031), (100,0x4b815c07102780f805e026), (102,0x2000ff06d03041780b80580248114040), (103,0x8003fc1b40c305e02e0160040), (104,0x4b81860ae038813c07c026), (109,0x4001fe0fd07b03c41b40c305782780fc040), (112,0x1fa0da061830417a09e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4170213800f4007e0ca7066983334002e01c900e582b640d8a0c6700d9824640ba601c102ce818e200f70ae9070782bb41a920d4507d2809bc15ca0df706fc837cc1212083103d481b14002e04e3001f8030403ae0259020b8102c0236007b0059806b415c100b386a4835141f4a0a9f06fd829f4150e0cff00e48072c03320d2500d9806ac18ba0ae301e881dcc079a007f869d8093a00f7090906a48351415120a7f02c88166c01fa00f7045a822c41eae07d103e981f54081e0f7305608338c00d30c8100594004e15ca0ae9000581b340e320009055c8378c0f760e0f0576801c406520d4906a2800341f4a03dd00a1809bc00620029054f837ec14fa0a8706fc82b3402d6090903d48063c0922041702118109c085a0069001e800fc0a920ca706698004c039201cb056c806cc036201ab02e68317415c60301010c801fc0ec6077103b781dcc01c20af10127818f402f601290096801ec01c6021306878120408fa049d01b081fb41a3e081900cb81f4415c1018f8137805ac159a0aed057282a7c1c6a0dfb053e82a1c1c720a8906fc837cc0816011b00df80ec4077a06c5000b813a4007e069f06cd836741b5601d70433822d419fe01c900e580664036601b100d58317415c6030103b78347c15e2017182228225a02d70acd057682b941c4e0e3906fc837cc15de011b01dc8105c1072003f000b81b1200170009055c8378c0f760aed003880ca41a920d45000683e9407ba0143013782ba4006200290572804840e92074503a181cdc0e8e0aef07b98046c19fe046f020b8106c084e01c900e5806cc03560ae300a08372c02e2016b02ab8146c0015016b855c8356c1b960aed06a483514001a0fa5001482b9409ba05d90288805ac0a510171857182ba41c1e0df706fa81e9c100202ce80b5c2bbc15720de306a482a240ee2076f028282bc40b6e05bb024a8103c1e6e0157882282b0202830aed00a1835241a8a000d07d2801c404de0ae90018800a415ca0df906f9800f4007e0c6706558334c199a0017056c807040d8e0557048c8164c00c6058a8090c2ba415ca0df906f980504091d000986a483514001a0fa5057680f74028600710574800c400520ae506fc837cc1546000907ca81d140242014187b581b241dca0da706e5813a202430ae9048482b940e8a0e0f057680ca41a920d4507d2809bc1c4e0e2f06fb837e41bea0df3033481c640f92054b06f1801a40812040b00df81b14002e003f00eb80964024207a906bc8360410ce0135867f8072c0356032c8090c35241a8a0fa501378048415b204a1057881ddc0ede024b0091c06ac15c5012186a4835141f4a026f0043828a40942024b0578803ce0356008983b782b8a010f0f2907a3801b61b5604e88034c2ba412120e0f01378105c084e003d06558329c19a607a900e582b64081e0f2906df806ac01c2006783b182b8a00130aed003880ca41a920d45000683e9407ba0143013782ba40062002905728389c1c5e0e3906fc837cc023604170213800240f92054b06f181534006e003d001f832ac194e0cd306668005c039201cb056c8319c0366091900e0818e407720063036681b140b3a08ab041c4018e15ca0df906f981b1c0b3a0556801bc378c15da014306a483514001a0fa501ee801c404de011b02138106c082e0ae90707800c400520ae50544837dc1bea071906e58270c139e048f03a181cdc0e8e0f73067f8072c03560ae30005814a40a0a0db706dd81a9200170ae906e581c6402860017026e8011c159a0cd3000582b6200130aed00a1801c406520d4906a2800341f4a03dd01378046c15d20ae5038a819ac0f7600fb0004827d4091d00098574835241a8a000d07d2801c404de0ae5038a803ec1b96041b020b82bb402860031001481cdc0e8e0009000b813740a36004705668334c15b20de50005c24640b2a00f302c54002615d20ae503a381cdc1a920d45000683e9400e2026f038a803ec15da014302ab80024195a0cdb06708339c15920ac1056c817dc123205d5030c819020013007104ea82ba415ca0747039b81d0c1b96041b020b8383c1a920d45000683e9404de0031001480224010e0069003682b241bb6000900238334c15b2091902ea818640c75000984df835141a920f73067f8109c082a026f054f837ec14fa0a87053f800dc00aa0c6506548317403820c8f00058019c19620d9300048133c035609d100e88065c00c500fb820d8105c15da01430018835241a8a000d07d2800a401f60ae48038c2ba400620d4906a2800341f4a00290572837d41be60adf070581c540212067506c38357c1aba0ab900a0801c415d60f6b03da8143c15de0aed01ee809cc02360417020d803ee007a003f065283334002e008900438155c00da0c65007d807020237040901e78102a00e30adf06f9837d415d20e0b057281c540cea0d5f055c805041aba0d8700848224400620d4906a2800341f4a002906fc833a4064a0071057681ed401d6074503a181cdc0e8e0537057783dcc1a06011b03638005c09d20045056c8244c024207a68022c334c09620209002240486157201410544829fc0bae06e1057883d740eea011f81d98191202370ae903a282bbc0e8e0737056f81c54021207b506f9837d41c16067506c38224410560873043782b340f4e08af056c803fe0c7200f381aa818ea01d70df306fa82ba415be0e0b057281c540cea0d870084837e40d960075843781e9200e30ae9057282b7c0e2a010906f9837d41c16067506af82ae4064a0d870713838bc1bf20071036581e9410ea081103e6401c615ca0ae9003a835241a8a000d07d2809cc15be07150084837cc1bea0e0b033a8357c157203250674805041aba00310014837e40e86053707b98340c00e207b5043a80dfc0d8e0391000b800fa00e30ae9057281d1c0e6e007506a483514001a0fa5013980f7415be07150084837cc1bea0e0b033a8357c157203250674805041aba0d7706c38224400620e27071782a2414fe049303e6803cc08120cd302ca8246400e1) (ReplayFast.packedGroup 2 0x470005c334c15b100098576801c40652014306a483514001a0fa5013782ba4006200290572837dc1bea0e0f000482ae40f76000b038c81b3400260cab06bc836040f32003d04338075c02690013857282ba4001606cd038c8002415720de303dd82bb400e2032906a483514001a0fa501ee8050c04de00310014837e41be60013003d82bbc0236))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xad90652832b419be0ce506e681404008e0ac905608177c002e061902ab800a60bee06428009c2bb415d20ae506fc837cc091e06c9077280eec002e040b04678105c1e82) (ReplayFast.packedGroup 0 0x1ec046c0952041702198218406fe))))
def a22 : List (Nat × Nat) := [(4,0x7c03c41d20c3030015006e019), (5,0x618300042019), (9,0x1f00dc06c034018607603401800b005401c006402c008), (20,0x6082f81700b505802b4140040), (27,0x3e01e20c806182e015209904401f40d006002a00dc052019), (30,0x1f00f007083681b00d506182a413807d03c81d80e206c03401600ae054028013409203801b806402c008), (34,0x1e009803e81c40d8068028010407003000c8058028008), (49,0x3e01b00c305e82500a8035), (51,0xe106f836c18604e), (52,0x9602b00d804d01e00c005a024), (54,0x3541860bd05a026012a019), (56,0x18606002a012006e019), (58,0xf907a83a41c20dc06c0340140060), (61,0x7e83e01e20dc06b03201860b5058028013007603401800a804901c006402c008), (63,0x15606b01d80ea07302f01600ae016), (67,0x3f41c20d506183041700b004c0254080019), (68,0xff070837c18604e), (117,0x1f20dc06181800a8048), (121,0x3fc1c20df061815c092047), (125,0xbc83e01b00c305402600d005802a00dc052019), (127,0x2000df06d030c1820b80580280138040), (141,0xbc03e00fa07903b01a00b0038), (143,0x4001b40c105f02e016a0b0050027812408a), (144,0x7c03c41b80d806181800a8019), (145,0xce061815c092047), (160,0x12808c03e01e20d806182600c005402280dc032006), (171,0x2f80fc06182b010007d03a017009a041), (184,0x7f03ec1e40ea06d02e80fe06b), (199,0x5e02000f8070837c1b80c806182d0130076034015c0a804901c006402c008)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x130009057581f340f9e0d07070581c540026074503a181cdc0e8e05370577800f41ee5
def a23 : List (Nat × Nat) := [(4,0x1f00e907303901c20d5061821810807903b01a00c005802b815009203801b806402c008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)/2<2126 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)/2<2126 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)/2<2126 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)/2<2126 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)/2<2126 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)/2<2126 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)/2<2126 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)/2<2126 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)/2<2126 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)/2<2126 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)/2<2126 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)/2<2126 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 15, outRef (768+i.val)/2<2126 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<783) : outRef i/2<2126 ∧ newAt (outRef i/2)=i := by
  by_cases he0_6 : i<384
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<783 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<783 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<783 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<783 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<783 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<783 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<783 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<783 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<783 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<783 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<783 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<783 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<783 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<783 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<783 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<783 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<783 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<783 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<783 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<783 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<783 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<783 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<783 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<783 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<783 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<783 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<783 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<783 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<783 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<783 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<783 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<783 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<783 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 14, newAt (2112+i.val)<783 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2126) : newAt i<783 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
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
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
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
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

end C6NextFresh
open Replay ReplayFast C6NextFresh
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
