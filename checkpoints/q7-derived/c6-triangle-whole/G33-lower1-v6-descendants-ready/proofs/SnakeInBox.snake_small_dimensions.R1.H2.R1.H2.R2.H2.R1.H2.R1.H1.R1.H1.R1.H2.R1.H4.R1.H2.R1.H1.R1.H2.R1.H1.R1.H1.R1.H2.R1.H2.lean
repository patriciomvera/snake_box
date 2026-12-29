import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x46c1461e2c1441e181421e141411e1076f146434c17b834e1ae434f145c5ec44050c50830212084020f43950c414d053b06e81b914d853506d90c3056415d114413a112813710b41530754158055c16c08d413104c01af06b822d08b01f007bc1ee06981a1068019f05d0171048c122 else 0x1af894428585f317bc5f122d0a8a22d515a14a052b14a8812146c9b81470810285081126dd136432843f114d1051da096d203894020348ae4521134445910443202141de8218085c21644cd115431c1e11d9c1e507901fd0714828071082620901c0208d114431815f1d901600588161) else (if page < 3 then 0x1b246c21b286c32eb46c82ec05f92d60c2e2d545221494b1b30491a146583600d7035e0d74ba80d6035a2d38bb60908baa2e9caf32bc81e62ce41d007381ca421014e053414c0524aea2ba1083453113844690cc1b389651b746de25886df258cab11b80a2b2a7c6bf1aeca181af4942 else 0x2aa8aa947f11e84494a9b2a68a9330d0cd8479d1904490a27288ca1c2878a1f47d51e646e518f459115444f51234354bd4256495c256c95a332cce2252494a252cbbd253cbb825408b922fcb5d22f4b5b334d163206c8142060b20205c81632e91ca4669131422d13c2f4c6d61b106c1)) else (if page < 6 then (if page < 5 then 0x3944f2222a081d2078e123d14e113cf8e0e2014de61dfc7803720f1c37107693ad8ede3ba86a51ad46ac386c5e11794e0b3820ec8373c50c144851036ec225089822736e0e00079c1e937dcdf50594daf36b4abe2afcac32b00ac42b04ac52b1cac948011ff47f5192461d17e4498aab else 0x30acc203b00ec33f54e3c2e78bc12f2cfc22f28e193860fe23f74fdc3f10b082c18fbb2b40ad52b30ad82b34ad22b68ad32b6cacf2b50ad73bc0f633bb0f833e58f623e50a832a18a85282ca0f3a309ad26c4e633cc4e5f3d44e613cbcf603988f303d3893e24c893824d09333c8ce4e) else (if page < 7 then 0x3ebcfb03eccfb43ec8fb53edcfb835fcd7e35ecd7a35e504541e0d6e35acf9b3e750393e7903b41a8d543e1cf89409cf8a40a505d3e00d173448d143da4f6b400d0063d68ff53d70ff44194cc63cdcf3b3ce4fd8415ccb6323cc8a3224c883ff0ef13ffcef74004ffe30ecff13b9d034 else (if page < 8 then 0xc603100c142fd0bc42e70b7024d0b342bf0abc2a309f826a03bc0e404200cc023408201742db00ac0354804ff72e94fb92b8cfad2ae4d853608d71357cd573500d393468cee3390ccf3248c523118c292f80b5e2adca2025a095320c08191e4c7781b8c6cb17e85471498246082018a else 0x1f107ba1ec47ab1e900001d2875f1ce87311c9871c1c306ff1bc85d317305c616fc5e616d85af169859f161857515a456013e44eb14444e313684d113244af124848611a82da0b642d80b802d70b582df0b542d40b782d30b482c40ad82a90b742980a1c27409883360cbc3280c84349)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x31e0c7131a8c623214c582fecbf43024beb2e2cb832e7cb7b2d98a6f29a0a602a04a562900a3727f49f227aca09278c9dc27409c3266c99226b0987248491b245093b240c8fa23bc8d923388c3225088e222488222a887a21c08662178850211884020e47ee1fa47e120187dc1f507cb else 0x490535b4d688ad4d6523b4d6123a4d5d356202923148c122f4d5122e4d4c6e84d493514d4134f4d392244d352234d3134b17ad21f487934948753484d1c515485534648513450da12124845343484034b48292094d00196481933e0479205006885b3484cf933ccd683538d303428c9c) else (if page < 12 then 0x4a1938630412854a113844a0cbe249f538149f13804dfcba349e937e49e537d49e137c2d312724de92714de52704de13772c413714dc136f4db925f4db525e4db136b4da8a894da52554da12544d9d366284d2534d952524d913634d889b64d852454d812444d7d35e24fd35d490935c else 0x2d7c018037cbef2d68b542c74b181bd86ea1ba41bb06941a2051c13e04a8125008401f107015006f813f04ac0794e8cd704e88d564ad8d1b4ac939d4e70d194a993994a9539833452a14a813954e50cb74a79392324d29b4e4129a4e3cc904a3938c4a3538b4e28c2c4a213884a1d387)) else (if page < 15 then (if page < 14 then 0x37b4fd637acdea3ef4fbc3698d8e3fccfd73f30f0839e4e7439cce723850dc036dcdae39d8e0336e8db1365cd1d20b878f2c04b002bfc777325cc953368cc41b9c74d335c74432f07433280c9632505451168afc2fe0c380d9cc353050bf72f8c2072d4c1890618aeb2ba4ae70470cb4 else 0x4140a9600508b735790142eb0c8e2d40bb741552c44b0d2bf4adcd86001501532d4c0d4080151288436548113764dd53734dc8f493d30fe83d28fe641990643ca8f2d3f2cfca4160f19413504b4124f07416504a4120edb3f950353ac8fc8408ce713a10e8039fd02439f8ff238d0feb) else (if page < 16 then 0x3c14bbf00f0078363021d01dc0220350fa63e94f7124e82441b30e993c10d8f3628935362cd8d18ccefc3218aca03080eb36200b01668a8b361c0be24b4ef424dc92b03709391b5c6d9364410f001cafd411c1560758d180844f9835e0f8c00350522ee8d342ebd04e4808abc3a1823d else (if page < 17 then 0x3a14d672b202131428e771af019c2918a82077c6b3285400e34c4bc92e98ba42554a171c40ceb2728e8941c810c24f0b141ab8e7a39d41f10d7d00a2a988b13454cc12f7c77b32f8e821ac06cd179c1e035d0d732ef8e8b25386c539f420e40141403a04dcb36401bf066419a075cf06 else 0x13a4255c21c1b946e425208b01de4e882094e782b087652f486393a1c77d2e84770201c7633a288a92820e7b0868d0b086c761)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4e413904e413904e413904e409fb4e413904e413904e413904e413904e413904e41390069d3904e413904e4139039642cd2ad93904e4091d0841390049ce710b453900000e760810ef10818d7a33dc69f0d14b712e88a160534e5e33d8e5c33e4d6a0b74d600d30a1e005cd7904a0ab9 else 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e402654e413904e413904e413904e413904e413904e41390) else (if page < 3 then 0x4e413904e413904e413904e413904e413904e413904e413904e40d1a4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e4139008613904e413904e413904e413904e413904e413904e413904e4075c4e413904e413904e413904e413904e413904e413904e41390)) else (if page < 6 then (if page < 5 then 0x4e413904e40e684e413904e413904e413904e4139039993904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413901b013904e413904e413904e413904e41390) else (if page < 7 then 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else (if page < 8 then 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4e413904e413904e413904e413904e413902db53904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390) else (if page < 12 then 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390)) else (if page < 15 then (if page < 14 then 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390) else (if page < 16 then 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else (if page < 17 then 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390 else 0x4e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e413904e41390)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9302980cc036017009c044006ce037013801f380dc05e027dc05e027003e701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027d405a029012e1020808403304042019008e1020808403b0404201d008e1020808403f0404201f008c1010807c0330404201f00ec7c23b1f088c7813c03e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e01600747813c05e01f007c0340160074742331d088c201f00e806ed80ec03e01bb601f00d802fb00f806c0176c03e01d00df601f00e806fe01d00d802e321118c016007002000c80580280088c02600b0038010006402c008ae03700f805f700f805c00fb807c032017f806402e007d403a01900ac40120030010004401c00c004440120050018008002200e006440120050018008002200e004440120050018008002200c0045100880340133c05e01f007cf00f803c00f7807c01e0079e01f007802ef00f803c0173c03e011007de01f008803e680b402200d9a01d0088036d00e804401b3405a00d005cd00880340176804401a00be804401a00b920290088026900c804401348044012007c8044012007,0xd400cdc0cae0c800c530c250bf80bca0b9d0b700b430b150ae70ab90a8b0a5d0a2f0a0109d309bd09a7094308df087b0817080107eb07be079007620735070706da06ae0698063405d005a205750548051c04ef048b042703c3035f0331030302d502a8027a024d021f01f201c401960169013b010d00e000b400860059002c0000) else (0x10407e03b00fc101f80ec05f0407e03b01bfd02080f403b0407a02d00ec101e80d403b0407a035016fd02080f40770407a03b016cec25f3a05d00f807803b01900a80353a05d01e807c03c01d80a80353a05d01e807c03b01900a8035e4082039014c101c80a4033e408203901ac101c80d403304072035014f902080e406f04072037014c101c80dc06b37094cdc2233605b01d807c03801b809802db80cc04e0179a8476680b403a00f00700350190093b01b80d4067c4082031014f102080c405f0406202f014c101880bc05b2f096cbc2532f08fcbc23b2f088cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b815c06e01f00bc0540260074b42532d08fcb42232c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b00780300168090019b405a025006eb01780ac017ac07602f015f602f015802f580ec05a02bd602f01680aef01680ac017d80bc05a02b94847e521119402a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801800a404c0089402a00d003801800a4048008,0xe2d0dff0dd10da30d750d470d190ceb0cbd0c8f0c790c150bb10b4d0b1f0af10ac30a950a670a390a0b09dd09c709b1094d0920090a08a60879084b081d07ef07c107ab0795077f0769075306ef068b062705c3055f05490533051d04b9045503f1038d035f0331030302d602a8027a024d0220020a01f40190012c00c800640000)) else (if page < 3 then (0x1fc0be05b00fdf02d813c03ffc0c205f00fe102f813c03f840be057027e102f816c03f840be05b027fd030817403bf40c205d026fd03081740b7840ba05b026f902c8124033e40c205900cf90308164093e40c205902bd4c28f530a2f10308144023c40a204d008f1028813c023840a204f008f1030814409f4409e049008d10278134023840a204f026e781bc0be04fcf028813c01f9e06f028813f3c0be051027ef028813c08f7c0a204f023d3019806c02e014009a04a00667832c09e04bd605b025802f5813c09600bb604d025802e8e103c7033811c00f8e057023801f1c09e047003e3812408e007c7033812408f8e057024811e8a103a084b682129a0847e82111a0020008203e01e00e0060020c1040810406382041018808704082039010e08104072031c102080f40438204101e80c70410204101fe0810407e021c102080fc0738204101f80f7f810407e01f8203f017807ff810407e0378203f01b807e080fc06e02f,0xb410b130ae50ab70a890a5b0a2d09ff09d109a309750947091908eb08bd088f087908630835080707d907ab077d074f072106f306c4069506660637060905db05770548051a04ec04be04a80479044a041b03ec03bd038e03780362034c0336032002bc028d025e022f020001d101a201730144011500e600b8008a005c002e0000) else (0x2fc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fafa171be8586fa11fbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cfe07b03580eff81ec0d605bfe07d03d81aef2161bc8506f211fbc03e010007903b01d00d0038bc03e010007903b01a00b0038fe07702b80dff81dc0ce037fe07903b80dee216bb88586e214db88506e212fb884b6e2129b8847ee2111b803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a00308103881b40d30207103781b77819c09e02fde06b02780bf881bc09e02ffe071037813f881bc0ce02fe206f033813f881bc0d602fe206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137e81c40da06bb584bed40ea03d01b80d806b02500ab881a4092029f207103480a7c81c40d2049f206903380a7881a40ce029f2071034819ec6153b18516c6127b1840ec2129b0038010006102f01700b0050b0038010006102f01600a0020fe05f027807ef815c09e01f,0xc7e0c1a0bb60ba00b8a0b740b100aac0a7e0a500a220a0c09f609e0097c091808ea08bc088e08780862084c08360820080a07f407de07c807640700069c063805d405a505760548051a04ec04be049004620434040603d803aa037c034e0320030a02a60278024a021c01ee01c00192017c01660150013a012400c0005c002e0000))) else (if page < 6 then (if page < 5 then (0x5882bc15608fb105782ac14fd80bc05802b415408c0167502b81580ab0510228055d40ba05602ac14408a0157582bc15608beb05d82bc157760af055822fac15e0ad055d782b415608be805c02c01520a604400a2c41520a7044db02b81500a7051021804dcc0b6054029c1440860137382bc14e087e705782a414f5e0a9053821f901580a80528288108024e10608284133c20c10508277841820a104fdf028013e09a04b023803dbc0be050027c13409600f6f02f814009f04d023803db80bc05002741340940465e028013a09a04a0230039b80bc050027413408c00e6d82ec13608bbb04f826c117b609f04e826f601700a004c8258128088b8050026412c0940440063601700a004c8258128018d805c028013209604400627c132097043d7027812008f045021801d9c09e048023c1140860076702b812008f045021801d9e0af047821f3c15e08f045d6027012008d0450210019980ac04802341140840066682b411a08bcd04e8234117900a8048022410c0840046482a4112087c904c822410f020710308106040f2061020c081e40e20418103e81840830207d0388106040fe061020c081fc0e20418103f81e40830207f03e8106fe17dbf85e6fe171bf8506fe13bbf84defe11fbf03f810007f03d01b80bc03e,0xec70e980e690e130dbd0d670d380d090cda0cab0c7c0c260bf70ba10b4b0b1c0aed0abe0a680a390a0a09db0985092f08d90883082d07d707a80779074a06f4069e064805f205c3056d051704c104920463040d03b703880359030302d402a502760247021801e901ba018b015c012d00fe00e800d200bc00a60090007a00640000) else (0xfa06f03701b60ca04d016be01b20d606a0320130058f906c8324133f20e106c8267e41c20d9064f703781a00cf065031811ddc0de068033c19408e02767832c11e04fdf067832c09fbe0d1067831f4419e0cb027f5833c19608bdb067832c117d60db067832fac19e0cd065ed833c19a0cbe706b833c18fce0c9063811f3c1920c7023f3833c1920c7808304142041808304162041c105882840830106082e4083820b90508107041720b1020c041820bd020e082f416204180830417e041c105f8284083820bf05881070417e0b9020ff830417e09fff06082fc15f820bf057827ffc1820bf05bff830417e0bbc105f82ec15ffa0c105e82eef81780bb05902a813403afa05f02f01760b204d00ebe817c0bc05d82a813403abe05c02dc1640a604b00dbd817c0b805b82c812c036f405e02e016a0b20520252f01700b50590290128034f405e02e016a0b204a00d3c41820b1048f883041620a9c105882a4123e20c105882b7041620ad048e082c415a0a9f106082c415f820b10578247041620af054e082c415e0adee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700bafc15e0ab053d882bc14e08f,0xe5c0e060db00d810d520d230ccd0c770c480c190bea0bbb0b8c0b5d0b2e0aff0ad00aa10a720a430a1409e409b409850955092608f708c7089808680839080a07db07ac077d074e071f06f006c10692063c05e60590053a04e4048e043803e203b303840355032602f702c80299026a023b020c01b60160010a00b4005e002f0000)) else (if page < 7 then (0x10107883841830107c83841830107c83c41830107e83c41830107f83841830107f83c41830107f83e41830107f83f41830007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4041fe0fb06fc041fe0fb07bc001fa0fa07a03b017807c8003f41e80ec06e02f00f9fe0fb06d82effc1f60eb05dff83ec1d60dbff07e83ec177fe0fd07d836ffc1fa0fb075c001f20f607a03a0170078ff07b835c16ffe0f707382dffc1ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839ff41f20f505ac001e20ee07603a01a0070f107703b01d00d005801c2000f107703b01a00b00387f83bc1ce0afff07783ac15fe20ef073833fc41de0eb067f883b419a0adfd07683ac19be20ed07582b7c41da0eb066fe83c41da0ebf807483981c80c805401a3c41d20c9054fc83c41d20a9f1074839c153e20e90738327e41e20e9073fb03b81d00e706302980cd0007083781b80d80680182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1fe0df06b833f7c1b60cf04fff837c1b60cfff070837c13ffe0e106f833f841be0db067fe03741b40d406602700b9fa0e106e8337841ba0db04efe83841ba0db,0xe950e650e350e050dd50da50d750d450d150cbe0c670c100bb90b630b330b030aac0a550a2609f709c80999096a093b08e408b508860857082807f907ca079b074406ee069706680639060a05db05ac057d054e051f04f0049a046b043c040d03de03af0359030202ab025401fd01ce019f01700141011200e3008d005e002f0000) else (if page < 8 then (0x4982400ca010e004982400c00109304801540219c09304801380217409304800e80216c09304800d80216809304800d00216809001a004c0215c09304800b80215809304800b00215009304800a00212609001180427012609000e00426012609000c00424c0e6005f004981c000bca093002e7024c09c005ac04980b000b5009301400167012601c002da024010a0340085a0240068010002c98240020005e307039e0cee7813b8e0c6e3811b820c0e0810202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f481a7840c3be05fdd02eec8167440a39a04dbf01fdb80dec40635e02fab015d480a69c04f4a025a1010cf807e7403b3601b9900cc7803e3401b12009,0x847081807dc07ad0771073506f906bd06810645060905cd059e05620526050404d504b304840455042603f703bb037f0350033a0324030e02f802e202cc02b602a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x33815009302700a2e815009301d00a2d815009301b00a2d015009301a00a2b815009301700a2b015009301600a3c0126070011f2824c04726055011e7024c09c023ba04980e80476c09301b008eb812602e011d6024c058023a804980a0047f809c04981f0039f009c04981e0039380930398073c013809303800739413809300e4e024c0ca01ce004e024c0c001c9c04981540399c09c04981380396809c04980d00395809c04980b00395009c04980a0039380930118073e013009303c0063c013009303800639413009300c4c024c0ca018e004c024c0c00189804981540319c09804981380316809804980d00315009804980a00313009301180627013009300e0063f816809003f00d0021f80b404801f0068010f805a02400f00340087982d01200340085a02400e60340087802d012007001a00439416809001a0042d012006501a00438016809003000d0021aa0b404800d00216809002a80d00216c0b404800d8068010b4057024006802e0085a02b01200340160042d015009001a00a0021680a304800d00216809001a008c0216809e04800d003c010b404e024006801c0085a026012003400c0043f012609003e0043e012609003c00424c12007300878024c12007000872824c120010,0xe7e0e420e060dca0d8e0d520d160ce70cc50ca30c740c450c160be70bb80b890b4d0b110ae20aa60a770a480a0c09dd09a10965092908ed08be08820846081707e807ac077d0741070506c9069a065e061505cc05830547050b04c20486044a040103c50389034002f702ae0265022901ed01a4015b011200d6009a006b002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x7e038012607c0307c038012607803070024c0e6060f0070024c0e0060e5070024c0c1c00930328183e012607802af8024c0e0055e504981578012606002ae7024c0e604ef0067024c0e004ee5067024c09d9c093032813b381260550277c02e812607801d5d024c0e603af005d024c0e003ae505d024c0757409303280eae812605501d6702e812604e01d7e02d812607c01b5b024c0e6036f005b024c0e0036e505b024c06d6c09303280db8016c09303000dad812605501b5d02d812603a01b7c02d012607801a7802d012607001a7282d0126034e005a024c0c0034fc057024c0f802ef8057024c0f002eae04981cc05dca0ae04980bab81260650177002b812606001757024c0aa02eba057024c07402eb6057024c06c02eb4057024c06802efc056024c0f802cf8056024c0f002cac04981cc059e00ac04981c0059ca0ac04980b2b01260650167002b012606001656024c0aa02cce056024c09c02cba056024c07402cb6056024c06c02cb4056024c06802cae056024c05c02cf8054024c0f0028a804981cc051e00a804981c0051ca0a804980a2a01260650147002a012606001454024c0aa028,0xd530d170cdb0cac0c700c410c120be30bb40b920b630b340af80ac90a9a0a6b0a2f0a0009c409950966093708fb08bf08900854082507f607ba078b074f071306d706a8066c063005f405c505960567052b04fc04c004840448040c03d003a103650336030702cb029c0260022401e801ac01700134010500c9009a006b002f0000) else (0x17e0bc622dbf05e5bec5e38b015802cbd05d5bcc5d1114de62e9de42e788a6f21746f1173e2805400a2ea16fc447748b7a223ba05bb111dd02dedce2dc888ee716ee22051008adf16aede16a6dd169edc1696d5165ed4164c43b6a0b2b698b2221db4c593b4859187013801cb2c58110cd942bf8866ca1606c915f4433648aff640afb0c0260031600ad6213b0056dafc569109d7e2b5c2409200956c2ab8846b515544235a8aaf5a0aa6211840120010aac541105d5429f882eaa15060a045002aa014ac40f4f8a5703021800d4a840b020210009e00ce05601c009c02cf804981e00e7f00f004981e00e1e009303981c3f01ca09303e7c0394126078e504981cfc01ca09303878024c0e0065,0x86508400828081007ec07d407af07970772075a0742071e06f906d406af06970672065a0636061e060605ee05d605be05990581055c0544052c050804e304be04a6048104690451042d040803f003cb03b3038f036a0345032d030802e402bf029a0282025e0239022101fd01e501c101780149010d00de00af0080005e002f0000)) else (if page < 12 then (0x1b60d86257db06c59581ac056d906b312aec63588957631acf621abc4ab2a03500a9ac8d3a24fd6469fd6069b127eb034eeae34dc9c0ce02769e34489374f1a2f4e1a1c49ba70d13a68d0a24dd3468793019804cd14675124e8a33be8833989274419d74319c4493a18ce7a10ce3240320091980c9b978c97970c93968c8f930c6e23bc98639c9463511de4a31be4831ae46319c740ba01d638312e3631088df1b188f1a187c46f8d0c438c8c3f1b02d806d890c1e235c48611c4460d11ae22307e20306e1e305c680b401a6102fee0e2fc88bf0717ef0617dc45f830bf3828bef1702b805d7f0bd37e8bca22dbf45e7,0x77d07580740071c06f706d206ba06950671064c0634060f05f705df05bb0596057e05590541051c050404e004bb04a3047e046604410429041103ed03d503bd03a5038d03680350032b031302fb02e302bf02a70282026a0245022d021501f101cc01b4018f0177015f01470123010b00e600ce00a9009100790055003d00180000) else (0xcd026d100c805402601200099400b940ab9409b5409b94093540935808e7011ca023ac03600bac01a00bd80340171c04e0078e017003c7004801ee009003e8016400b2601387003c600b8c00f60078c00be48eff3e03f00f9df8ed73c03e00f1da8eaa2739c81e4072eac741138f563a1f543a0ce00f003874239689afa11cbfa01cac4d7d00e5b3503a80d5cb8e32267e58717133f2c38cf2a38bccc0e603371838189978b1c0e640720193821bbc4c3c10de3c08dda261e046ef9801c0060de06db12def036eeee36c896f771b6f761b665a06d016b6e1b1c4afb70d93b68d8a257db46c7,0x72c071706cd06b906a50691067d066906550642062f061c05fc05dc05bd059c057b055a053b052a0519050404ef04dc04c904b804a5048d04690451042d040803e403bf03a7038f036b0346032e030902f102cd02a80283026b0253022f020a01f201ce01a90191016c01540130010b00f300ce00b6009e007a0055003d00180000))) else (if page < 15 then (if page < 14 then (0xe90648227a41b20c9d106482272418e089d9064831f441920c7e606b03381900c70437203501980c8042728337941939a0c9a5051d9824e6c1272e09395049e582ac1174e097043d3823c10f4e089043d1824e4c117260878b043c98217b81cf781ac0579c08e027ee067023ef033811f4819c08f9404bb40cba40cbd606be7033d880e406a0330190045cc047cc0d79c047ac0cf94047cc0cbac0cb9c0cb7c0b601bae04700bdf02b811fa81576c0b75203901680ac0540097302ddb02bf302ad702aed02680376814409ba409200992047004e9024811ec812408f44092047a301980ac04e024011c00dca065,0x76c074a0728070606e406c206a00657061b060605f105dc05c705b2059d058805730551052f050d04eb04d604c104ac04970482046e044d042c040b03ea03c903b503a1038d037803630319030502f102dd02c902b502a1028d0279025802370216020201ed01a3018f017b016701530132011100f000cf00ae008d006c00150000) else (0x1a70ce60e5be03f010007d03d01c40b604d01e4b425612707000e406402a0088024004b803c010007d03881b80a0041016f2d07903a80fe07d03df16338895c1c80d4930490071028813f820e106f03601a00b10305c01e008003e81c40dc06802781365a12b01fc0be04fe80717075039bc989ffbf89f7b589e7ab89ce8812408a043021204022009002800c004d8467106a69a33881974d19c40abb60ce22550e3835a4e124071c00f7807c02000f207602a80e2c415203f81ec0cc06402b0150044012e7071b3b19873a197f39197738196fac1960abfb07582afec1d60cbed07582afb41d60cbfb07683afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0c7f7074839f9414bea0e5ed072f48397c81d40e6072028bac1cfd60e5e7072fd836c137f60db065fd83741b7ee0d704bfb835c18fee0d906bf903681ac0d404979824f6c127ae093db06bea824fb41ba0cdd10668237741a20cd,0xad50ab00a3f09c0094f090308c40886082f07be0780074e0736071e070606ee06b206680643061e05f905ba0589053204b4049e0486046e0456043e041c03fa03d803b6039403720350032e030c02ea02c802a60291027c026702520216020101ec01d701b501930171014f012d010b00cf00ba00a50090007b0066004400220000)) else (if page < 16 then (0x10007f83b81c80de06b82f81760a29a84cc07f037813e200f005402400820200088017681ac0cf050017803e005ff07203841b80d406783041400849702b80dc06b02080f805e02d0077203681ac0cf05002400bc01f002f8016dc83681ac05a02b0016000ff07e83ac1bc0cf05f4001fe0eb06f036c19e0be8003c41dc0e806802c2000f1075834017c0b0057823805dbc09e00fae04001b808203e01e00dc06002f01500a4041ec0be05c02dc164096f2077839019e0af0517203841a80d10678213901a80d106782441091703b817c0b0053023805d0007203841ae0d406782801320848003901c20de06e035019e0a004277037817c0b0057828814009f047021005c01e8003841bc0d80680282000e106f036c1a00cd05001827007703b01d00c105782040fe041db26af07903981b40d606a016808e005e0626707903681ac0d40390017ac19e0cb064028810c084da06b02d806c005cd06082c413a09a04a01040393f05f81fc07603701780b603e01dd1027c13a09b0430213681ac0ba01d00179c19e0be05802bc11c0870176f835c13fdc0e706082f815e0a904700bbb81d60c105f02bc1520a2049023810802ee006d03580c0005e706382f81600af04700bac008003081780b005001058010006102f01700a0020aa4084d34671002d5400500180099c0ae047e0a0e488024009e03001000440180088801400600200088038019e00e503840017808203e01e00e006002000f806801d0007f83f41ca0c105dcfc0fa07703841bc0c105f01fa000f907283601712e05701c80dc06401f00ec06e030017808802400e0026c4072f1c0ce04f9684ac073e3815c09f7381cbca0e072c18e0c102381065a12b024e0a103013c05e00f,0x13cd135c131e12ba126411f411831113110210b6105f10080fbe0f4d0f2c0e950e4c0e030dba0d710d190ca80c370ba00b560af20a800a00099a0944090808a5083307ea07ae074b072906c6063c060005aa055304fc04e404bf048d046c045403f00399037702ed02a3023e0201014f0137011400f000cd00b5009f0062003e0000) else (if page < 17 then (0xddc67112b8924127f80ce04981f3f01820b1057024c12007c020fe02e01500a004982400f803e018008003e00e8601700a8050025812809004302100317c0b805b82981272e05b02b815009304801b80ca03e018007e3805b026810407801d0088030017c80ce06482e812605b01d64805d024c0751c076034019a0ca056027012609001e008003a01a0066782f814009300f6c513509982fc0cf04982000fe06e02780f80760379702b8126072037019007c03b01b80c005e00e0026c504981ce660e3832409f33093849004e9381ce04ef804001e40ec07103701600920380185f81fc08003f81b80ae04f01f00de5c0ae03700f806002f011d7024c0fe071037f382f812604e01b57c049f050796c406a00176202b812602ee3813c0933c09300f4001fe0fd07c83b81c80de06782f81270007f83f41f20e4070834019e0c1050024e1c05e028012602d00880364c124014409e0119984901c7067ef036285f812608003f81e80dc04f01f4982480b8033c100071037019c06002d9c02000ee076034016007092038e0cf033c9824806781c40a3558a5622e09702b812606e02780f8060026fe06f033ec7072024f3813c09300f5000fe07102080f8078038014808362164413809300e47013805c02080ec04001f00e8033f812607efe05c024c0fd3509980e206f027eee362824e6a13301bc09e02fddc6c3049817c09e01fddc671133095438e0cf049db01d80bc03e01c00dc04c01f00d005801dc7073833eb80ec06e02b813c07c03801b80c005e026003f1633889941c8093e706782f81600af043f883901a80d106782125806c01e00c005a024005d602280d804a01e00c005a02a00d003801800bae04501b809403e01800bc05401a00700300178209e04e02040bc05c020808003e01d00d0038019fe0f2077839019e0a2,0x14ec14ad147e141b1384130512c9123e11cd11771145109310570fb00f0b0ee60eb50e840e600de30d720d1b0cdf0ca30c8b0c730c4e0c1c0bf90bd70b590ace0a760a380a070987090808b0087f084107b40793076e073f06ce068f061e05fc05cd058f056a052c04e0048703fd03da0343030402bb0272021b018400ed00490000) else (0x2f188b425c0e406a02b81580a804981b80a803e01b80c005e02c00fdc01e007103701940a00309702f81780b805702a012606e01f00c005e02d00771c19e09303501980c804c024008b81899c12607203501980c804c024008a5e0c1058824c122041017cd426612609202e00f006782000e206e02800c005b0c04a01700a8050024c0e204901c00c0052026b9c52b049e4805f02f012602f01680aef81700b705702a0127820b104982440e00419402a009204101b80c005e0290124cc2480e3813fc017c0bc05c02b81580a8050024c08203000f6c6358895c1273603980f80700370136ae067024c09d8801780b804980b4052025bc80a804980a2500a8034010406e0300148098049bb8d5e09399c1c80ac04980b39782f81700ae054024c06dca0ce049cb817c0bc05c02b812606e01f00d806002f016803a6712b83c01260709702f81780ae054024c0dc03e01b80c005e02d00770307903a81c8023,0xaf60a1b09c4091f08ae082e07d7073106980673061a05d10588051704e6044f041d03d303a10348031602a50280024201e901c7012200e4003f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1117 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5028 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000001000100000000051000008000000004000001000004081900080000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5029 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5029 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5029 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5029 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5029 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5029 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5029 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5029 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5029 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5029 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5029 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5029 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5029 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5029 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5029 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5029 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5029 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 29, refAt (1088+i.val)<5029 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1117) : refAt i<5029 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5029, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1117) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5029, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1117
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18983a780626079a018980c4806be035e01c783918071e0c4a01c780ca8071e00ee01c780ce8071e112201c780d58071e039e01c7825d8071e107201c7810a8071e044201c784108071e096201c7818581fb2035f02c900d7c0b34035f029300d7c02ac035f029d00d7c11dc035f029900d7c123c035f018900d7c1b3c035f04b500d7c1c1c035f04b300d7c187c035f084b00d7c2074035f061700d7c188c035f070f00d7c12dc035f064100d7c1d8c035f063d00d7c18d4035f062d00d7c12bc035f05f100d7c20b4035f05f700d7c17a4035f05dd00d7c161c035f085100d7c14ec035f054900d7c1554035f06d700d7c119c035f055d00d7c1584035f056d00d7c15ec035f058d00d7c1664035f05a700d7c16d4035f05c100d7c1d24035f05d100d7c172c035f05d900d7c17ac035f085f00d7c227c035f074f00d7c0f34035f07db00d7c18a4035f063700d7c228c035f081f00d7c177c035f077300d7c0e6c035f02d300d7c0b0c035f02a100d7c2274035f08a500d7c12ac035f010300d7c0b54035f062f00d7c069c035f01af00e3c2084038f027900e3c12a4038f00ef00e3c0254038f00a300e3c0744038f01c70256c22b4095b019b0256c0884095b04b90256c0864095b04b10256c210c09750267836b8099e0da6026781c98099a095306e70254c1b94095302b10256409e60dae0279836a809e6072e027880d7c12d4035f04b300d7c187c035f084b00d7c2074035f061700d7c188c035f070f00d7c12dc035f064100d7c1d8c035f063d00d7c18d4035f062d00d7c1c1c035f04af00d7c17c4035f082d00d7c17dc035f05e900d7c1774035f058700d7c2144035f053b00d7c1524035f055500d7c1b5c035f046700d7c1574035f056100d7c15b4035f057b00d7c1634035f059900d7c169c035f05b500d7c1704035f074900d7c1744035f05cb00d7c1764035f05eb00d7c217c035f089f00d7c1d3c035f03cd00d7c18a4035f063700d7c207c035f05df00d7c1dcc035f084f00d7c186c035f06e700d7c1b94035f021500d7c0714035f020b00d7c20ec035f086700d7c0eec035f02af025640676038e019d80e78021a031306e700c4c1b840313039100c4c01b4031302a50254402ae114600ab81cd802ae05a600ab8161802ae059200ab8166802ae054200ab8149802ae053a00ab814c802ae113a00ab8387802ae020e00ab8457802ae117200ab80d9802ae036e00ab80d7802ae079600ab83a7802ae09d600ab8409802ae0c4a00ab8055806260e42018983c8806260a0a0189831780626103a01898320806260c2e018983b1806260c420189831e806260c6e062a8055c228c0157039b0055c0b0c015702c90055c0b34015702930055c0a74015702990055c0b4c015702a10055c2274015701070055c22bc015708b90055c06cc015701b70055c0f2c0157074f0055c06bc015704eb0055c204c015706250055c0f1c015703c90055c0b6c015708550055c2084015703b10055c22940157070f0055c1c1c015706e50055c1b84015706d70055c1b4c015706cf0055c20b4015707db0055c1c94015706f10055c2234015707c70055c0624015700d50055c19cc015706790055c1af4015706bf0055c1b04015704850055c132c015705c70055c17c40157006f0055c0364015705f70055c021c015705e90055c02ac033b05dd00cec1744033b074900cec1704033b08a700cec028c033b00f700cec1f0c08ad00d5836780356078e00d581e48035605b600d58383803560de200d5833f80356102600d58312803560e1e00d5830f803560c4600d58316803560c6a00d58445803560c7a00d583b1803560c8200d5835a80356091600d584598035600de00d5806c80356033a00d5834580356113200d5806a8020a031303cb00c4c1d3c031303c700c4c0f24031302db00c4c041c031308a500c4c1c2c0313070700c4c1b3c0313061700c4c20740313088f00c4c2134031305e700c4c144c031305d900c4c1454031305cb00c4c22a40313074900c4c15b4031305c100c4c15ec031305b500c4c229c0313058900c4c169c0313059700c4c1664031305a500c4c16a40313058b00c4c16cc031305a300c4c15f4031305bf00c4c224c0313074700c4c22540313006f00c4c1724031305cd00c4c1d64031300b500c4c176c031305c700c4c17c40313038500c4c20cc0313068700c4c22840313075700c4c0bcc03130189045dc182c117703a9045dc0c2c11770619045dc185411770063045dc0884030904eb8387813ae111204eb844b813ae09d608bb8272822ee111e08bb8320822ee0c3e08bb830b822ee0ec608bb8311822ee0c7a08bb8314822ee0c6a08bb831b822ee0c5a08bb8317822ee0e460624845cc229411730707045cc1b5c117306d5045cc1b4c117306cf045cc195c11730857045cc1574117308b9045dc22d4117707f1045dc008c1177001b045dc007c11770513045dc0f2c1177051d045dc145c1177075f045dc14541177074f045dc146c1177018b045dc148c11770529045dc14c41177053d045dc152c11770557045dc15941177056f045dc15f41177058b045dc1664117705a7045dc16d4117705c1045dc1d24117705cb045dc1764117700b3045dc20b411770835045dc1794117704e3045dc17ac117705f702f8420d6105a083581e4820d6078e08358385820d60e0e0835816d820d6106a08bb82f8822ee0ce208bb8349822ee0b8e08bb82fd822ee0ba208bb844d822ee0bd205dc8059c1b9c016706e50059c121c016704cd0059c01bc016700b3045dc0e5c1177008f045dc0ac409b5083582e5820d60bb2083582f3820d60be608358431820d6078e083581e4820d605b608358409820d60e1e0835836b820d6105a08358392820d60bee0835835d820d60bd2083582ee820d60ba20835841a822ee0b8e08bb833981ada11730851045cc14ec11730549045cc1554117306d7045cc215c1173055d045cc15841173056d045cc1c1c11730499045cc127c11730579045cc22e40925) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x84b001cc207400730617001cc188c0073070f001cc12dc00730641001cc1d8c0073063d001cc18d40073062d001cc172c007305d9001cc17ac0073085f001cc0fbc0073089f001cc1d3c007303cd001cc21a400730019001cc01840073038d001cc173c0073074b001cc170c007305b7001cc16ac0073059b001cc16440073057d001cc15bc00730565001cc155c0073054b001cc14fc007303cf001cc177c0073083f001cc1b8c007306e1001cc1b4c007306cf001cc0e6c00730395001cc21dc007308a5001cc0e1c00730005001cc038c007304ab001cc00a400730103001cc00cc0073003d001cc016400730053001cc00e402f303a900bcc05e4031303a500c4c12c4031307dd03b8402ae10a200ab829d802ae0a9200ab82aa802ae0e1e00ab8383802ae0dae00ab8166802ae059200ab8161802ae05aa00ab81cd802ae054200ab8149802ae053a00ab814c802ae114600ab8452802ae01560189825b80626095e0189825a80626109601898259806260b0e0189823b8062609560189823380626091e01898320806260be20189841680626103a0189830f8062601b2018982ae806260ec6018982fb806260c2e018982b0806260c7a018982f4806260c46018982b6806260c6a018982ee806260c52018982bd806260c5a0189831b806260b1a018982cc806260b4e018982da806260b82018983a4806260b96018982e8806260bb2018982ef806260bd60189842f806260ee60189840f80626113e) (ReplayFast.packedGroup 2 0x730707001cc12bc007305f1001cc12d40073082d001cc17dc007305e9001cc177400730587001cc21440073053b001cc152400730555001cc1b5c00730467001cc157400730561001cc15b40073057b001cc163400730599001cc169c007305b5001cc170400730749001cc1744007304b3001cc187c0073))))
def a0 : List (Nat × Nat) := [(28,0x17c0b805882b8140093048010405c029), (85,0xc1058824c122041), (89,0x12e07282f81780b605702a012606e01f00c005e02d), (106,0x7030e3839019e0be05c02b815009303881a80cc06402080f806002f), (206,0x7802a00e206e03601a00a003801800a404c024), (307,0xb605702a014e093), (316,0xea05702b0156093), (629,0xce04981a80cc04e), (1050,0x19cc38e162072033c126022), (1116,0x12e05f02f01700ae05602a012606e01f00c005e01f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1798373805e60dca01798058805e6072e017980d7805e602f201b9824e806e6011e01b9815881362035f00af00d7c0e4c035f087500d7c221c092500738169801ce058600738434801ce007200738011801ce020e00738428801ce0a76007382a4801ce0aaa0073836b801ce059a00738164801ce07360073805b801ce0396007380a6801ce0766007380db801ce10ae00738058801ce015e0073845b801ce0aba007381c9801ce0ac20073843a801ce0ada007382bd801ce0b12007382cb801ce00e601af804c806be052e01af80bc806be110e049280bcc02bc02f300b100bcc215c02f3007b00bcc01e402f3017900d7c023c035f03db00d7c128c10c9017981cb805e60e1a01798385805e60dce01798372805e60cae01798158805e60f7a0179826f805e6092a017983fa805e601220179835b805e60316075e804cc02c401330397004cc1b9c013306e5004cc0f640133048b004cc11ec01330865004cc0ac408f9007381c9801ce10ea007381cb801ce0dce00738372801ce072a007380398026600de009982d1802660b52009982da802660b82009983a4802660b96009982ec802660bce00998447802660c2e0099806980266038e00998312802660e46009983178026601320179815881312029b00b700a6c0164029b02d300a6c0b0c029b086900a6c00e4029b002300a6c041c029b038d00a6c195c029b02cd00a6c0e6c029b017900a6c0a6c029b029700a6c142c029b050100a6c0f84029b047300a6c2294029b048900a6c133c029b006f00a6c02bc029b00b500a6c0534035f01b900d7c06ec035f005300d7c0154035f06b700d7c00d4035f066900d7c062c0ebd0179805b805e600b201798169805e6058601798434805e6007201798011805e6020e017981c6805e60cae01798166805e60592017981cd805e602f201af8232806be07b601af824e806be094601af8250806be053e01af8452806be117201af823a806be092601af80a6806be037201af80dd806be00de01af8029806be00aa01af835b806be016a01af801a806be031601af833481d7a02f300b700bcc016402f302d300bcc0b0c02f3086900bcc00e402f3002300bcc041c02f3038d00bcc1c3c02f3070d00bcc1c2c02f306cf00bcc0b3402f302c900bcc0e6c02f3017900d7c0a7c035f08a500d7c22d4035f014d00d7c1fe4035f005300d7c144c035f051500d7c22a4035f056d00d7c15ec035f058900d7c165c035f018900d7c1704035f074900d7c172c035f05d900d7c179c035f088f00d7c185c035f01af0149c034c052704850149c122c0527061f0149c1904052706230149c1d8c0527062d0149c18f40c6900d384528034e01a60293804580a4e0e1e029380e880a4e0c3e0293831180a4e0c5a0293831a80a4e11160293831e80a4e01b20293803780a4e0ec60293844c8190203a306bd00e8c1b0403a304cb00e8c01bc112101af8083806be004601af805b806be0d9e01af8289806be0a2a01af8454806be0ada01af82bd806be0b1201af82cb806be031201af82e0806be0e9201af82e5806be0bb201af82f3806be111e01af830b806be037601af80dc806be01a601af8387806be0dce01af8372806be0cae01af840d806be0c4a01af8391806be04f201af8440806be035e01d180e38074601b201d1801a8074600de01d1844c80746016a01d1804880746011e01d183af80746056201d180c58074609b206b680e3c1c3c038f04cb00e3c1344038f061f00e3c1904038f062300e3c1d8c038f062900e3c18f40c6d01af8387806be090a01af8245806be0c3e01af8320806be0c4601af83b1806be0c5201af831e818da031305b500c4c229c031305a700c4c16a4031300b500c4c1664031305a300c4c01bc0313058b00c4c15f4112501798428805e60a76017982a4805e60aaa01798387805e60dae0179831c805e60a1601798280805e608e601798320805e60c3e017982ae805e60ec6017982b0805e60c7e017982b6805e60c62017982bd805e60c52017982c4805e60c46017982cb805e60c2e017982d2805e6111e017982d9805e60bce017982df805e60bb2017983a3805e60b9601798407805e60e9201798313805e60c56017982e0805e60c660179840d805e6114e00b0801cc02ac00730851001cc14ec00730549001cc15540073070f001cc1c1c007306d7001cc0b34007302c9001cc0b0c007302d5001cc0b4c0073039b001cc12dc007304af001cc12d40073084b001cc12cc00730587001cc0fbc00730467001cc1904007305f1001cc20b40073081d001cc187c0073055d001cc1d8c007305f7001cc185c00730561001cc18f4007305e9001cc188c0073056d001cc18d4007305dd001cc18a40073057b001cc18b4007305cf001cc18c40073058d001cc1d2c0073063f001cc1664007305c3001cc169c007305b7001cc16d4007305ab001cc17040073059b001cc1d2400730591001cc172c007305d1001cc15f4007305d9001cc177c0073056f001cc15c4007305eb001cc15940073085f001cc155c0073089f001cc20fc0073054d001cc1d3c007303cd001cc21a400730061001cc00640073003900bcc15ac02f3029700bcc123c02f3084100bcc1e7c02f301cb00bcc05e40313029f031c405e6096a01798259805e60c3e01798425805e6103a0179830b805e60c4601798387805e6096e01798320805e60ec60179831e805e60c6a01798316805e60e0e01798257805e60be201798416805e60bee017982f4805e60bba017982c3805e610a20179829d805e60a92017982aa805e60dae01798233805e60aba017982b0805e60ada017982bd805e60b1a017982cc805e60b4e017982da805e60b82017983a4805e60ba2017982e5805e60bb2017982f5805e610be0179844f805e60e9e017981e6805e60bbe01798314805e60c6e017981d9805e6103e01798456805e604420179810e805e6043201798258805e609720179825d805e6007a0179810a8208a007b070f001ec1b5c007b0801001ec0c2c1089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x51300d7c1454035f08a900d7c15b4035f082d00d7c00e4035f02d300d7c0b0c035f086900d7c041c035f070f00d7c213c035f070700d7c0b34035f02c900d7c0b54035f039b00d7c05e4035f01d300d7c06bc0377049900ddc15e4037704a100ddc17c40377057f00ddc17dc0377058b00ddc17a40377059900ddc1774037705a700ddc16d4037705c100ddc1d24037705cb00ddc1744037705d900ddc177c037705e700ddc223c0377061d00ddc06e40377021500ddc08840377021d00ddc08640377082100ddc1854037704a500ddc129c037707dd0421406e6038601b980e2806e60d1a01b98348806e60b8e01b983758175a035f038300d7c20b4035f085100d7c14ec035f070f00d7c213c035f070700d7c1b94035f06e100d7c1b5c035f06cf00d7c0b34035f02c900d7c0b4c035f039b00d7c2104035f001500d7c0044035f054d00d7c0934035f055700d7c115c035f082700d7c1124035f045300d7c116c035f045d00d7c187c035f081d00d7c1574035f05f100d7c1904035f061700d7c1874035f056500d7c17dc035f076300d7c188c035f056f00d7c17a4035f063d00d7c18a4035f057d00d7c1774035f063500d7c18c4035f063700d7c162c035f062d00d7c18ec035f059900d7c190c035f05a700d7c191c035f05b500d7c1d9c035f05c100d7c1d24035f05cb00d7c1744035f05df00d7c22b4035f05d700d7c0854035f022100d7c0864035f082100d7c1854035f064900d7c0c140fed) (ReplayFast.packedGroup 0 0x35f029700d7c0a7c035f06cf00d7c196c035f))))
def a1 : List (Nat × Nat) := [(28,0x1820b1057024c08202e), (30,0x10007f83f41f20e4070833c17c093), (57,0x4441c80cf06082c415c093028013c082020), (76,0x25c0be05e02d815c0a804981b80c803e01800bc05000e), (105,0xe06267088839017c0b805702a012604101f00c005e029), (166,0x4441c80cf06082c415c093038013c082020), (188,0x12e05f02f01700ae056024c0dc04101f00c005e00e), (196,0xc9061f09702f81780b605702a012603e01800bc05a00e), (215,0x1c80cf06082c415c0a904981b80a0041008803801a009), (220,0x93049017007802000e206e02800c001a009), (232,0x12805b02a012606502080c005e029)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c100e8c16d403a305a700e8c166403a3058b00e8c15f403a3057f00e8c15bc03a3056500e8c155c03a3054d00e8c210403a3057900e8c0a5c03a308a500e8c07440909017b8338805ee0cf2017b834a805ee08de08b0807cc0f2c01f3074f007cc204c01f3039b007cc00e401f302d3007cc0b0c01f30869007cc041c01f303c7007cc02ec01f301bb007cc189401f301f7007cc1c3c01f3084f007cc223c01f3061d007cc185c01f300ab007cc1b4c01f306d5007cc0e3401f30239007cc1b3c01f30707007cc0f2401f302db007cc1bc401f306d7007cc1c9401f302e3007cc186c01f30851007cc14ec01f3070d007cc1c2c01f306e5007cc1b8401f302cd007cc0b2401f302d5007cc0ea401f306a1007cc17ec01f300d5007cc0ec401f302f3007cc1f7401f3080b007cc1c0c01f30701007cc185401f30885007cc093c01f30175007cc05ec01f30221007cc182401f30821007cc184c01f307ed007cc0dac01f30603007cc21ec01f303bb007cc17cc01f30827007cc05c401f300f900fac17c403eb069f00fa40356102600d581cd80356007200d5816980356058600d5843480356020e00d581e380356037600d58312803560dae00d58387803560e4a00d5835d80356015600d5816680356059200d580578035602f200d581c980356053600d5814b8035610ea00d584428035610e600d480ddc1b14037706c90057406be0d9e01af8383806be00e601af81e5806be0e9e01af81e3806be079201af816d806be0de201af833f806be0dae01af8387806be102601af8392806be0d7601af801c806be05a601af8161806be10d201af8083806be071a01af8055806be10a201af829d806be0a9201af82aa806be109e01af830d806be0e1a01af8385806be059a01af81cd806be00ae01af8029806be0d4a01af8350806be0c1201af83f7806be0bf601af8309806be0c0601af82f9806be0be201af8338806be0cf201af8237806be07f601af8459806be0d8a01af8364806be015e01af805b806be005601af8014806be037201af80d7806ee000e04808039c20b400e700390039c0b4c00e702c30039c21a400e701070039c0e3400e700ab0039c1c3c00e707070039c1b8c00e706e10039c1b5c00e706d30039c1b3c00e702cd0039c0e6c00e700230039c01cc0377040500ddc0fec0377052500ddc0ffc037703d100ddc0fa40377064100ddc17c40377061f00ddc144c0377055d00ddc1d8c037705f700ddc14540377063d00ddc17a40377063500ddc1774037705cf00ddc1d2c037705c300ddc16dc037705ab00ddc166c0377058f00ddc16040377057300ddc159c0377055900ddc153c0377054100ddc14d40377052d00ddc072c0377052b00ddc14c40377053d00ddc150c0377054b00ddc155c0377056500ddc15bc0377057d00ddc162c0377059100ddc1664037705a700ddc16d4037705c100ddc1d24037705cb00ddc1764037705e700ddc223c037705f300ddc185c0377062300ddc18a40377062d00ddc18dc0377081b00ddc06ec053308a5014cc0fac05330877014cc0fd405330033014cc01bc05330831014cc02ec05330293014cc017c00a50293838780a4e109e0293830d80a4e0e1a0293838580a4e02fa029380c080a4e0c12029382fd80a4e0c26060280ddc00e40377070f00ddc02ac0377007300ddc10140377064100ddc1d8c0377063d00ddc18d4037703ff00ddc187c037706d700ddc0fa40377055d00ddc1494037706cf00ddc0f440377051300ddc1454037701cb00ddc14ac0377053100ddc14f40377054b00ddc155c0377056500ddc15bc0377057d00ddc162c0377059900ddc169c037705b500ddc17040377074900ddc172c037705d900ddc179c0377088f00ddc185c0377062300ddc18b40377062900ddc18dc0377081b00ddc0b4c037702c300ddc21a40377002300ddc041c037702cd00ddc0b240377039b00ddc0a7c0377029700ddc0fb40377017900ddc074c037501cb828c8072e0daa01cb83698072e0a3e01cb82908072e0a3601cb828e8072e0c9e051680ddc02ac0377040300ddc20b40377070700ddc0fec037705f100ddc17dc037705e900ddc17740377070f00ddc10140377064100ddc1d8c0377063d00ddc18d4037703ff00ddc187c0377084f00ddc1b3c037702cd00ddc0b54037702d300ddc0e6c037705cb00ddc1744037705d900ddc177c037705e700ddc223c0377061700ddc18740377062300ddc18a40377062d00ddc18dc037708ad00ddc08540377022100ddc08740377021900ddc20840377061500ddc101c0377087b00ddc1f74108501b981c6806e60cce01b98332806e6016a01b9805d8015a013306e3004cc1b840133024101f2401ce05a600738161801ce10d20073801c801ce004600738416801ce020e00738055801ce0e1e00738427801ce0e0e00738367801ce059a00738164801ce05aa007381cd801ce00c20073803980266005600998014802660cb6009981c18026603760099845280266038e009980048026600220099800980266000e00998242802660902009984498026608ea009982f8802660afa0099814d802660bee009982c5802660912009982f4802660b32009980db802660bba009982d380266013201b982da806e603a601b982e0806e60e9201b982e5806e60ba201b982ec806e60bbe01b982f3806e6037201cb84478072e042a01cb81108072e043a01cb810c8072e0c3a01cb84108072e0c2a01cb82468072e10f601cb83ee8210a000f03810003c1b8c000f06e10003c195c000f000700e5c000c0397000500e5c09040397043d00e5c11040397043500e5c19f40397012903af4071e070201c783728071e0dc601c783708071e049a01c782258071e000a01c78120810ca037700ab00ddc0b4c037702c300ddc21a40377003900ddc008c0377039b00ddc01840377007300ddc00ac0377038300ddc00a4037706e500ddc1b84037702c900ddc0a7c0377029700ddc06bc037701b700ddc12840377001100ddc093408b5) (ReplayFast.packedGroup 3 0x88f007cc185c01f306cf007cc1c1c01f30073007cc0f2c01f3074f007cc0f1c01f303c9007cc0b6c01f306f1007cc19fc01f306d7007cc1c3c01f30813007cc1c9401f306bb007cc20b401f30039007cc0b4c01f302c3007cc21a401f30107007cc02ac01f30851007cc14ec01f3070d007cc1c2c01f302cd007cc0b2401f3039b007cc016401f3008d007cc02ec01f301bb007cc189401f300f900e8c1fe403a3051300e8c145403a308a900e8c15b403a3017b00e8c17c403a305f300e8c218c03a3064100e8c1d8c03a3063d00e8c18d403a3062d00e8c188c03a3061f00e8c19cc03a306ad00e8c0ffc03a305c700e8c157403a3002b00e8c17dc03a305e900e8c177403a305d100e8c1d2403a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13781e3804de07920137816d804de0de20137836b804de0e1e01378409804de0e4a01378171804de071a0137832b804de0ce60137833c804de0cf601378353804de0d5601378356804de0d060137809b8058602c201d183af807460d3601d180238074600aa01d181d48074602fe01d180ba80746104201d1830a80746100201d183ee80bca01f3) (ReplayFast.packedGroup 0 0x1378367804de0e0e013781e5804de0e9e))))
def a2 : List (Nat × Nat) := [(3,0xb8050024c0980290088028012004), (57,0xe406783041620ae049814009e041), (76,0x2e01400930480220030010), (106,0x70312b871c25c0e406783041620ae04981b808200e), (124,0x357847c1c80cf06082c415c093028010404000e), (155,0x98023c0e406782e012608e032815809c03e010007c01c006), (189,0x1c0c4ce09303501980aa04c), (215,0x6af08f039019e0c105882b8126050020808002c00e), (220,0x2b807c030017809804001f00b003801a00b), (221,0x9702b80ce04701f00c005e00e), (227,0xbc05c02a01400930460070022009), (229,0x1550a56093), (329,0x6c5049817c09e01f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38d007cc1b8c01f306e1007cc1b4c01f306cf007cc0b3401f302c9007cc0e6c01f30525007cc14ac01f30531007cc14f401f30543007cc152c01f30557007cc159401f3056f007cc15f401f3058b007cc166401f305a7007cc16b401f305b5007cc170401f30749007cc172c01f305d1007cc176401f305df007cc20cc01f305eb007cc100c01f30755007cc0a6c01f3029f007cc1d3c01f303ed007cc229401f30877007cc093c01f303cb007cc0fd401f3005f007cc052401f30147007cc220c01f300bb0029401ce0daa0073828e801ce0d9e00738289801ce0a2a00738416801ce0bea007382f6801ce0bc2007382e9801ce0e9a007382e2801ce0b76007382d7801ce0b3e007382c9801ce0b0a007382bb801ce0dae007382ae801ce0ad2007382ad801ce0aa60073800f801ce0bd2007382ee801ce0b9e007383a5801ce0b86007382db801ce01560073801c801ce05a600738161801ce10d200738015801ce003600738083801ce071a00738371801ce0dc200738369801ce0cae00738166801ce0592007381cd801ce0a2e007383af801ce0a36007380c5801ce0a4600738294801ce0a620073829e801ce0a96007382ab801ce0aca007382b7801ce0afa007382c5801ce0b32007382d3801ce0b6a007382e0801ce0e92007382e5801ce106a007383a7801ce0796007380a4801ce028e007382ef801ce0ba2007383b9801ce107e00738201801ce0a4a0073814d801ce053e00738296801ce02f2007382d6801ce0a6a0073805d801ce0a8a0073843b801ce049e0073802f8014a003f070b000fc1c1c003f05f7000fc226c003f05f1000fc1a4c0bf5001b83838006e0d9e001b832b8006e0fe2001b80118006e002e001b800d8007e003e007381e5801ce07f6007381ff801ce07d2007383af801ce0e9e00738094801ce078e007381e4801ce0d0a0073816d801ce0cfa007381d081bc2005702d30015c0b0c005708690015c00e4005700ab0015c1c3c005707070015c1b5c005706cf0015c195c005700730015c0f2c0057074f0015c0f1c005703c90015c204c005702db0015c1c94005706f10015c1aec0057067f0015c00ac01f307f1007cc005c01f3001b007cc007c01f30405007cc0fec01f303ff007cc0fa401f3075f007cc04a401f3018b007cc19f401f3012d035b400ae05a6002b8161800ae10d2002b8367800ae0e0e002b8039800ae0796002b83a7800ae078e002b81e4800ae05b6002b8378800ae026e002b833f800ae0dae002b8387800ae1026002b8392800ae0072002b8083800ae071a002b8055800ae10a2002b829d800ae0a92002b82aa800ae0e16002b836a800ae0da6002b8166800ae0592002b816a800ae0736002b807c800ae0bce002b82ec800ae0b96002b83a4800ae0b82002b82da800ae0b4e002b82cc800ae0b16002b82be800ae0ade002b80d7800ae005601f782ab807de0a9601f7829e807de0a7e01f78298807de0a5201f780fb80a660aba029982b080a660ada029982bd80a660afe029982c480a660b2e029982d280a660b52029982d980a660b7e029983a380a660b9a029983d480a66107a029982e380a660a260299834580a66025e0299809580a660a2a0299828b80a660bf6029980e580a660a360299829580a660a460299829280a660a3a0299801480a6600120299801f80a6600b20299805380a66016e0299802b80a6600aa029981d480a66049e0299814f80a66052e0299844280a660af2029980bc80a6601ee0299804880a6610aa0299805080a661042029980d580a660fda087a8127c1b8c049f06e10127c1b4c049f06cf0127c2294049f08770127c00cc0b4501f7836a807de0da601f78367807de0c9a01f78328807de0ca601f78289807de0a2e01f7828e807de0a2a01f782918146a0057057d0015c15bc005706d70015c0e6c0057055f0015c15940057056d0015c15740057057f0015c1934005706530015c19b40057066f0015c0fa4005700b50015c02dc0057002b00fbc00a403ef001100fbc001c03ef057900fbc0a5c08c501f582b1807d60ab201f58428807d60a7601f5836b807d60daa01f58369807d60d9e01f582a6807d60aa201f582ab807d60a7a01f582b2807d60a6201f582ae807d60a5201f58326807d60ca201f58329807d60a2601f5828b807d60a3a01f5828a807d60a46051a80d7c2144035f053b00d7c1b94035f06e100d7c1b5c035f07c300d7c1124035f01d100d7c1574035f054d00d7c15940aad01378055804de0dca01378370804de00c20137802e804de0f8603e6807cc1c3c01f30161007cc190401f30763007cc18f401f30635007cc213c01f3088f007cc187401f30617007cc02ac01f306d3007cc1b5401f302d3007cc0b0c01f30869007cc0e3401f30239007cc1b3c01f30707007cc01cc01f303cb007cc1d3c01f303c7007cc0f2401f302db007cc1bc401f30813007cc20b401f30039007cc041c01f30851007cc14ec01f30549007cc155401f3061b007cc1c3401f3070b007cc1b5c01f302cd007cc0e6c01f300f9009bc06bc026f0661009bc1a8c026f0517009bc17ec026f089b009bc17a4026f05dd009bc04dc03eb061f00fac188c03eb062d00fac20f403eb062500fac174403eb06b100fac06ec03eb074900fac157403eb00b700fac170403eb05b500fac169c03eb059900fac162c03eb057d00fac15bc03eb056500fac155c03eb054b00fac153403eb053d00fac14c403eb052900fac074403eb01f500fbc182403ef07ef00fbc184c03ef051300fbc180c03ef051500fbc17cc03ef051b00fbc17c403ef052300fbc0fec03ef051d00fbc0024005501f581c6807d602ea01f580218015203a306e500e8c1b8403a307c302a3405d60d9e01758383805d60796017583a7805d6078e017581e4805d605b601758378805d60dae01758387805d6102601758392805d605c6017581d4805d602fe017580ba80746104201d1830a80746100201d183ee80bca02c3070700b0c1a5402c3086300b0c17cc0be1) (ReplayFast.packedGroup 3 0x12d801a804b6017600528018c0184006300390018c041c0063038d0018c02ac006306e70018c1b8c006306e10018c0b34006302c90018c0b0c006302d30018c0e6c006301790018c02ec006300530018c1974006300350018c00c4025b07a10096c04b403ef029f00fbc111403ef04cf00fbc090403ef02690155404b610a2012d8371804b60dc2012d8369804b60d9e012d8452804b610ee012d8249804b60a7e012d82a88210201f3082d007cc007c01f305e9007cc177401f305cf007cc1d2c01f305c3007cc16dc01f305ab007cc166c01f3058f007cc160401f30573007cc159c01f30559007cc153c01f300ab007cc00e401f302d3007cc0b0c01f30869007cc00ac01f3001b007cc041c01f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x318083800c6071a00318166800c60736003180a4800c6028e003180ac800c6029a00318018801c605360071814b801c6091200718452801c600e2012d8267804b6015e) (ReplayFast.packedGroup 0 0x318169800c6058600318434800c600c200318055800c6007200318015800c60036))))
def a3 : List (Nat × Nat) := [(13,0x72033c12609002880bc03e00f), (15,0x1b18d62093), (21,0x72033c1820b1057024c0a0041), (24,0x16a01c80cf06082c415c0930278104022007), (57,0x39019e0c105882b8126041011002800c004), (124,0x15544460e406783041620ae0498104020007), (155,0x3341820b1049810404201f), (176,0x1abc126073), (186,0x4c00e406782e012608e02f816c09c01f), (215,0x174019a0c1058824c08201c), (232,0x87019a0c1058824c08201c), (250,0x174043a093), (295,0x8d84300be05c02b81500a0049824003e017)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b81ef800ae020e002b81cd800ae0292002b80a3800ae02b2002b80a8800ae0f3a002b814d800ae053e002b80bc800ae093e002b8452800ae090e002b805b800ae017a002b8266800ae00da002b806e800ae00e2002b8037800ae000e0088800dc00e4003702d3000dc0b0c00370869000dc041c003700ab000dc1c3c003706cf000dc0b340037039b000dc00ac0037001b0018c00c400af064d002bc194c00af066b002bc19b400af066f002bc1ab400af06b1002bc1ad400af03e9002bc144c00af00b5002bc187c00af0641002bc145400af00bd002bc1d8c00af08a9002bc18f400af056d002bc18d400af057b002bc162400af0597002bc169400af05b3002bc16fc00af0747002bc015c00e7074f0039c0f2c00e701590039c054400e704730039c0a7c00e708a50039c118c00e704690039c001c00e700d900444015e078e005781e48015e1026005783428015e05b6005783128015e0b8e005783168015e0b9a005783118015e0bb20057830b8015e111e05e68018c20b40063001f0018c02ac006306d30018c1b54006302d30018c0b0c006308690018c0e34006300390018c00ac0063001b0018c08e4006308510018c14ec006305490018c15540063070f0018c213c0063070d0018c1c2c006307070018c1b5c006302cd0018c1574006305610018c15b40063057b0018c1624006305970018c1694006305b30018c16fc006307470018c00c400af07f3002bc213400af07a9002bc051c00af05fd002bc207400af05e7002bc17ac00af03cb002bc217400af061d002bc1d3c00af0175002bc1f2c078d0031836b800c60aba00318416800c6003e003182f4800c60bba003182e7800c60e96003182e1800c60b6e003182d5800c60b36003182c7800c60b02003182b9800c60ace003182ac800c60a9e00318055800c6007200318169800c6058600318434800c600560031800d800c6020e003181c6800c60e1e00318371800c60dc200318369800c60d9e00318166800c6073600318289800c60a2a003180e5800c60062005780398015e00ae00858202802160a4a008581ff802160c8200858295802160c3e008583b1802160a620085831e802160a7a008582a1802160c6a008582a5802160aae008582b2802160ade008582be802160b16008582cc802160b4e008582d6802160b6a008582e0802160e92008582e5802160ba2008582ec802160bbe00858419802160bce008582f5802160806008584478021605360085814f802160c2e008581f680216114a008581f58021610ee00858127802160c46008580488021607ea0085802f802160c5a008580378021610be0085805a80216028e0085805d8014a00af00ab002bc00e400af02d3002bc0b0c00af0869002bc00ac00af001b002bc041c00af038d002bc195c00af02cd002bc0e6c00af0061002bc015c010b01490042c051c010b01590042c054c010b01510042c0534010b00710042c0a6c010b02970042c142c010b05010042c13c4010b04890042c2294010b067d0042c133c010b015f0042c01bc010b00af0042c02ec010b00550042c014c010b00470042c00dc0d3500718030801c6007200718083801c6071a00718055801c60daa00718367801c6059a00718164801c6058600718169801c60736007180bc801c601760071802a801c6007e00718332801c60f420071802d801c608b600718117801c6053e01c6802dc02ac00b706e5002dc1b8400b706d5002dc1b3c00b702c9002dc0b4c00b707c3002dc08b40499005781698015e0586005784348015e00c2005784288015e0a76005782a48015e0aaa005782b08015e0ada005782bd8015e0b12005782cb8015e0b4a005782d98015e0b7e005783a38015e105a0057800f8015e0bd2005782ee8015e0156005783698015e0daa005781c68015e0072005780158015e00360057811c8015e0746005780838015e0e1e005783858015e0e0e0057836b8015e0d9e005781668015e0736005781e58015e0e9e005781e38015e0792005784098015e0d0a0057816d8015e0e4a005783788015e0b8e005781718015e0ba2005782e68015e0e92005782ec8015e0b82005782f38015e0b6a005784478015e0b4e005782d48015e0c2e005782cc8015e0b16005782be8015e0afe005782b78015e035e005782b28015e0716005780048015e007e005782ab8015e0a960057829f8015e005a0057814b8015e0af2005780488015e01ee0057802b8016e00aa005b81d48016e0d42005b81798016e0bf6005b81d88016e0e72005b806a8016e0172086a802bc0e2c00af005b002bc02a400af086b002bc0ebc0141002d81c6800b60dc6002d8370800b60da6002d8367800b61126002d843b800b6049e002d8002800b600ae002d802c800b2006306d70018c15740063082d0018c007c006305e90018c1774006305cf0018c1d2c006305c30018c16dc006305ab0018c166c0063058f0018c1604006305730018c159c006305590018c21440063053b0018c1524006305550018c15840063056d0018c15ec006305890018c165c006305a50018c16cc006305bf0018c1d1c006300ab0018c1b4c006306d50018c0b4c006302c30018c21a40063038d0018c00e40063002b0018c006c006302390018c041c0063070f0018c213c0063061b0018c1c340063070b0018c1c1c006306cf0018c0b340063039b0018c03e4006300610018c00c400e303cb0038c1d3c00e303c70038c0f2400e308130038c1a1400e3065f0038c198400e306630038c0b6c00e301350038c04cc00e307250038c1bc400e305c70038c17ec00e306bb0038c19fc00e305d10038c173400e3087f0038c22cc00e307490038c176400e3061d0038c19e400e306bd0038c1b0400e305c10038c179c00e305f10038c16d400e305f30038c169c00e306030038c166400e306130038c162c00e306090038c15f400e3057f0038c05d400e3056f0038c014c00e301af0038c016400e3008d0038c00b400e300110038c15e400e302970038c02140909) (ReplayFast.packedGroup 3 0x3183af800c60bd200318099800c60bee00318303817ea004b03a30012c006c004b06e70012c0b34004b072d0012c1b84004b02c90012c1cac004b02a70012c12fc004b00ab0012c1004004b03df0012c1ca4004b07270012c00e4004b02d30012c0b0c004b08690012c041c004b02d50012c0e6c004b03b30012c0a6c004b029f0012c0d04004b049f0012c2294004b04870012c0ec4004b00b30012c03cc004b04cd0012c01b4004b00dd0012c02f4004b00bf0012c01bc004b00890012c0094006300070018c1a3c013d002b800d800ae0dce002b8166800ae0e5a002b8370800ae0592002b8395800ae054e002b825f800ae05a6002b8161800ae10d2002b801c800ae0156002b8200800ae002e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x258282800960c82002583b1800960e420025838f800960f220025840e800960c2e00258310800960ed60025831f800960e0e00258277800960be200258055800960802002582388009607be00258377800960d0200258427800960c3600258308800960e160025832b80096004a0031831c800c602b60031833e800c60bae00318094800c60bbe) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2582c4800960b2e002582d2800960b66002582df800960e8e00258376800960056002581e5800960e9e002581e3800960d0a002582e3800960b9a002581e4800960e1e) (ReplayFast.packedGroup 0 0x25800d800960f12002582b6800960af6))))))
def a4 : List (Nat × Nat) := [(13,0x39019e0c105882b8126041), (18,0x6783041620ae049814408200a), (21,0x6783041620ae049814409e041), (22,0xbc823610c02f81700ae054028012609001f00c004001f00d004401c00c), (45,0x6082c415809d049810403800c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cd0039c174400e7087f0039c1dd400e705d90039c1d2400e706170039c189c00e705e70039c170400e706330039c058400e705b50039c190400e705a70039c16a400e707630039c166400e7063d0039c18fc00e7058b0039c18dc00e7057d0039c15fc00e706290039c15bc00e705710039c188c00e701af0039c159400e7061f0039c155c00e703ff0039c152c00e700570039c14fc00e701430039c056400e700530039c18e400e7029f0127401c60d9e00718000801c6111200718383801c6079a007183a7801c60792007181e3801c605ba00718378801c605a600718161801c6015600718369801c60daa0071811a801c6004a0071809b801c60cfe0071836b801c60aba007181c6801c601760071800d801c60cae00718354801c60d6600718038801ce07f6007381fc801ce07a200738424801ce0f160073833e801ce0252007380af801ce0ebe0073834d801ce02fa007380238015200e3070f0038c1acc00e306410038c1d8c00e300010038c222400e306a90038c187c00e306cf0038c1c1c00e303cd0038c1d3c00e303c90038c0f1c00e302dd0038c1bc400e302d30038c0b0c00e300ab0038c1b4c00e306d50038c08d400e300250038c04dc00e3067f0038c214400e3053b0038c152400e305550038c158400e3056d0038c15ec00e305890038c165c00e305a50038c16cc00e305bf0038c1d1c00e3038d0038c02ec00e300b70038c00c400e3001f0038c17a400e305dd0038c0b3400e3039b0038c00ac00e305c70038c173400e305d10038c176400e307490038c179c00e305eb0038c170400e3088f0038c217400e305b50038c185c00e305a70038c16a400e306230038c166400e306290038c162c00e306310038c15f400e3057f0038c18fc00e3056f0038c15c400e301af0038c159400e305570038c152c00e3053f0038c015c00e301430038c056400e300530038c18e400e3029f01274015e0736005780148015e0f3e0057832c8015e0012005780088015e000e005782bc8015e052e056a8015c1a2c005706850014400960dca002583718009604aa0846800dc0f340037074f000dc0f24003703c7000dc222400370031000dc007c00370851000dc14ec00370549000dc15540037070f000dc1b5c00370651000dc04c40037012f000dc04d40037055d000dc1794003704eb000dc1584003705eb000dc1aec0037056d000dc176400370725000dc15ec003702dd000dc1624003705c7000dc165c003705cd000dc169400370747000dc16fc0b650001801c8000600620001800f800060bd200018055800060dc600018370800060dae0001836a800060da60001836780006059a00018164800060586000181698000607360001843480006020e0001800d8000607be0001823880006080200018289800060aba0001800b8000600c20001828a800060efe000183a4800060b82000182da800060b4e000182cc800060b16000182be80006004a000182b7800060aca000182ab800060a960001829e800060a62000182948000600560001828e800060a460001828d800060a2e0001802b8000600e20001805b800060052000181c0800060002007381208110a00e300310038c007c00e305e90038c1dfc00e307490038c170400e3070f0038c141400e306410038c1d8c00e307210038c1c7c00e307910038c207400e306170038c188400e3076b0038c18fc00e3063d0038c0e6c00e300b50038c02bc00e306cb0038c229c00e3062f0038c127c00e306370038c0a6c00e3062b0038c18e400e301b303124015e07260057803c8015e10ea04cc8015c00940057070f0015c006c005705050015c1904005707630015c1c840057071f0015c1e440057081d0015c185c005706210015c1dac0057063f0015c1b9c005702cd0015c1cb4005706e10015c0b240057072b0015c0a9c005704bf0015c0b4c005702c30015c21a4005700ab0015c1004005700610015c00e4005700170015c041c0057039b0015c00ac00af0639002bc015c00e302970038c127c00e300f30038c002c00e300910038c1e7c00e300a70038c02dc00e301210038c028400e300b50038c05e400e301bd0038c0e4c00e3011f0038c21d400e300d702664015e10a20057836b8015e08e2005782ae8015e00620057800f8015e0bd2005783bf8015e0e92005782e08015e0b6a005782d38015e0b32005782c58015e0afa005782b78015e0aca005782ab8015e0a960057829f8015e0f12005782b68015e0af6005782c48015e0b2e005782d48015e08020057800b8015e0dc6005783708015e0da6005783678015e114a005782438015e10ee005781278015e099a005780028015e00de005780148015e03720057805b8015e005a00578334802d20057001b0015c00c40057001f0015c17a40057077f0015c1d24005705c10015c1e240057056d0015c15ec005705890015c165c005706e70015c0b340057072d0015c1b84005702c90015c1cac005702a70015c12fc005702d30015c0b0c005708690015c00e4005700ab0015c1004005700170015c041c0057039b0015c0a6c0057029f0015c127c005708a50015c121c005700f30015c002c005700910015c06240057006d0015c02fc01490025800d800960f12002582b6800960af6002582c4800960b2e002582d2800960b66002582df800960e8e0025837380096059a00258396800960dc200258164800960e560025815380096097e0025805580096080200258394800960e4e00258377800960dda0025801c8009605a6002581618009610d2002580838009600620025800f800960bd20025816a800960736002581d1800960056002581e5800960e9e002581e3800960d0a002582e3800960b9a002580128015e0bbe005782eb8015e001a005780ad8015e0f3a0057814d8015e053e005781a08015e093e005784528015e090e005781d88015e0166005780798015e0122005780368015e017e00a48018c1c3c0063084f0018c186c006306110018c1804006306070018c184c0f05) (ReplayFast.packedGroup 3 0x738373801ce0dca00738301801ce052600738309801ce00aa00738304801ce009200738437801ce055e007383a180ac200e308510038c14ec00e305490038c155400e306d70038c157400e305610038c15b400e3057b0038c162400e305970038c169400e305b30038c16fc00e307470038c0b4c00e302c30038c02ac00e300010038c1b4c00e306d50038c08d400e300250038c0e3400e300bb0038c02dc00e303cd0038c1d3c00e303c90038c0f1c00e308890038c00c400e3001f0038c17a400e305dd0038c1c3c00e3070b0038c1c1c00e306cf0038c0b3400e307230038c0b7400e306f10038c19fc00e301370038c01c400e704eb0039c18bc00e708490039c1e2c00e705c70039c17ec00e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d83708023600c2008d803980236010a008d82f3802360bb2008d82ed802360b9a008d82eb80236107e008d83cf802360706008d800980236049a08268042c1c1c010b088f0042c17cc010b06170042c17c4010b067500bd401ce0e16007381e6801ce0e9e007383c5801ce0bf6007381c6801ce111200738387801ce109e0073830d801ce0e1a) (ReplayFast.packedGroup 1 0x2360d76008d8275802360dd6008d82e4802360176008d805b8023610a2008d829d802360dca))))
def a5 : List (Nat × Nat) := [(0,0x19e0c105882b8126041), (13,0x338126007), (18,0xbe050024c11c01e), (21,0x880240092047018008002200e), (24,0xd8e093), (43,0x8b045011006082e01620a004982400a004c010007402200e), (56,0x4bc1ce0c105882b812606602080f804400e), (57,0x6c508f03ac19c0c905f02f012604f01f008003e00e), (66,0xd886af133824c0d4066), (70,0x67113384bc1d60ce06482f81780a0049819808203e018007c02200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74f0006c1e2c001b05fb0006c1c1c001b08510006c14ec001b05490006c1554001b06d70006c1574001b05610006c15b4001b057b0006c1624001b05970006c1694001b05b30006c16fc001b07470006c1d74001b05ff0006c1724001b08490006c0e6c001b00390006c0f1c001b02d30006c0b0c001b00ab0006c005c001b00710006c06ec001b06d50006c08d4001b00250006c008c001b00610006c0e34001b03c90006c2224001b070f0006c1c34001b06570006c171c001b06eb0006c0b74001b07250006c1aec001b00570006c185c001b088f0006c2064001b060f0006c179c001b06090006c1d6c001b05db0006c1a64001b083f0006c175c001b06b70006c062c001b075f0006c003400e700470039c1e7c00e70059002a4015e0002005781e68015e0e9e005784248015e0b8e005783758015e113e005784288015e0a76005782a48015e0aaa005782b08015e0ada005782bd8015e0b12005782cb8015e0b4a005782d98015e0b7e005783a38015e0b92005781698015e0586005780558015e00720057800b8015e00e2005783698015e0daa0057811a8015e004a005780118015e00c2005784448015e0e1e005781668015e0592005781cd8015e00ae007382f3801ce0bb2007383ad801ce0bb6007382e5801ce0c3e0073841f801ce0bae007383a4801ce0c46007382e0801ce0c5a007382da801ce0c6a007382d3801ce0c7a007382cc801ce0ec6007382c5801ce0c82007382be801ce0ade007382b2801ce0aae007382a5801ce0a7a00738298801ce0a5200738291801ce0a3a00738006801ce0f3e0073803980216053e0085814b802160a16008580db805e200e700d304494015e0002005784448015e0dae005783878015e079a005783a78015e0792005781e38015e1092005782e38015e05ba005783928015e0d76005783838015e0e16005783c58015e0bf6005782b68015e0af6005782c48015e0b2e005782d28015e0b66005782df8015e0e8e005783ba8015e113e005783158015e0c62005783758015e07360057801c8015e05a6005781618015e01560057800b8015e00e2005780dd8015e0da60057836a8015e046a005780128015e0046005780308015e00620057800f8015e0bd2005783728015e0dc2005781668015e0592005780b08015e010a005783208015e00e6005783b18015e00b20057831e8015e0c7e0057831a8015e0c5a005783118015e0c3e0057833b8015e0bae005782ef8015e0b96005783a48015e0b82005782da8015e0b4e005782cc8015e0b16005782be8015e0afe005782b88015e011a005783cf8015e00ae009181c180246049a04568046c0b4c011b02c30046c02ac011b00390046c0004011b00170046c01c4011b00230046c0f34011b074f0046c0f1c011b02cd0046c0b24011b039b0046c0514011b01590046c05e4011b029b031c4008e079a002383a78008e1112002380188008e003e002382f48008e0bba002383878008e0dae002383678008e080a002381fc8008e0a4a002381ff8008e07a2002381f48008e0c820023830f8008e0a26002382ae8008e0ec60023828a8008e0c7a002380e58008e0c6a002382958008e0a620023829e8008e0a96002382ab8008e0aca002382b78008e0afa002382c58008e0b32002382d38008e0b6a002382e08008e0e92002382e58008e0ba2002382ec8008e113e002382f38008e0c5a002384478008e0c460616800bc0e14002f0025000bc008c002f001701fc401c6016e00718000801c6079a007183a7801c60792007181e3801c6111200718055801c60e1e00718385801c60daa00718369801c60d9e00718164801c6058600718169801c607360071811a801c6004a00718038802360c9a008d83588023607d2008d8236802360a26008d8030802360056008d83c5802360a2a008d82fd802361152008d82b6802360af6008d82c4802360b2e008d82d2802360b66008d82df802360e8e008d8046802460e460091816e802461102009182e3802460c2e087e8046c0f34011b074f0046c0f24011b08890046c1c3c011b070b0046c1b5c011b06d30046c1bcc011b07250046c02340c4900718169801c6058600718055801c6000200718369801c60daa0071811a801c6004a0071805b801c600360071828b801c6079a007183a7801c60792007181e3801c6007200718018801c6003e00718428801c60a76007182a4801c60aaa00718387801c6109e0071830d801c60e1a00718385801c60e0e0071836b801c60d9e00718166801c60592007181cd801c60aba007182b0801c60ada007182bd801c60b12007182cb801c60b4a007182d9801c60b7e007183a3801c60b9200718038802460d72009183c7802460d8a009183d2802460de6009182f28024607f20091844b8024609c6009181ee802460bf600918375802460bd600918030802460be200918289802460bb2009182ed802460be60091828a802460b96009182eb802460c060091828d802460e9200918309802460b8200918304802460b6a009182d3802460b52009182cc802460b16009182be802460ade009182b2802460aae009182a5802460a7a0091829f802460a6200918294802460a460091828e80246001a00918023802460272009183cf80246100a009180168024602b60091845380246053e0091814b8144200e308510038c14ec00e305490038c155400e306d70038c157400e305610038c15b400e3057b0038c162400e305970038c169400e305b30038c16fc00e307470038c0b4c00e302c30038c02ac00e300010038c1b4c00e306d50038c08d400e300250038c0e3400e300bb0038c006c00e303cd0038c1d3c00e303c90038c222400e3070f0038c1c2c00e306570038c0b3400e302c90038c0e6c00e300710048c1bcc012307250048c1894012306f90048c1aec012304eb0048c1e2c0123008d0048c1014012303fb0048c0ffc012303d10048c0264012306b70048c017c0123018b0048c06440123075f0048c1a6c0123017d0048c011c00a9) (ReplayFast.packedGroup 4 0x6c2144001b053b0006c1524001b05550006c1b5c001b055d0006c1584001b056d0006c15ec001b05890006c165c001b05a50006c16cc001b05bf0006c1d1c001b070b0006c0004001b03cd0006c1d3c001b078b0006c17ec001b039b0006c00e4001b03c70006c0b4c001b02c30006c02ac001b00170006c01c4001b01bb0006c1b4c001b06d50006c08d4001b00250006c008c001b00610006c0e34001b001b0006c145c001b08890006c00c4001b001f0006c17a4001b05dd0006c1c3c001b07070006c1b3c001b02cd0006c0b24001b05130006c1454001b051b0006c0034005b05cd0016c1744005b087f0016c1764005b05df0016c1d24005b06170016c179c005b05c10016c0584005b05b50016c1904005b05a70016c16a4005b07630016c1664005b063d0016c162c005b057d0016c15bc005b01f50016c1594005b05570016c152c005b053d0016c14fc005b05310016c14a4005b05230016c1474005b00570016c188c005b061f0016c19dc005b06790016c175c005b05f10016c0744005b05f30016c00fc005b02930016c0154005b00090016c00b400e700590039c0a5c00e7079f0039c051402f10057831a8015e0c52005783168015e0c6e005783128015e1036005783918015e01620057804d818ba001b06d30006c0004001b001b0006c145c001b06cf0006c144c001b05150006c146c001b070b0006c0f34001b))
def a6 : List (Nat × Nat) := [(6,0xc105882b812604f02080f8044004), (11,0x33817c0a0049824005e00f), (17,0x67024c120010), (43,0x1d08e3212e057019809e03e01800bc01c00b), (56,0x9783041620ae049810407c00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b7000ec101c003b019b000ec0794003b0087000ec0ed4003b0391000ec01b4003b02a701f9400360e1e000d836b800360cae000d83f8800360032000d83f280036003a000d801080036080a000d82008003607fe000d81f4800360046000d82018003607d6000d83af800360e4a000d80a5800360316000d835d800360386000d80ca81ada001700010005c0a440017028f0005c0a54001700ab0005c0b34001702c90005c0b0c001702d50005c0b4c001701110005c042c0017010d0005c043c0017000b0006c0e14001b00250006c0424001b00ff0006c040c001b08210006c01cc001b002d0006c008c001b00190006401ce10a600738038801ce003203f48005c00c40017001f0005c17a4001705dd0005c173c0017074b0005c170c001705b70005c1b9c001706e50005c0e6c0017000b0039c21a400e701090039c03fc00e701030039c208400e7002d0039c214c00e700710039c0fd400e705a30039c133c00e704c50039c124c00e7047b0039c16b400e701590039c0abc00e702b10039c166400e708950039c0d5c00e703970039c162c00e704d30039c15f400e701ab0039c15bc00e700a30039c07d400e700a70039c21040f3d00718373801c60dc6007181a680aa2005b00710016c00c4005b001f0016c17a4005b05dd0016c173c005b074b0016c170c005b070f0016c1b9c005b06e50016c1b8c005b06d70016c0e6c005b07250016c0184005b002d0039c1d3c00e705c10039c0f2c00e707490039c172c00e705d90039c179c00e700730042c0ac4010b04dd0042c1364010b05b10042c1254010b047d0042c0fdc010b04c50042c0564010b061f0042c16e4010b02ab0042c0aa4010b03490042c00e4010b05a70042c0e4c010b04e10042c1894010b08950042c066c010b01b10042c021c010b01cf00e1401ce04fa00738139801ce10ea04c48038c1b9c00e306e50038c1b8c00e304db0038c133400e302b10038c09f40555006181e38018607920061816d8018600620061800f801860bd2006182ee801860e1e0061836b801860e4a00618016801860b82006183a4801860b96006182e8801860bb20061841e801860b8e006182f3801860ce60061801c8187a005b002d0030c09cc10d900398387800e6111e003980b0800e60c2e00398320800e60c46003983b1800e60c5a0039831e818d2001700310005c007c001705e90005c17740017070f0005c0e6c001703cd0005c22240017074f0005c002c00730025001cc0a040073027f001cc21d4007300390030c170400c307490030c172c00c305d10030c176400c305df0030c179c00c305eb0030c223c00c301610030c185c00c306410030c1d8c00c3063d0030c18d400c305e50030c212400c3089f0030c171c00c306eb0030c175c00c306770030c187c00c3062d0311400e610a20039829d800e60a92003982aa800e60dae003982da800e6005a0039807d800e608d2003982d1800e60aba003982d4800e60ac2003982cb800e60ada003982c4815ea005b06e70016c1b94005b02b104364002e079a000b83a78002e0792000b81e38002e0046000b800d8002e1112000b81cc8002e0e1e000b83868002e0e16000b83838002e0dce000b83718002e0dae000b836a8002e0da6000b83678002e0cae000b81c68002e0212000b807f8002e0206000b811b8002e1042000b80068002e1092000b83c78002e0f16000b800b8002e0e4a000b83998002e05ba000b839b8002e0e62000b83f08002e06da000b83788002e050a000b82348002e0996000b82678002e09a2000b83e28002e098e000b82628002e0926000b81ab8002e0cfe000b81cb8002e10fa000b833e8002e0356000b80948002e02be000b80c78002e0ebe000b834d8002e0d6e000b809e8002e008e000b80058201a002f06e7000bc1b94002f00170016c09cc0561001781e68005e0e9e001781e48005e0da6001783858005e0e46001783798005e0d76001784448005e0cae001784378005e09ae0017826c8005e09be001782358005e0d36001780c881ada001b08890006c1c3c001b06e70006c1b94001b06d70006c1354001b08530006c0abc001b035b03924000601560001836a800060da6000181618000605a60001801c800060002000d800b80036046a000d801280036020e000d8169800360586000d8055800360002000d8369800360daa000d801c80036002e000d811a80036004a000d80118003600c2000d81c680036079a000d83a7800360792000d81e3800361112000d801880036003e000d8428800360a76000d82a4800360aaa000d838780036109e000d830d800360e1a000d8385800360e0e000d836b800360d9e000d81668003605aa000d81cd8003600e2000d80dd80036007e000d82ae800360ac2000d82b6800360af6000d82c4800360b2e000d82d2800360b66000d82df800360e8e000d8006800b60bca002d844b800b609c6002d8275800b60bd6002d82f8800b60d76002d82ec800b60be6002d8392800b60b96002d82e6800b60e66002d816e800b60e62002d83a4800b60de2002d82e3800b60b82002d8095800b60056002d82da800b60bf6002d802c800b60b4e002d8301800b60b32002d8309800b60b16002d8304800b60afa002d82b7800b6035e002d8021800b600aa002d81d4800b602fe002d81b482082001b039b0006c00e4001b02d30006c0b0c001b00ab0006c0004001b00170006c01c4001b003f0006c00b40019003f8336800fe0cde00b48016c0004005b03cd0016c1d3c005b078b0016c0b4c005b02c30016c02ac005b06d30016c1b54005b00390016c005c005b02350016c0094005b00230016c0184005b038d0016c2224005b08510016c14ec005b05490016c1554005b070f0016c1c34005b070b0016c1c1c005b06e50016c1b84005b06cf0016c0e6c005b06590016c196c005b03e30016c2134005b07ef0016c1e84005b081d0016c0a4c005b00590016c185c005b00550016c1f24005b00430016c2184005b03d70016c1f0c0de1) (ReplayFast.packedGroup 3 0x218407800860ec60021831f800860c6200218314800860c5600218311800860c2e08168009c1c3c002706e70009c1b8c002706e10009c1b5c0027000d0009c0024002701590009c0544002701530009c1e74002704730009c14040027050b0009c13c4002704a10009c1224002704cf0009c19f4002707250009c0aac002702a90009c0d240027018f0009c1aec002703930009c1434002706b70009c065c002700870009c0e440027006d0009c0a940981000983cf800260052000981c180026038e000980098002600220009800480086000e0474800ec07a4003b0125000ec1b9c003b06e3000ec1b84003b0403000ec0fb4003b03eb000ec0fd4003b02ab000ec0aa4003b0349000ec0e4c003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8170016c1894005b083d0016c1874005b06c50016c1b0c005b05d10016c070c005b07490016c0e8c005b015d0016c1704005b06150016c16d4005b030b0016c16a4005b02f30016c168c005b02810155400860796002183a7800860e1e00218383800860f3a0021831c8008609d200218280800860a1600218278800860c3e00218320800860be2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5b30016c16fc005b07470016c0084005b03cb0016c1d3c005b03c70016c00c4005b001f0016c17a4005b05dd0016c1c3c005b084f0016c1b9c005b06e30016c0e6c005b) (ReplayFast.packedGroup 0 0x16c1694005b))))))
def a7 : List (Nat × Nat) := [(0,0xc105882b8126041), (4,0x2200bc05c02b01500a004982400a0030010004401c004), (5,0xc1058824c08203f), (6,0x5c01e00e6054024c12008002780c003e00f), (9,0x5c025011007f83c01cc0be05e02e01580a8050024c12008002780e006c030010007c022004), (11,0xeb06702f81780af04981980ac03a), (14,0x5041fe0f005f02f01700ac054024c12008001c00d8060010), (16,0x671078024c0e004e), (22,0x187c4cc2550b803fc1e00ee073033c1940be05c02c415e093040013806c011), (28,0x357899c4ca093), (31,0x4b815c03e01800bc04600e), (48,0x1c7073039019e0be05e02bc12603a), (56,0x3fc1ce0be05c02dc126036)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d8383800760dc6001d8370800760dae001d8369800760d9e001d81fd800760802001d82928007607fe001d81e88007607d2001d8011800760be2001d830f800760a26001d82ae800760a2a001d82b3800760396001d82ac800760a56001d82a7800760a62001d829e800760a86001d82a58007610ee001d82ab800760066001d82b2800760ade001d82be800760b16001d82cc800760b4e001d82da800760b82001d83a4800760b96001d803f800760bb2001d83a7800760bce001d81e5800760be6001d800680076052600528009c002c0027039b0009c047c002702090009c0754002701250009c0484002700010009c0a440027028f0009c0a54002703990009c00c40027001f0009c17a4002705dd0009c173c0027074b0009c170c002705b70009c16ac0027059b0009c163c002705810009c15cc002700ab0009c1b9c002706e30009c1b5c002706cf0009c0b34002702c90009c0b0c002702d30009c004c003b0823000ec007400e704010039c149400e703ff0039c0f4400e703e90039c008c00e704030039c0fb400e703eb0039c0fd400e7061f0039c144c00e7055d0039c0aac00e705150039c159c00e703930039c072c00e705590039c14ac00e7054f0039c14c400e7053d0039c150c00e7054b0039c22ac00e705570039c159400e7056f0039c15f400e7058b0039c166400e705a70039c16d400e705c10039c1d2400e705cb0039c174400e7007f0039c177c00e705c70039c1d3c00e708330039c1bac00e703cb0039c175c00e701b50039c06b40389001d8411800760e1e001d8373800760dc6001d8367800760ff6001d8289800760a2a001d8454800760ada001d82bd800760b12001d82cb800760b4a001d82d9800760b7e001d83a380076003a007380398021e0c72008782808021e0a16008782678021e00420087830f8021e0c82008781548021e0306008784078021e0ec6008781db8021e03fe0087831f8021e105e008783188021e0c5606248039c01cc010f000d0043c056400110073836b801ce0e1e0073800e801ce0e4a0073835d801ce0796007383a7801ce078e00738041801ce00e6008580428021e090a008784498021e0c3e008782be8021e00fe008782c58021e0e92008782cc8021e0b82008782da8169a010b06cf0042c1c1c010b03c70042c0f24010b02db0042c1bc4010b067f0042c144c010b05150042c22a4010b056d0042c00b4010b06c10042c187c010b007f0042c1d24010b05c10042c16d4010b05a70042c1664010b08950042c162c010b057f02bc401fe0062007f800f801fe0bd2007f82ee801fe0b96007f82e8801fe0bb2007f841e801fe007205e68039c19b400e703930039c198c00e706c90039c21d400e7007f0039c132c00e704d10039c06340d6d002d81e3800b6010e002d8044800b60d7a002d8344800b60d86002d8003800b60ca608b2800ec1b9c003b06e3000ec1b84003b072b000ec1cb4003b049f000ec121c003b04cd000ec0a9c003b02ab000ec12fc003b0393000ec01b4003b0089000ec0e04003b0005000ec09040885001380058004e07360013808f8004e03aa001380928004e0242001380008004e0522001381478004e052a001380558004e0dce001383718004e0dc2001383678004e059a001381648004e0586001381698004e003a001383fd8004e0a260013828a8004e1152001382b68004e0af6001382c48004e0b2e001382d28004e0b66001382df8004e0e8e00138009800b60042002d8016801ce0e5600738396801ce093e00738243801ce099a00738153801ce055600738154801ce06920073825f801ce072600738283801ce00da007380cd8021a005b00010016c0a54005b06cf0016c02ac005b02910016c002c005b039b0016c047c005b01210016c0b0c005b02c90016c0b34005b028f0016c0074005b07fb0016c144c005b05150016c22a4005b056d0016c15ec005b05890016c165c005b05a50016c16cc005b05bf0016c1d1c005b00210016c0f2c005b074f0016c0f24005b03c70016c07a4005b01d50016c049c005b01250016c1c3c005b07070016c1b5c005b02d30016c1c94005b06bb0016c020c005b02db0016c1bc4005b067f0016c00b400e706bd0039c1afc00e706c10039c127400e704850039c202400e700070040400b60d9e002d8383800b60796002d83a7800b6078e002d81e4800b605b6002d8378800b60cfe002d8369800b60dae002d8387800b60e4a002d83e3800b60002002d819c800b60d76002d814a800b60156002d8148800b60ff6002d8289800b60a2a002d8454800b60ada002d82bd800b60b12002d82cb800b60b4a002d82d9800b60b7e002d83a3800b60dce002d8371800b6059a002d8161800b60c3e002d8042800b60be2002d8039800b6005a008d831a802360072008d831e802360bce008d83b1802360bb2008d8320802360b9a008d83668023609a2008d82e3802360552008d81a4802360d12008d83438023603c6050e8042c0f1c010b06e70042c1b8c010b06710042c11bc010b04c70042c22cc010b02a90042c0d24010b06c70042c1d4c09e5008381e58020e0e9e008381e48020e078e008383858020e0dc6008383708020e0da60083823f8020e0de6008382758020e032a0083837b8020e0df2008383648020e04860083804180216000a043a8039c000400e706d70039c1c3c00e707250039c0ce400e702950039c1b3c00e700ab0039c0a4400e707fb0039c144c00e705150039c22a400e7056d0039c15ec00e705890039c165c00e705a50039c16cc00e705bf0039c1d1c00e700210039c0f2c00e7074f0039c0f2400e703c70039c172400e7028f0039c214400e7053b0039c1c1c00e706e50039c1b8400e706d30039c0b3400e702c30039c0e6c00e702db0039c1bc400e707c70039c00b400e7088d0039c00e400e7062d0039c179c00e706230039c176400e705db0039c185c00e705cd0039c20cc00e7081d0039c171c00e7068b0039c009c00e700110039c1f0c104d) (ReplayFast.packedGroup 4 0x3c0f2c000f074f0003c0f24000f03c70003c0004000f02950003c1b3c000f00ab0003c0a44000f000b0003c0e6c000f011f0003c0484000f07fb0003c144c000f05150003c22a4000f056d0003c15ec000f05890003c165c000f05a50003c16cc000f05bf0003c1d1c000f00210003c0754000f01270003c0494000f028f0003c1c3c000f07070003c1b5c000f02cd0003c0b24000f02d30003c1c94000f06bb0003c020c000f00850003c0b6c000f066d0003c1b24000f06f10003c1894000f067f0003c2234000f00470003c22cc000f06bd0003c1afc000f06c10003c1214000f08090003c001c0101004780008011e05220047814a8011e0156004783728011e0dc2004781cd8011e0d16004783428011e0d12004780138011e0382004780088011e013a004783e18011e0102044a8006c047c001b01210006c048c001b01d50006c0074001b07fb0006c0e34001b070f0006c1b5c001b06570006c0034008f00090023c0564008f01510023c054c008f079d0023c11cc008f05010023c142c008f04f10023c19f4008f07250023c04a4008f015f0023c063c008f06bb0023c1adc008f078f0023c1d3c008f03cd0023c051c008f079b0023c014c008f00350023c00dc008f075f0023c011c0d35001d81c6800760062001d800f800760bd2001d82ee800760b9e001d83a5800760b86001d82db800760b56001d82cd800760b1e001d82c0800760ae6))
def a8 : List (Nat × Nat) := [(3,0x7303901820b1049820009c04101e00e0040011), (6,0x3c01cc0bc05c02b01500a0049824010004f02080f807803801b80c004001f), (9,0x3981820b1049820008203c01c00d804001f), (14,0xb804781e00e605c02a0140093048020007c037018008003e010), (22,0xe384a019e0b8054028012606a02600e00600290130090022004), (35,0xb804a02200cd06082c4126080038812408e04101c00b4040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d80c8801360f42004d8458801360ebe004d834d80136009a0870802ec0f3400bb074f002ec0f1c00bb03c9002ec1e1400bb0787002ec0b5400bb02c3002ec0b3400bb0001002ec0a5400bb028f002ec00b400bb00ab002ec008c00bb0011002ec0e2c00bb0013002ec0b4c00bb0771002ec0c5400bb03a9002ec0c3400bb03a7002ec20ac00bb0019002ec01041005005b81e68016e0e9e005b81e48016e0062005b800f8016e0bd2005b83878016e0e16005b83698016e0bb2005b82ef8016e0bce005b80b08016e0072005b83208016e0c3e005b83b18016e0cee005b83548016e0c7a005b82eb8016e0c6e005b83758016e0c5e005b839181bca008f070b0023c0f34008f074f0023c1e2c008f05fb0023c1e3c008f03c90023c00c4008f001f0023c17a4008f05dd0023c1c3c008f084f0023c227c008f06250023c1744008f087f0023c1ccc008f033b0023c1d24008f061d0023c0da4008f036d0023c1704008f06150023c0ea4008f030d0023c0d5c008f082b0023c21b4008f00190023c0104008f079f0023c016400a9002d8018800b6003e002d82f4800b60bba002d8428800b60a76002d82a4800b60aaa002d836b800b6093e002d8446800b60942002d8232800b60af2002d810a800b60442002d810e800b60432002d82ae800b61042002d824d800b6094a002d8253800b60ac2002d801e800b60ada002d81e6800b6092e002d82bf800b60e9e002d82c5800b6113e002d82cc800b60ba2002d82d3800b60e92002d82e0816d2003b0001000ec0a44003b028f000ec1b9c003b06e1000ec1b5c003b06cf000ec0b34003b02c9000ec0074005b00f70016c03d4005b049f0016c1244005b02a50016c0e4404b9001d8000800760522001d8147800760dce001d8370800760dae001d836780076059a001d816480076001a001d822c80076089a001d807980076089e001d8152800760722025c8009c02ac002702c30009c0b4c00270013000ec008c003b0869000ec0174003b000d01f34004e0002001381488004e00620013800f8004e0bd2001382ee8004e0b9e001383a58004e0b86001382db8004e0b56001382cd8004e0b1e001382c08004e0ae6001380558004e10a2001383718004e0dc20013836b8004e0da6001383678004e059a001381698004e00ca001380348004e10ee0013829f8004e001a001382248004e0a8e001382ae8004e0aa2001382b381562001b00010006c0a3c001b06e50006c1b84001b02c90006c0b4c001b024d0006c0e0c00b5000780058001e0002000781488001e051e0007814a8001e0156000783858001e0dca000783718001e0da6000781668001e0592000781618001e05a6000781cd8001e023e000780908001e024a000780ea8001e0412000780068001e108e000784348001e04a6000780128001e079a000784448001e0046000781c28001e0e9e000783fd8001e0012000781e48001e0026000783798001e000e001d84308007602b2001d83c580076110a05fa8009c0f1c002706850009c0004002702950009c02ac002702910009c1fec002703a90009c002c002706570009c1ae400270013000ec0564003b078b000ec055c003b0151000ec0514003b0473000ec1404003b04f1000ec13e4003b067d000ec0c34003b015f000ec063c003b0823000ec1d440401000d8005800360736000d808f8003603aa000d8092800360242000d800080036051e000d814a800360062000d800f800360bd2000d82ee800360156000d8387800360dae000d836780036001a001d838f80076003a002d8202800b60a4a002d81ff800b607a2002d81f4800b60046002d8201800b607da002d8320800b60c3e002d8289800b60aba002d8409800b60ec6002d828a800b60e9e002d831e800b60396002d81e5800b60a56002d8298800b60a7a002d82a5800b60aae002d82b2800b60ade002d82be800b60b16002d82cc800b60b4e002d82da800b60b82002d83a4800b60b96002d82e8800b60bb2002d82ef800b60ee6002d82f3800b6111e002d801c800b60c2e002d8311800b60c52002d831b800b6103e08ac800ec1c7c003b0001000ec0a44003b028f000ec0a54003b00ab000ec1c3c003b06cf000ec0b34003b02c9000ec0b4c003b039b000ec1fec003b0513000ec1454003b08a9000ec15b4003b057b000ec1624003b0597000ec1694003b05b3000ec16fc003b0747000ec1724003b0013000ec0064003b0009000ec0564003b0639000ec1404003b050b000ec187c003b0641000ec1d8c003b063f000ec18c4003b0629000ec188c003b0617000ec223c003b05e7000ec1764003b05db000ec1734107d001383678004e00020013814a8004e0156001381488004e0ff6001382898004e0a2a001384548004e0ada001382bd8004e0b12001382cb8004e0b4a001382d98004e0b7e001383a38004e0e3e001381478004e00620013800f8004e0e0e001381e58004e00420013842e8004e0e9e001382f58004e078e001381e48004e1026001382ec8004e05ba0013824b8004e0b9a001383788004e008e05c68006c002c001b039b0006c047c001b01d50006c049c001b01250006c048c001b01210006c0004001b02910006c0a3c001b02950006c00c4001b001f0006c17a4001b00ab0006c1c3c001b06e70006c1b84001b06cf0006c0b34001b02c90006c0b4c001b00130006c0074001b07fb0006c144c001b05150006c22a4001b056d0006c15ec001b05890006c165c001b05a50006c16cc001b05bf0006c1d1c001b000d0016c0f2c005b00210016c1d3c005b03c70016c001c005b07210016c1cac005b072d0016c1e44005b05050016c139c005b077f0016c127c005b04870016c0a9c005b081d0016c1904005b07490016c12fc005b06170016c1d8c005b05c10016c01b4005b06210016c18f4005b05b50016c169c005b05990016c162c005b057d0016c15bc005b01f50016c2104005b009f0016c06b4005b01a70016c00b400e7062f0039c1b2400e706370039c18ac0c49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1781e48005e078e0017816a8005e0586001781668005e00020017814a8005e051e001780168005e0156001780118005e00220017800d8005e003a001780098005e0016001781488005e0e1e001783868005e0dc6001783708005e0cae001781648005e05a6001781cd8005e042a001781108005e0432001780ac8005e10420017843e8005e008e001783158005e00b6001782e58005e0b9a001783a48005e0b8e001782e08005e05ba0017837a8005e0dee0017837c8005e0b6a001783928005e0486001782d38005e0d760017800b801360b32004d82c5801360afa004d802e801361126004d82768013609f6004d827a801360f66004d821f801360c2a004d835b80136000a004d830c801360316) (ReplayFast.packedGroup 2 0x5e0e0e001784288005e0a76001782a48005e0aaa0017836b8005e0aba001782b08005e0ada001782bd8005e0b12001782cb8005e0b4a001782d98005e0b7e001783a38005e0eba001783858005e079a001783a78005e0f16001782fd8005e0bfe001783058005e0eea001783c78005e1092))))
def a9 : List (Nat × Nat) := [(3,0x6082c412608002080f0070020), (6,0x1820b104e824c08201c), (9,0xc1058824c082021), (11,0x39019c0c1058824c102071027810404401d), (14,0xc1058824c08203d), (22,0x10007802f81700ac049820408202c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e30003c1b84000f06d30003c1b3c000f00df0003c0374000f00e10003c10dc000f048d0003c08fc000f02410003c0bec000f0381011340016003a000580098001600020005814a8001600620005800f800160bd2000582ee8001610a20005829d800160e1e000581668001605860005816a80016000e0005800280026001a0009822c8002608ae0009822e8002608b600098413800260a8e0009830f800260c820009810a8002604420009810e8002604320009840e8002603ea000983b18002610420009822a8002608be00098230800260c2e000982b7800260c7a0009801e800260c46000982be800260c6a000981e68002608a200098316800260b16000983a780026113e000982cc800260ba2000982d3800260e92000982e0816d2000b02d50002c0b0c000b02cd0002c0004000b02950002c0a3c000b00130002c0074000b00070002c00b4000b02910002c02ac000b06e70002c1b84000b02c90002c0b4c000b038b0002c0024000b07270002c1ca4000b072b0002c1cb4000b08890002c1004000b05030002c121c000b02a70002c21a4000b00110002c0854000b02210002c0874000b02190002c12fc000b08210002c13dc000b05070002c1424000b035f0002c1e64000b07950002c0d44000b03a70002c136c000b03a50002c0be4000b03490002c2094000b04430002c1334000b004f0002c0014001700330005c00bc00750009800980026003a00098003800260016000980008002605220009814780026052a000980558002610a20009829d800260a92000982aa800260dae00098166800260592000981618002605aa00098169800260736000980048005e004e0017800b8011e008e004d8239801360042004d82ae801360e8e004d82b0801360b7e004d82b6801360b66004d82bd801360b4a004d82cb81622008f06d30023c1b3c008f06d70023c1c3c008f00090023c0e6c008f02d30023c0b54008f02c30023c0b24008f02cd0023c02ac008f00010023c0a54008f028f0023c0a44008f000b0023c004c008f001d0023c001c008f00270023c005c008f03cb0023c1d3c008f08130023c1c94008f03c70023c0f24008f02db0023c1f1c008f07070023c1bc4008f08690023c0184008f00410023c00b4008f00110023c1f7c008f038b0023c0854008f02210023c0874008f02190023c2084008f00470026c120c009b04ff0026c13f4009b03310026c0d4c009b07ed0026c0db4009b03610026c0bb4009b03490026c0ed4009b03430026c21ac009b04c90026c12f4009b00cd0026c01b4009b00c900654011e0da6004783678011e0dae004783878011e0796004783a78011e1026004783928011e078e004781e48011e05b6004783e38011e0e0e004783788011e0fba004783fb8011e0616004781828011e05e6004781c2821e2004f04030013c0854004f02210013c0874004f02190013c2084004f03fd0013c101c004f003d02044005e10d2001780168005e0dc6001783708005e00220017800c8005e002e002780138011e0f3e004783d08011e02b2004781c08011e0912004780028011e04820444800bc21a4002f06e7000bc1b84002f0391000bc011c002f0215000bc0884002f021d000bc0864002f0821000bc21e4002f00170026c01b4009b02a50026c12f4009b003d02614011e0722004783738011e0dc2004782448011e00da0047815281302004f00a70013c022c004f00590013c21a4004f00190013c00b4004f00110013c0e34004f08510013c14ec004f05490013c1554004f070f0013c1c1c004f06e70013c1b94004f06d70013c027c004f00a50013c1afc004f066f0013c0e5c004f061f0013c1574004f05610013c15b4004f057b0013c1624004f05970013c1694004f05b30013c16fc004f07470013c1d74004f00270023c18e4008f050b0023c1904008f07630023c18fc008f06310023c18a4008f06230023c185c008f08190023c0154008f00410023c0ac409b9002784348009e0dc6002783708009e042a002781108009e043a0027810c8009e037e002784108009e10f20027800b8009e0102002781c08009e000a002781208009e088e0027801e810fa002f0483000bc00f409190009816a800260586000981668002600020009814a80026051e0009800980026003a0009800380026005a00098148800260156000981648002605a6000981cd8002600460009800880026002e00098326800260cd6000983378002608da0009823980026014a000980ac80026014e000980048009e070a0027800c80092002f03cd000bc1d3c002f03c9000bc0f1c002f02d5000bc0b0c002f02cd000bc0004002f0295000bc0a3c002f0013000bc0074002f0007000bc00b4002f00ab000bc008c002f0011000bc0a44002f0031000bc007c002f0851000bc14ec002f0549000bc1554002f06e3000bc1b84002f06d7000bc1b4c002f06cf000bc0b24002f02d3000bc0e6c002f055d000bc1584002f056d000bc15ec002f0589000bc165c002f05a5000bc16cc002f05bf000bc1d1c002f05c9000bc005c004f00210013c1794004f08970013c1394004f047f0013c17ac004f061f0013c1764004f05db0013c00e4004f05cb0013c1734004f07490013c1704004f05b50013c169c004f05990013c2254004f058b0013c15f4004f056f0013c1594004f05570013c152c004f053f0013c21dc004f00050013c009c008f05c70023c1bac008f02dd0023c175c008f06250023c056c008f01ad0023c0654008f06c90023c1b140339002783428009e0d12002780138011e01160080800bc2144002f053b000bc1524002f0555000bc1b5c002f055d000bc1584002f056d000bc15ec002f0589000bc165c002f05a5000bc16cc002f05bf000bc1d1c002f03cd000bc1d3c002f0001000bc0a54002f070f000bc1c2c002f078b000bc17ec002f00170023c18e4008f05010023c142c008f08850023c187c008f06410023c227c008f07630023c21fc008f063f0023c185c008f06310023c18a40c45) (ReplayFast.packedGroup 4 0x1382a58004e0aae001382b28004e0ade001382be8004e0b16001382ce8004e0b56001382db8004e0b86001383a58004e0baa001382e78004e0bba001382f78004e0856001382148004e0c82001383b18004e0c7a0013831a8004e08460013830f8004e0bd2001382fb8004e0c02001383068004e0c2e001383118004e0c5a0013842f8004e113e001383a78004e079a001384008004e07a6001382898004e0a2a001382e98004e0e9a001382e28004e0b76001382d78004e0b42001382c78004e0b02001382b98004e0ace001382ac8004e0a9e001382a08004e0a6e001382958004e0a3e0013828d8004e0a32001382908004e0c0e001383098004e0ef6001381e28004e0786001381618004e058e0013815e8004e0fd20013820c8004e084e001380628004e0f0200568008c0f14002303c30008c0dbc002302c701b3400360572000d81a680d9a001700190005c00540f3d00038001800a2000f06110003c17c4000f067d0003c17dc000f018f0003c1804000f06070003c1adc000f061303c6400160dd200058396800160722025c8000c0b34000302c90000c0b4c000306cf0000c1b5c000306e10000c1b9c000300ab0000c0004000b028f0002c0a44000b00050003c001c001700090005c0a8c001702a50005c1cac00170391012e40026000e00098371800260dc200098369800260d9e0009823c8002601c6000980728002608720009826180026047e000981208002605f6000981c08089a000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1382fc8004e0bda001382f08004e0b2a001382088004e0826001382ae8004e07e6001381f88004e0a5e001382928004e07aa001383d58004e0a4e001382998004e0a7a) (ReplayFast.packedGroup 0 0x13820f8004e083a001382f88004e084a001383d18004e0c36001383088004e0c0a))))
def a10 : List (Nat × Nat) := [(0,0x6082c4126041), (1,0x1100480140060029010004401c007), (2,0x5602a014a084), (3,0x1bc0d620d403501980c80540260120044004), (4,0x5c02d01500a00498240082039), (5,0x110028013c09a030016808003e011), (6,0x7f83e81dc0e706f030416e07e), (8,0x7041fe0fa07b03b81bc07e), (9,0x9703fc1d00d005f82d012006601f00d002000b)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4130009c1574002705950009c107c0027041d0009c17c4002704250009c1e8c0027061b0009c1844002706050009c17e4002705ed0009c1784002705d30009c1d34002705c50009c16ec002705af0009c16840027058f0009c1604002705730009c159c002705590009c153c002705410009c14dc0027052b0009c14840027051f0009c146c002707ab0009c149c002705330009c14f40027054b0009c155c002705650009c15bc0027057d0009c162c0027059d0009c16ac002705b70009c170c0027074b0009c1754002705cf0009c1774002705ef0009c10ac002704290009c1904002707630009c18f4002706350009c108c0027061f0009c17a4002705f70009c18040027060d0009c185c002706230009c18b40027085f0009c181c002706130009c1dec002703c50009c0af4002704190009c1e04002705bd0009c0adc002705b10009c0ae40027041b0009c0afc0027040f0009c0e7c0027089f0009c1d3c002703cd0009c0bac002706b90009c0d2c0027072f0009c1c44002705fb0009c0b9c002701810009c00dc0027051d0009c011400270013000bc02ec00a1000f81f98003e0826000f820f8003e084a000f82158003e0862000f800a8003e083a000f82f88003e0f46000f830d8003e0c22000f83028003e0bf2000f82f68003e0bc2000f82ca8003e0822000f82ae8003e07e2000f82978003e0a4a000f81ea8003e0f56000f82938003e0a66000f829e8003e0a96000f82ab8003e0aca000f82b78003e0afa000f82c58003e0b3a000f82d58003e0b6e000f82e18003e0e96000f82ea8003e0b9e000f82ee8003e0bde000f82148003e0c82000f83b18003e0c7a000f831a8003e0846000f830f8003e0bd2000f82fb8003e0c02000f83068003e0c2e000f83118003e0c5a000f842f8003e113e000f83a78003e079a000f81778003e1002000f800780daa002b0741000ac1c6c002b0725000ac0d2c0e21000f820f8003e083a000f82f88003e084a000f83d18003e0c36000f83088003e0c0a000f82fc8003e0bda000f82f08003e0b2a000f82088003e0826000f82ae8003e07e6000f81f88003e0a5e000f82928003e07aa000f83d58003e0a4e000f82998003e0a7a000f82a58003e0aae000f82b28003e0ade000f82be8003e0b16000f82ce8003e0b56000f82db8003e0b86000f83a58003e0baa000f82e78003e0bba000f82f78003e0856000f82148003e0c82000f83b18003e0c7a000f831a8003e0846000f830f8003e0bd2000f82fb8003e0c02000f83068003e0c2e000f83118003e0c5a000f842f8003e113e000f83a78003e079a000f809f8003e0862000f83148003e0c62000f831d8003e0c86000f83238003e0ece000f83b28003e0c6e000f81e98003e0a26000f828a8003e0a32000f82e98003e0e9a000f82e28003e0b76000f82d78003e0b42000f82c78003e0b02000f82b98003e0ace000f82ac8003e0a9e000f82a08003e0a6e000f82958003e0a42000f83038003e0c26000f83bd8003e078a000f81e18003e0bc6000f82c18003e0782000f816a8003e06ee000f81ba8003e0596000f81b88003e06e6000f82108003e084e000f83248003e0c8a000f80aa8003e103e000f800a8003e0e4a000f83128003e05ca000f83a28003e05d2000f839e8003e05c6000f80c98003e0c12000f828e8003e0bae000f80b58003e0352000f83b78003e03ae000f80a08003e0706000f80078005e04f60578800ac10ac002b0429000ac1904002b0763000ac18f4002b0635000ac1094002b0423000ac187c002b041f000ac1074002b05f1000ac1654002b0411000ac104c002b055d000ac0fcc002b03f1000ac14bc002b0525000ac0f54002b07ab000ac149c002b0533000ac14f4002b054b000ac155c002b0565000ac15bc002b057d000ac162c002b059d000ac16ac002b05b7000ac170c002b074b000ac173c002b05dd000ac17a4002b05f7000ac1804002b060d000ac185c002b0623000ac18b4002b0629000ac18dc002b07a3000ac186c002b0611000ac1814002b05f9000ac17b4002b05e1000ac1754002b05ef000ac217c002b03d3000ac181c002b0613000ac1dec002b03c5000ac10c4002b0375000ac109c002b081f000ac0ddc002b0421000ac0554002b0631000ac18ec002b0643000ac1d94002b0373000ac1914002b0647000ac1d9c002b0371000ac1924002b0363000ac0f0c002b02d5000ac0f04002b089f000ac1d3c002b03cd000ac0bac002b02f1000ac0bbc002b0801000ac144c002b0515000ac1464002b05d3000ac1d34002b05c5000ac16ec002b05af000ac1684002b058f000ac1604002b0573000ac159c002b0559000ac153c002b0541000ac14dc002b052b000ac1484002b05e3000ac1644002b06b9000ac1c8c002b034b000ac0034002b072f000ac1cd4002b062f000ac1c44002b05fb000ac106c002b07d9000ac068c002b02e7000ac0b84002b0101000ac0314002b01c5000ac1474002b05d7000ac107c002b041d000ac17c4002b0425000ac1e8c002b061b000ac1844002b0605000ac17e4002b05ed000ac1784002b0595000ac1044002b0413000ac1574002b03f3000ac0fc4002b052f000ac1494002b03d5000ac1eac002b0527000ac14cc002b053d000ac152c002b0557000ac1594002b056f000ac15f4002b058b000ac1674002b05ab000ac16dc002b05c3000ac1d2c002b05d5000ac173c002b05dd000ac17bc002b042b000ac10a4002b0641000ac1d8c002b063d000ac18d4002b0423000ac187c002b05e9000ac17dc002b0601000ac1834002b0617000ac188c002b062d000ac217c002b089f000ac1d3c002b03cd000ac10c4002b0801000ac18a4002b0631000ac18ec002b0643000ac191c002b064b000ac1da4002b0767000ac0f4c002b0607000ac184c002b077b000ac0f14002b03c3000ac074c002b01d9000ac004c002b0797000ac0dac002b0421000ac0dc4002b0163000ac05dc002b0649000ac05bc002b014f000ac087c030d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1382088004e0826001382ae8004e07e6001381f88004e0a5e001382928004e07aa001383d58004e0a4e001382998004e0a7a001382a58004e0aae001382b28004e0ade001382be8004e0b16001382ce8004e0b56001382db8004e0b86001383a58004e0baa001382e78004e0bba001382f78004e0856001382148004e0c82001383b18004e0c7a0013831a8004e08460013830f8004e0bd2001382fb8004e0c02001383068004e0c2e001383118004e0c5a0013842f8004e113e001383a78004e079a001381758004e0862001384008004e0c52001383188004e0c76001383218004e0eca0013831f8004e0c6e001381e98004e0a260013828a8004e0ba6001383a68004e0b8a001382dd8004e0b5e001382d08004e0b1e001382c08004e0ae6001382b38004e0ab2001382a78004e0a820013829b8004e0a560013828f8004e0a360013828c8004e0a42001383038004e0c26001383bd8004e078a001381e18004e0bc6001382de8004e001e001381cf8004e0586001381638004e057a0013815c8004e056e0013820c8004e0836001382d88004e0f020013840d8004e0026001783928005e0c4a001781728005e05d20017839e8005e00f6001783888005e0a3a0017841b8005e068e0017804b8005e0766001784198005e018a001783228005e015a001780c98005e043a001780e98070a002703d30009c0f54002705130009c1454002705190009c1494002703f30009c0fc40027052f0009c10440027) (ReplayFast.packedGroup 1 0x13820f8004e083a001382f88004e084a001383d18004e0c36001383088004e0c0a001382fc8004e0bda001382f08004e0b2a))))
def a11 : List (Nat × Nat) := [(7,0x7b832c17c0b404801f8068010), (9,0x3dc1960b404801f8068010), (10,0xff07d83dc1e40e406a032c144092)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf83a58003e0baa000f82e78003e0bba000f82f78003e0852000f83208003e0ec6000f831e8003e0c6a000f82118003e0c3e000f82f48003e0bee000f83008003e0c1a000f830b8003e0c46000f83168003e10be000f844f8003e0e9e000f81e68003e0032000f84008003e077e000f83148003e0c62000f831d8003e0c86000f83238003e0ece000f83b28003e0c6e000f81e98003e0c0e000f83098003e0ef6000f81e28003e0786000f82e98003e0e9a000f82e28003e0b76000f82d78003e0b42000f82c78003e0b02000f82ba8003e0b22000f81e08003e05aa000f81bb8003e06ea000f81638003e05a2000f81b88003e06e6000f82108003e084e000f83248003e0c8a000f80aa8003e103e000f800b8003e0022000f80078007e003e002f834e800be0e12002f82fd800be02c6002f80bb800be005a002f80ec800be030e002f83d7800be074e002f80b8800be00c6002f817f800be081a002f81228103a005b03b70016c0f14005b03c30016c00a4005b01c30016c009c005b011b0016c07ac0309002981d6800a60336002980c9800a60332002982b5800a60c4a002982e3800a60e460029839a800a60e6600298317800a604d6002980d1800a6044a0029837d800a6038a002983b0800a605ea00298062800a6046205868013c0f14004f03c30013c078c004f011700e14007e0846001f82088007e0852001f81e98007e083a001f82128007e0f46001f830d8007e0c22001f820f8007e0be2001f82ca8007e0826001f82ae8007e07e6001f81f88007e0a5e001f82928007e07aa001f83d58007e0a4e001f82998007e0a7a001f82a58007e0aae001f82b28007e0ade001f82be8007e0b16001f82ce8007e0b56001f82db8007e0b86001f83a58007e0b9e001f82ee8007e0bd2001f82fb8007e0c0e001f83028007e0bf2001f82f78007e0c02001f83098007e0ef6001f81df8007e0bda001f82f08007e0baa001f82158007e0c82001f83b18007e0c7a001f831a8007e0c3e001f83068007e0c2e001f83118007e0c5a001f842f8007e113e001f83a78007e079a001f84008007e002e001f800c8007e0022001f81db8007e0c52001f831b8007e078a001f81ba8007e084e001f840f8007e06ee001f82108007e02aa001f83188007e0c76001f83218007e0eca001f81b98007e0c8a001f83238007e0ece001f81b88007e0c92001f81e18007e05a2001f81638007e05ae001f81e08007e0bc6001f83888007e0c12001f83898007e0e2e001f81a78007e0696001f80b98007e02da001f820d8007e0c4a001f806d8007e0326001f800f8009e03b2002780f58009e0ede002780f18009e0bae002780b28009e0dd605c6800fc1084003f0423000fc1044003f0429000fc0f4c003f041d000fc1094003f07a3000fc186c003f0611000fc107c003f05f1000fc1654003f0413000fc1574003f03f3000fc0fc4003f052f000fc1494003f03d5000fc1eac003f0527000fc14cc003f053d000fc152c003f0557000fc1594003f056f000fc15f4003f058b000fc1674003f05ab000fc16dc003f05c3000fc1d2c003f05cf000fc1774003f05e9000fc17dc003f0607000fc1814003f05f9000fc17bc003f0601000fc184c003f077b000fc0f0c003f05ed000fc1784003f05d3000fc1d34003f05c5000fc16ec003f05af000fc1684003f058f000fc1604003f0573000fc159c003f0559000fc153c003f0543000fc1754003f0187000fc1eb4003f0165000fc059c003f0063000fc019c003f05c7000fc14e4003f040f000fc094c003f040d000fc08f4003f022303df4006606260019818781c42002f042b000bc10a4002f0641000bc1d8c002f063d000bc18d4002f0425000bc108c002f061f000bc107c002f041d000bc17c4002f0595000bc1044002f0413000bc1574002f03f3000bc0fc4002f052f000bc1494002f03d5000bc1eac002f0527000bc14cc002f053d000bc152c002f0557000bc1594002f056f000bc15f4002f058b000bc1674002f05ab000bc16dc002f05c3000bc1d2c002f05cf000bc1774002f05e9000bc17dc002f0601000bc1834002f0617000bc188c002f062d000bc18a4002f0637000bc1e8c002f061b000bc1844002f0605000bc17e4002f05ed000bc1784002f05d5000bc17bc002f085f000bc0f4c002f0607000bc184c002f077b000bc0f14002f0375000bc109c002f081f000bc0ddc002f0421000bc0554002f0631000bc18ec002f0643000bc1d94002f0373000bc1914002f0647000bc1d9c002f0371000bc1924002f03c3000bc0b2c002f02c7000bc0b5c002f02d5000bc0f04002f089f000bc1d3c002f03cd000bc2004002f05d3000bc1d34002f05c5000bc16ec002f05af000bc1684002f058f000bc1604002f0573000bc159c002f0559000bc153c002f0543000bc178c002f0575000bc160c002f0591000bc16f4002f0365000bc0d8c002f0019000bc1824002f0709000bc1c74002f0719000bc0d64002f05fb000bc005c003f0163000fc05dc003f01d9000fc061c003f07af000fc05bc003f0171000fc018c003f006b000fc175c003f040d000fc103c003f0253000fc14e4003f024b000fc08ec003f022903b04006602e60018800bc1c94002f062f000bc1ae4002f01a3000bc0724002f0017000fc0664003f02d902e34006607760019840f8006602aa0019844f800660e9e001981e6800660d2e001980b6800660bf60019800c8007e0c5e001f83918007e0e76001f81ad8007e0e86001f83128007e0b62001f80c98007e01e2001f800e8007e0386001f83bc8007e0ede001f80628007e0af2001f82eb8007e0b0e001f813d8007e0456001f81468007e0512001f836d81d82003b016d000ec0764003b01fb000ec061c003b077d000ec0594003b05d7000ec1bac0b8d00198357800660346001983128006605be0019800b8006603b2001980fd800660f5a0019808a807ca002f01c5000bc0724002f00c5000bc031c002f03ad000bc161c002f056b000bc09840639) (ReplayFast.packedGroup 4 0x2d82ea800b60bde002d842f800b6103e002d844f800b60e9e002d81e6800b60bc6002d8419800b60766002d81db800b6001e002d800c800b61002002d81df800b607a6002d8303800b60c26002d83bd800b6078a002d81e1800b603b2002d80f5800b6004e002d80c9800b60332002d8312800b60b8e002d8391800b60696002d8375800b60c5e002d8388800b60bae002d81aa800b6034a002d81b5800b6038a002d815e800b6018a0418800bc0ee4002f03c3000bc0884002f03ab000bc20cc002f03b3000bc0edc002f03bf000bc0f14002f03bd000bc005c005b01d90016c07ac005b01f90016c1de4005b00270016c15e4005b019b0016c064c005b01990016c15ac005b06250016c171c005b02970016c1c8c005b06eb0016c00b4005f062f0017c175c005f02c10017c068c005f016f0017c0dac005f01c50017c0eec005f011300f94007e02e6001f80bb8007e0c12001f8384817ea002f03b9000bc0884002f03ab000bc061c002f07af000bc05bc002f0119000bc046c002f05d7000bc216c002f06eb02e34003e07e6000f820f8003e0856000f820e8003e0be2000f82128003e0f46000f830d8003e0c22000f83028003e0bf2000f82f68003e0bc2000f82ca8003e0822000f82098003e0aba000f81f88003e0a5e000f82928003e07aa000f83d58003e0a4e000f82998003e0a7a000f82a58003e0aae000f82b28003e0ade000f82be8003e0b16000f82ce8003e0b56000f82db8003e0b86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8293800b60a66002d829e800b60a96002d82ab800b60aca002d82b7800b60afa002d82c5800b60b3a002d82d5800b60b6e002d82e1800b60e96002d82e7800b60bba002d82f4800b60bee002d8300800b60c1a002d830b800b60c46002d8316800b60c52002d831b800b60f46002d830d800b60c22002d8302800b60bf2002d82f6800b60bc2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d8212800b60846002d830f800b6083e002d820e800b60be2002d82ca800b60822002d8209800b60aba002d81f9800b607e2002d8297800b60a4a002d81ea800b60f56) (ReplayFast.packedGroup 0 0xb60772002d8215800b60852002d8320800b60ec6002d831e800b60c6a))))))
def a12 : List (Nat × Nat) := [(7,0x2020ff05a0240068010), (11,0x26a133093049022e11608a038210007f83dc1dc0de067832814409204201f40f207103701840bc058), (12,0x1fe0f206f835019e092), (14,0x93049017107e038010007d03d01e40e206102f016c0a003c), (15,0x25a12b01840be04f), (19,0x1c10bc05c01f00f004001e40ec07103701a00b0050), (20,0x26a133092045c2280b803dc1e00ee06f033c1940b8058028812408404001f40f207103701a40a0041), (22,0xb083fc1fa0f705a02401000790388160068010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d800e800b60c8a002d810e800b60fba002d831b800b6103e002d82f1800b61066002d81d9800b6077e002d8009800b60032002d8400800b60c8e002d83b3800b60a26002d828a800b60ba6002d83a6800b60b8a002d82dd800b60b5e002d82d0800b60b1e002d82c0800b60ae6002d82b3800b60ab2002d82a7800b60a82002d829b800b60a56002d828f800b60a36002d828c800b60a42002d82ba800b60b22002d82de800b6073e002d8161800b60582002d8162800b6057a002d815c800b6056e002d818c800b60fa2002d820c800b60836002d82d8800b60e26002d83c0800b6018a002d8388800b60f26002d8180800b603a6002d8324800b6005201c2800ec1f74003b0019000ec0d14003b0347000ec1c94003b0711000ec1fac003b02c5000ec1f3c003b07d1000ec0bdc0de1001782158005e0852001783208005e0ec60017831e8005e0c6a001782128005e08460017830f8005e083e0017820e8005e0be2001782ca8005e0822001782098005e0aba001781f98005e07e2001782978005e0a4a001781ea8005e0f56001782938005e0a660017829e8005e0a96001782ab8005e0aca001782b78005e0afa001782c58005e0b3a001782d58005e0b6e001782e18005e0e96001782e78005e0bba001782f48005e0bee001783008005e0c1a0017830b8005e0c46001783168005e0c520017831b8005e0f460017830d8005e0c22001783028005e0bf2001782f68005e0bc2001782ea8005e0bde0017842f8005e103e001780078005e113e001783a78005e079a0017800c8005e07a6001782898005e0a2a001782e98005e0e9a001782e28005e0b76001782d78005e0b42001782c78005e0b02001782b98005e0ace001782ac8005e0a9e001782a08005e0a6e001782958005e0a3e0017828d8005e0a32001782908005e0c0e001783098005e0ef6001781e28005e0786001782de8005e003e0017800b80076085a001d81a2800760692001d81a3800760e4a001d820d800760e22001d82fd800760fd6001d81cf80076057a001d815f80076056e001d820c80076081e001d82d8800760f02001d80628007600c6001d801b800760f26001d805d8014a002f0425000bc1e8c002f061b000bc1844002f041f000bc1074002f05f1000bc1654002f0411000bc104c002f055d000bc0fcc002f03f1000bc14bc002f0525000bc0f54002f07ab000bc149c002f0533000bc14f4002f054b000bc155c002f0565000bc15bc002f057d000bc162c002f059d000bc16ac002f05b7000bc170c002f074b000bc173c002f05dd000bc17a4002f05f7000bc181c002f0601000bc184c002f0605000bc17e4002f05ed000bc1784002f05d5000bc17bc002f042b000bc10a4002f0641000bc1d8c002f063d000bc18d4002f0423000bc187c002f060d000bc185c002f0623000bc18b4002f085f000bc007c002f03d3000bc1dec002f03c3000bc0884002f03ab000bc18a4002f0637000bc207c002f089f000bc1d3c002f03cd000bc178c002f0833000bc0ecc002f03b7000bc003c002f0019000bc2004002f03bf000bc18c4002f063b000bc190c002f0647000bc1d9c002f05d3000bc1d34002f05c5000bc16f4002f0017000ec0e94003b0165000ec059c003b0163000ec171c003b05fb000ec1bac003b0709000ec1c5c003b034f000ec0d2c003b05d7000ec1824003b041b000ec1c94003b0625000ec036c003b0193000ec00b4003b036b000ec1fb4003b07ff000ec0eec003b0649000ec16c4003b076f000ec03c40039002d820d800b607e6002d81f8800b60a5e002d8292800b607aa002d83d5800b60a4e002d8299800b60822002d8209800b60aba002d82ca800b6083e002d820e800b60be2002d8212800b60f46002d830d800b60c22002d8302800b60bf2002d82f6800b60bc2002d82e9800b60e9a002d82e2800b60b76002d82d7800b60b42002d82c7800b60b02002d82b9800b60ace002d82ac800b60a9e002d82a1800b60a72002d829e800b60a96002d82ab800b60aca002d82b7800b60afa002d82c5800b60b3a002d82d5800b60b6e002d82e1800b60e96002d82ea800b60b9e002d82ee800b60bde002d8215800b60852002d8320800b60ec6002d831e800b60c6a002d8211800b60c3e002d82f4800b60bee002d8300800b60c1a002d830b800b60c46002d8316800b610be002d81e9800b60a26002d828a800b60a82002d829b800b60a56002d828f800b60a36002d828c800b60a42002d8303800b60c26002d83bd800b6078a002d81e1800b60b7a002d81cf800b60582002d8162800b6057a002d815f800b6056e002d811e800b60832002d8207800b60b62002d8111800b60f02002d803d800b60092002d828b800b6006a0814800bc0ee4002f0425000bc1e8c002f061b000bc1844002f041f000bc1074002f05f1000bc1654002f0411000bc104c002f055d000bc0fcc002f03f1000bc14bc002f0525000bc0f54002f07ab000bc149c002f0533000bc14f4002f054b000bc155c002f0565000bc15bc002f057d000bc162c002f059d000bc16ac002f05b7000bc170c002f074b000bc173c002f05dd000bc17a4002f05f7000bc181c002f0601000bc184c002f0605000bc17e4002f05ed000bc1784002f05d5000bc17bc002f042b000bc10a4002f0641000bc1d8c002f063d000bc18d4002f0423000bc187c002f060d000bc185c002f0623000bc18b4002f085f000bc007c002f03d3000bc1dec002f03c3000bc0884002f03ab000bc18a4002f0637000bc207c002f089f000bc1d3c002f03cd000bc178c002f0833000bc0efc002f0013000bc0edc002f000f000bc0064002f0801000bc0f14002f05d3000bc1d34002f05c5000bc16ec002f05af000bc1684002f058f000bc1604002f0575000bc160c002f0591000bc005c005b042f0016c00b4005f01870017c1ebc005f01190017c046c005f00630017c216c005f040f0017c171c005f02bf0017c1bac005f036b0017c175c005f03550017c05ac0c11) (ReplayFast.packedGroup 4 0x81f0014c178c005308330014c0ecc005300130014c1d9c005305d30014c1d34005305c50014c16ec005305af0014c16840053058f0014c1604005305730014c159c005305590014c1544005305750014c1644005305bd0014c1c24005307eb0014c0d74005307190014c0d54005305fb0014c1c94005305b10014c1f540053031b0014c19240053034d0014c1ccc005302d30014c0b3c005302590014c095c0053025b0014c0e940053041b0014c0bd4005305470014c103c005302fd0014c03ec005303850014c0104005300370014c0604005306eb0014c0144005305d70014c07340053002903b7400b60846002d8208800b60852002d81e9800b6083a002d8212800b60f46002d830d800b60c22002d820f800b60be2002d82ca800b60826002d82ae800b607e6002d81f8800b60a5e002d8292800b607aa002d83d5800b60a4e002d8299800b60a7a002d82a5800b60aae002d82b2800b60ade002d82be800b60b16002d82ce800b60b56002d82db800b60b86002d83a5800b60b9e002d82ee800b60bd2002d82fb800b60c0e002d8302800b60bf2002d82f7800b60c02002d8309800b60ef6002d81e1800b60856002d8320800b60c3e002d8306800b60c2e002d8311800b60c52002d8318800b60c76002d8321800b60eca002d81e2800b60bda002d82f0800b60baa002d83b1800b60c7a002d831a800b60c5a002d842f800b6113e002d83a7800b6079a002d8007800b6002e002d830e800b60c2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x57d0014c162c0053059d0014c16ac005305b70014c170c0053074b0014c173c005305dd0014c17a4005305f70014c18040053060d0014c1874005300170014c1854005304230014c10a4005303d30014c186c005306110014c181c005306050014c17e4005305ef0014c184c0053077b0014c0f14005305ed0014c1784005305d50014c10ac005306410014c1d8c0053063d0014c18d40053061f0014c185c005306230014c18b40053085f0014c227c0053074f0014c0f34005308010014c18a4005306310014c18ec005306430014c191c0053064b0014c1da4005300190014c0efc0053002d0014c1e5c005303c30014c1d940053000f0014c0074005306450014c0874005307dd0014c18dc0053) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4110014c104c0053055d0014c0fcc005303f10014c14bc005305250014c0f54005307ab0014c149c005305330014c14f40053054b0014c155c005305650014c15bc0053) (ReplayFast.packedGroup 0 0x5304250014c1e8c0053041f0014c1074005305f10014c16540053))))))
def a13 : List (Nat × Nat) := [(11,0x7f83dc1680900388184068010), (14,0x4001fe0f907b83c81c80e106a033c1820a204902100c0041), (20,0x7f83dc1b60b404801c4068010), (22,0x7f83dc17e0b404801c4068010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1382118004e0c3e001382f48004e0bee001383008004e0c1a0013830b8004e0c46001383168004e10be0013844f8004e0e9e001381e68004e0032001384008004e077e001383148004e0c620013831f8004e0c6e001381e98004e0a260013828a8004e0ba6001383a68004e0b8a001382dd8004e0b5e001382d08004e0b1e001382c08004e0ae6001382b38004e0ab2001382a78004e0a820013829b8004e0a560013828f8004e0a360013828c8004e0a42001383038004e0c26001383bd8004e078a001381e18004e076e001380098005e0c72001784058005e003a001781b58005e0776001780138005e07360017814a8005e053e0017814d8005e08320017820a8005e082e001783c08005e10360017800b800a60682002981d7800a60e7600298392800a60c5e002981a5800a6069a00298049800a60bf60029820d800a6020200298037800a601b200298057800a61022002980d0800a60f4e0029809d8067a002f041f000bc1074002f05f1000bc1094002f07a3000bc186c002f0611000bc1814002f05f9000bc17b4002f05e1000bc1654002f0411000bc104c002f055d000bc0fcc002f03f1000bc14bc002f0525000bc0f54002f07ab000bc149c002f0533000bc14f4002f054b000bc155c002f0565000bc15bc002f057d000bc162c002f059d000bc16ac002f05b7000bc170c002f074b000bc1754002f05cf000bc1774002f05ef000bc10ac002f0429000bc1904002f0763000bc18f4002f0635000bc108c002f061f000bc17a4002f05f7000bc1804002f060d000bc185c002f0623000bc18b4002f085f000bc18a4002f0637000bc0f4c002f0607000bc184c002f077b000bc0f14002f0631000bc18fc002f0013000bc18e4002f089f000bc1d3c002f03cd000bc2004002f000f000bc202c002f03bf000bc0064002f001d000bc0dac002f0027000bc0a54002f0419000bc206c002f029b000bc105c002f029f000bc1054002f03c3000bc0b34002f02d3000bc0e6c002f061d000bc18ec002f0643000bc191c002f064b000bc1da4002f00170014c1d9c005305d30014c1d34005305c50014c16ec005305af0014c16840053058f0014c1604005305730014c159c005305590014c153c005305430014c16f4005303ad0014c1cbc005307250014c1fb4005307eb0014c0d6c005306490014c1c44005305b10014c086c005300f10014c1c4c005307170014c0d1c0053034f0014c03f40053008f0014c0ca40053041b0014c1f8c005306ff0014c01ac0053023d029c4009e0c720027841b8009e0fd20027839d8009e0e5e0724800ec0f54003b03f3000ec104c003b041f000ec1094003b042b000ec1e8c003b041d000ec17c4003b0595000ec1044003b055d000ec0fc4003b052f000ec1494003b07ab000ec149c003b0533000ec14f4003b054b000ec155c003b0565000ec15bc003b057d000ec162c003b059d000ec16ac003b05b7000ec170c003b074b000ec173c003b05dd000ec17a4003b05f7000ec1804003b060d000ec1874003b0423000ec10a4003b03d3000ec186c003b0611000ec181c003b0605000ec17e4003b05ef000ec184c003b077b000ec1904003b0763000ec187c003b0617000ec188c003b0629000ec18c4003b063f000ec17b4003b05e1000ec1754003b063d000ec18d4003b062d000ec217c003b089f000ec1d3c003b03cd000ec18ec003b0643000ec191c003b064b000ec1da4003b000f000ec004c003b0017000ec18e4003b080b000ec2004003b0767000ec18dc003b03c5000ec0f0c003b05d3000ec1d34003b05c5000ec16f4003b039f000ec0b0c003b02bd000ec0afc003b02b9000ec0adc003b0837000ec1fa4003b0419000ec103c003b041b000ec16c4003b072f000ec206c003b0063000ec1c94003b032d000ec0cac003b032f000ec1bc4003b0649000ec105c003b0327000ec086c003b00f1000ec0304003b008f000ec1f8c08290017831c8005e10160017800c8005e1002001781e28005e07860017830a8005e002e001d816180076058a001d841b800760fd2001d818c800760fa2001d8382800760dfa06f0800bc18e4002f080b000bc0064002f0801000bc0efc002f03c5000bc0f0c002f0797000bc005c003b0711000ec1fac003b0719000ec1c94003b07d5000ec1cbc003b02d303f44005e0e26001781a58005e0ee2001783928005e0e7608368009c0efc00270013000bc0edc002f000f000bc0fcc002f041f000bc10ac002f041d000bc17c4002f0425000bc1e8c002f061b000bc1844002f0605000bc17e4002f05ed000bc1784002f0595000bc1044002f0413000bc1574002f03f1000bc14bc002f0525000bc0f54002f07ab000bc149c002f0533000bc14f4002f054b000bc155c002f0565000bc15bc002f057d000bc162c002f059d000bc16ac002f05b7000bc170c002f074b000bc1754002f05cf000bc1774002f05ef000bc10a4002f0641000bc1d8c002f063d000bc18d4002f0423000bc187c002f05e9000bc17dc002f0601000bc1834002f0617000bc188c002f062d000bc217c002f089f000bc1d3c002f03cd000bc0064002f0801000bc18a4002f0631000bc18ec002f0643000bc1d94002f0637000bc0f4c002f0607000bc184c002f077b000bc0f14002f03c3000bc1874002f05d3000bc1d34002f05c5000bc16ec002f05af000bc1684002f058f000bc1604002f0573000bc159c002f0559000bc1544002f05e3000bc16f4002f03b3000bc20cc002f081f000bc005c003b0615000ec1f74003b001d0013c1914004f021d0013c00b4004f00290013c1c44004f06090013c1c4c004f034f0013c0d2c004f07150013c1ffc004f031b0013c0c5c004f041b0013c1c94004f06250013c0bd4004f05b10013c0e9c004f02590013c095c004f025b0013c03ec004f07ed0013c064c004f03850013c151c004f040f0013c102c004f03070013c010c004f017d0013c00cc004f06eb0013c0144004f05c70013c0734004f01e70013c05a4004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5bb000bc16bc002f05a1000bc163c002f0581000bc15cc002f0567000bc1564002f054f000bc1504002f0537000bc14ac002f0521000bc147c002f051b000bc1eac002f0527000bc14cc002f053d000bc152c002f0557000bc1594002f056f000bc15f4002f058b000bc1674002f05ab000bc16dc002f05c3000bc1d2c002f05d5000bc173c002f05dd000bc17bc002f042b000bc10a4002f0641000bc1d8c002f063d000bc18d4002f0423000bc187c002f05e9000bc17dc002f0601000bc1834002f0617000bc188c002f062d000bc217c002f0607000bc184c002f077b000bc0f14002f089f000bc1d3c002f03cd000bc0064002f0801000bc003c002f03bf000bc004c002f0369000bc0af4002f0419000bc1e04002f02b9000bc106c002f02bf000bc103c002f03c3000bc0b14002f039f000bc0044002f0711000bc17ec002f0719000bc0604002f0037000bc1f54002f0053000bc018c0841001380078004e07e60013820f8004e08560013820e8004e0be2001382128004e0f460013830d8004e0c22001383028004e0bf2001382f68004e0bc2001382ca8004e0822001382098004e0aba001381f88004e0a5e001382928004e07aa001383d58004e0a4e001382998004e0a7a001382a58004e0aae001382b28004e0ade001382be8004e0b16001382ce8004e0b56001382db8004e0b86001383a58004e0baa001382e78004e0bba001382f78004e0852001383208004e0ec60013831e8004e0c6a) (ReplayFast.packedGroup 2 0xbc0f4c002f03d5000bc144c002f0515000bc1464002f0525000bc0fcc002f03f1000bc14bc002f0411000bc104c002f055d000bc1654002f041f000bc1074002f05f1000bc1094002f07a3000bc186c002f0611000bc1814002f05f9000bc17b4002f05e1000bc174c002f074d000bc1714002f))))
def a14 : List (Nat × Nat) := [(9,0x1fe0f705a0240068010), (11,0x4781fe0d605a0240068010), (19,0x9c02000fb07b83c81dc0e406802c0144070)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f830b800be0c46002f8316800be0c52002f831b800be0bda002f82f0800be0baa002f842f800be0ffa002f82e9800be0e9a002f82e2800be0b76002f82d7800be0b42002f82c7800be0b02002f82b9800be0ace002f82ac800be0a9e002f82a0800be0a6e002f8295800be0732002f8017800ee015e003b803d800ee00f2003b802b81e9a005f000f0017c10c4005f04230017c1044005f04290017c0f4c005f041d0017c1094005f07a30017c186c005f06110017c107c005f05f10017c1654005f04130017c1574005f03f30017c0fc4005f052f0017c1494005f03d50017c1eac005f05270017c14cc005f053d0017c152c005f05570017c1594005f056f0017c15f4005f058b0017c1674005f05ab0017c16dc005f05c30017c1d2c005f05cf0017c1774005f05e90017c17dc005f06070017c1814005f05f90017c17bc005f06010017c184c005f077b0017c0f0c005f01050017c10ac005f06410017c1d8c005f063d0017c18d4005f061f0017c1834005f06170017c188c005f062d0017c18a4005f06370017c17b4005f05e10017c1754005f085f0017c1ff4005f076d0017c18c4005f063b0017c190c005f06470017c1d9c005f07650017c227c005f074f0017c0f34005f063f0017c0f14005f05e30017c174c005f074d0017c1714005f05bb0017c16bc005f05a10017c163c005f05810017c15d4005f05830017c0e6c005f00c50017c0474005f01170017c044c005f00c10017c030c005f06390017c15e4005f056b0017c202c005f00170017c0de4005f037f0017c0dec005f06490017c1084005f06450017c0774005f002d0017c07fc005f020d0017c083c005f001d0017c0cfc005f03af0017c0ccc005f032f0017c175c005f07770017c05bc03e5002d819b800b6066a0724800ec0eb4003b0327000ec078c003b016502e34005e0c72001780098005e0e4a0017819b8005e064607e88009c18e4002703350009c0cbc106d000f820f8003e083a000f82f88003e084a000f83d18003e0c36000f83088003e0c0a000f82fc8003e0bda000f82f08003e0b2a000f82088003e0826000f82ae8003e07e6000f81f88003e0a5e000f82928003e07aa000f83d58003e0a4e000f82998003e0a7a000f82a58003e0aae000f82b28003e0ade000f82be8003e0b16000f82ce8003e0b56000f82db8003e0b86000f83a58003e0baa000f82e78003e0bba000f82f78003e0856000f82148003e0c82000f83b18003e0c7a000f831a8003e0846000f830f8003e0bd2000f82fb8003e0c02000f83068003e0c2e000f83118003e0c5a000f842f8003e113e000f83a78003e079a000f83148003e0c62000f831f8003e0c6e000f81e98003e0a26000f828a8003e0ba6000f83a68003e0b8a000f82dd8003e0b5e000f82d08003e0b1e000f82c08003e0ae6000f82b38003e0ab2000f82a78003e0a82000f829b8003e0a56000f828f8003e0a36000f828c8003e0a42000f83038003e0c26000f83bd8003e078a000f81e18003e0aea000f82de8003e077e000f84008003e0032000f80078004e0026001780088005e06d2001781cf8005e05860017815e8005e05720017815b8005e08320017820d8005e0b62001783c08005e10360017800b800760f26001d8062800760186001d831c800760ad6001d840580076067a001d8014800760646001d839d81c92002f03d3000bc0f54002f0513000bc1454002f0519000bc1494002f03f3000bc0fc4002f052f000bc1044002f0413000bc1574002f0595000bc107c002f041d000bc17c4002f0425000bc1e8c002f061b000bc1844002f0605000bc17e4002f05ed000bc1784002f05d3000bc1d34002f05c5000bc16ec002f05af000bc1684002f058f000bc1604002f0573000bc159c002f0559000bc153c002f0541000bc14dc002f052b000bc1484002f051f000bc146c002f07ab000bc149c002f0533000bc14f4002f054b000bc155c002f0565000bc15bc002f057d000bc162c002f059d000bc16ac002f05b7000bc170c002f074b000bc1754002f05cf000bc1774002f05ef000bc10ac002f0429000bc1904002f0763000bc18f4002f0635000bc108c002f061f000bc17a4002f05f7000bc1804002f060d000bc185c002f0623000bc18b4002f085f000bc181c002f0613000bc1dec002f03c5000bc227c002f074f000bc0f34002f0019000bc2004002f000f000bc0efc002f0013000bc0da4002f02bd000bc1064002f0781000bc16f4002f02b7000bc16c4002f02b9000bc106c002f02bf000bc103c002f039f000bc02ec002f001d000bc005c005b00970016c1c24005b07a70016c1824005b00350016c05f4005b00490028400a6101607e8800ec0f4c003b03d5000ec144c003b0515000ec1464003b0525000ec0fcc003b03f1000ec14bc003b0411000ec104c003b055d000ec1654003b041f000ec1074003b05f1000ec1094003b07a3000ec186c003b0611000ec1814003b05f9000ec17b4003b05e1000ec174c003b074d000ec1714003b05bb000ec16bc003b05a1000ec163c003b0581000ec15cc003b0567000ec1564003b054f000ec1504003b0537000ec14ac003b0521000ec147c003b051b000ec1eac003b0527000ec14cc003b053d000ec152c003b0557000ec1594003b056f000ec15f4003b058b000ec1674003b05ab000ec16dc003b05c3000ec1d2c003b05d5000ec173c003b05dd000ec17bc003b042b000ec10a4003b0641000ec1d8c003b063d000ec18d4003b0423000ec187c003b05e9000ec17dc003b0601000ec1834003b0617000ec188c003b062d000ec217c003b0607000ec184c003b077b000ec0f14003b089f000ec1d3c003b03cd000ec0064003b0801000ec003c003b03bf000ec004c003b0369000ec0af4003b0419000ec1e04003b05bd000ec0adc003b05b1000ec0afc003b040f000ec0e7c003b0011000ec0eec003b03c3000ec02ec003b00ed000ec005c003b0709000ec1824003b017d000ec0124003b0055000ec045401d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3d831a800f60c5a003d842f800f6113e003d83a7800f6079a003d82e9800f60e9a003d82e2800f60b76003d82d7800f60b42003d82c8800f60b0e003d83ef800f60a26003d828a800f60b1e003d82c0800f60ae6003d82b3800f60ab2003d82a7800f60a82003d829b800f60a56003d828f800f60a36003d828b800f60726003d801d800f6042a003d831b800f60e46003d8317800f60466003d83d3800f6020a003d83fe800f60eda003d82de800f60f76003d8145800f6056a003d815d800f6072e003d82d8800f6081e003d80f8800f6008a003d8100800f60406003d8103800f600a2003d80678039a00770723001dc08cc007706d1001dc18e40077080b001dc0a54007707bb001dc0a2c007702c7001dc0ad400770397001dc1fa400770837001dc09dc00770321001dc0ccc0de1002f8007800be0862002f8211800be0822002f8214800be07a6002f820e800be084a002f83d1800be0c36002f8308800be083e002f82f8800be0b2a002f8209800be0aba002f81f9800be07e2002f8297800be0a4a002f81ea800be0f56002f8293800be0a66002f829e800be0a96002f82ab800be0aca002f82b7800be0afa002f82c5800be0b3a002f82d5800be0b6e002f82e1800be0e96002f82e7800be0bba002f82f4800be0bee002f8303800be0c0a002f82fc800be0bde002f8300800be0c26002f83bd800be0786002f8082800be0856002f8320800be0ec6002f831e800be0c6a002f830f800be0c1a) (ReplayFast.packedGroup 3 0xf60846003d8208800f60852003d81e9800f6083a003d8212800f60f46003d830d800f60c22003d820f800f60be2003d82ca800f60826003d82ae800f607e6003d81f8800f60a5e003d8292800f607aa003d83d5800f60a4e003d8299800f60a7a003d82a5800f60aae003d82b2800f60ade003d82be800f60b16003d82ce800f60b56003d82db800f60b86003d83a5800f60b9e003d82ee800f60bd2003d82fb800f60c0e003d8302800f60bf2003d82f7800f60c02003d8309800f60ef6003d81e1800f6001e003d8218800f6078a003d8215800f60c82003d83b1800f60c3e003d8306800f60c2e003d8311800f60c52003d8318800f60c7e003d82f6800f60bc2003d82ea800f60c7a))))
def a15 : List (Nat × Nat) := [(7,0xff05a0240068010), (9,0x13804001d60d006782c015a070), (11,0x9c02000f2072034019e0b005682a4144070), (14,0x9202f00f807883a415208003c81d80c2038), (20,0x10007883b81d00e406a033c160084), (22,0x1e40f1077839019e0a2), (23,0x9702d012003701a00bc02000e), (29,0x9c01dc0e7072035019e0c1057829814408704201c008202e), (30,0x39c1680b004800dc06802e013804001c006)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182ca801060826004182ae8010607e6004181f8801060a5e004182928010607aa004183d5801060a4e00418299801060a7a004182a5801060aae004182b2801060ade004182be801060b16004182ce801060b56004182db801060b86004183a5801060b9e004182ee801060bd2004182fb801060c0e00418302801060bf2004182f7801060c0200418309801060ef6004181e2801060bda004182f0801060ba6004183a6801060b8a004182dd801060b5e004182d0801060b22004182c380106057600418207801060b7a0041815a801060b6200418007801060862004181e180106020a00418215801060c82004183b1801060c7a0041831a801060c3e00418306801060c2e00418311801060c5a00418314801060c6e004182ea8010610be004183fe801060eda00418141801060082004380218011e0e46004783178011e03e2004781008011e0406004781038011e00aa0047808a803a2008704230021c1044008704290021c0f4c0087041d0021c1094008707a30021c186c008706110021c107c008705f10021c1654008704130021c1574008703f30021c0fc40087052f0021c1494008703d50021c1eac008705270021c14cc0087053d0021c152c008705570021c15940087056f0021c15f40087058b0021c1674008705ab0021c16dc008705c30021c1d2c008705cf0021c1774008705e90021c17dc008706070021c1814008705f90021c17bc008706010021c184c0087077b0021c0f14008703c30021c0b1c008702c30021c10ac008705ed0021c1784008705d50021c1904008707630021c18f4008706350021c187c0087060d0021c185c008706230021c18b40087085f0021c227c0087074f0021c0f34008707df0021c003c008704310021c0414008706290021c18dc008707fd0021c1db4008706310021c18fc008705e30021c1c94008706250021c09bc0087073f0021c077c008704170021c07fc0087020b0021c20e4008706390021c202c106d00418211801060822004182148010607a60041820e80106084a004183d1801060c360041830880106083e004182f8801060b2a00418209801060aba004181f98010607e200418297801060a4a004181ea801060f5600418293801060a660041829e801060a96004182ab801060aca004182b7801060afa004182c5801060b3a004182d5801060b6e004182e1801060e96004182e7801060bba004182f4801060bee00418303801060c0a004182fc801060bde00418300801060c26004183bd80106078a004181e180106058e00418161801060856004182f6801060bc2004182ea801060c82004183b1801060c7a0041831a801060c3e00418306801060c2e00418311801060c5a0041842f80106113e004183a780106079a004182e9801060e9a004182e2801060b76004182d7801060b42004182c8801060b0e004183ef80106001e00418218801060c5200418318801060c7e0041810a8010604220041831c80106007600418217801061016004183928010606560836801ec107c007b041d001ec17c4007b0425001ec1e8c007b061b001ec1844007b0605001ec17e4007b05ed001ec1784007b0595001ec1044007b0413001ec1574007b03f3001ec0fc4007b052f001ec1494007b03d5001ec1eac007b0527001ec14cc007b053d001ec152c007b0557001ec1594007b056f001ec15f4007b058b001ec1674007b05ab001ec16dc007b05c3001ec1d2c007b05d5001ec173c007b05dd001ec17bc007b042b001ec10a4007b0641001ec1d8c007b063d001ec18d4007b0423001ec187c007b05e9001ec17dc007b0601001ec1834007b0617001ec188c007b062d001ec217c007b089f001ec1d3c007b03cd001ec174c007b074d001ec1714007b05bb001ec16bc007b05a1001ec1644007b0587001ec0f4c007b0513001ec1454007b058f001ec1604007b0573001ec159c007b0559001ec153c007b0541001ec14dc007b052b001ec147c007b051b001ec145c007b0233001ec1e9c007b07df001ec003c007b0431001ec181c007b0613001ec1dec007b03c3001ec0414007b0629001ec18dc007b07fd001ec1db4007b0631001ec18fc007b03c5001ec15d4007b05bd001ec0e4c007b003d0020c1c94008306250020c077c008300770020c15ac008307b50020c0a44008302b50020c0aec0083028b0020c16c40083040f0020c0e5c0083026f0020c1cfc008300450020c105c008300ef0020c0104008701ff0021c0854008707cd0021c084c008706390021c0c9408590041810180106040e0041802880106019e00ea801ec0e4c007b041f001ec1074007b05f1001ec1094007b07a3001ec186c007b0611001ec1814007b05f9001ec17b4007b05e1001ec1654007b0411001ec104c007b055d001ec0fcc007b03f1001ec14bc007b0525001ec0f54007b07ab001ec149c007b0533001ec14f4007b054b001ec155c007b0565001ec15bc007b057d001ec162c007b059d001ec16ac007b05b7001ec170c007b074b001ec1754007b05cf001ec1774007b05ef001ec10ac007b0429001ec1904007b0763001ec18f4007b0635001ec108c007b061f001ec17a4007b05f7001ec1804007b060d001ec185c007b0623001ec18b4007b085f001ec227c007b074f001ec0f34007b05d3001ec1d34007b05c5001ec16ec007b05af001ec1684007b0591001ec161c007b03d3001ec144c007b0515001ec163c007b0581001ec15cc007b0567001ec1564007b054f001ec1504007b0537001ec14ac007b051f001ec146c007b0517001ec08cc007b07a7001ec1f7c007b000f001ec10c4007b0607001ec184c007b077b001ec0f0c007b0105001ec18a4007b0637001ec1ff4007b0631001ec18fc007b03c5001ec178c007b0723001ec18bc007b013b001ec00ec007b03b3001ec20cc007b0215001ec00f4008302c30020c0a3c008302850020c105c008303970020c22b4008301a70020c076c0083020b0020c067c008308590020c07bc008305fb0020c1c240c11) (ReplayFast.packedGroup 4 0x3f10020c14bc008305250020c0f54008307ab0020c149c008305330020c14f40083054b0020c155c008305650020c15bc0083057d0020c162c0083059d0020c16ac008305b70020c170c0083074b0020c1754008305cf0020c1774008305ef0020c10ac008304290020c1904008307630020c18f4008306350020c108c0083061f0020c17a4008305f70020c18040083060d0020c185c008306230020c18b40083085f0020c227c0083074f0020c0f34008305d30020c1d34008305c50020c16ec008305af0020c1684008305910020c161c008303d30020c144c008305150020c163c008305810020c15cc008305670020c15640083054f0020c1504008305370020c14ac0083051f0020c146c008305170020c08cc008307a70020c1f7c0083000f0020c10c4008306070020c184c0083077b0020c0f0c008301050020c0e74008306290020c18dc008307fd0020c1db4008306310020c18ec008306430020c191c0083064b0020c1da4008303c50020c150c008305bd0020c0b0c008302c70020c0b14008302b50020c0aec008305b10020c103c008300450020c01040087028b0021c098c0087025f0021c1894008704150021c077c008700d90021c2054008700370021c00cc008705fb0021c14e4008707090021c1f5c008706090021c1084008707c10021c018c00870203002a40106084600418208801060852004181e980106083a00418212801060f460041830d801060c220041820f801060be2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x41f0020c1074008305f10020c1094008307a30020c186c008306110020c1814008305f90020c17b4008305e10020c1654008304110020c104c0083055d0020c0fcc0083) (ReplayFast.packedGroup 0 0x20c00f40083))))
def a16 : List (Nat × Nat) := [(30,0x16809001b80d006002e013804001c006), (32,0x2fc16809001b80d006002e015004001c006)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b82f8800ee084a003b83d1800ee0c36003b8308800ee0c0a003b82fc800ee0bda003b82f0800ee0ba6003b83a6800ee0b8a003b82dd800ee0b5e003b82d0800ee0b1e003b82c0800ee0ae6003b82b3800ee0ab2003b82a7800ee0a82003b829b800ee0a56003b83d3800ee07aa003b8289800ee0a2a003b828f800ee0a36003b828b800ee0856003b83d5800ee0a4e003b8299800ee0a7a003b82a5800ee0aae003b82b2800ee0ade003b82be800ee0b16003b82ce800ee0b56003b82db800ee0b86003b83a5800ee0baa003b82e7800ee0bba003b82f7800ee0852003b8320800ee0ec6003b831e800ee0c6a003b8211800ee0c3e003b82f4800ee0bee003b8300800ee0c1a003b830b800ee0c46003b8316800ee10be003b844f800ee0e9e003b81e6800ee0b22003b82c3800ee0fbe003b8007800ee0862003b8303800ee0c26003b83bd800ee0786003b8082800ee0c52003b831b800ee0ffa003b8318800ee0c7e003b81e2800ee0bc6003b8020800ee008a003b8391800ee04c6003b801d80136101a004d8317801360766004d841980136042a004d8147801360276004d820b80136034e004d84568013603b6004d810580136033e004d842c8013603de004d82fd801360e1206088022c010c008b041f0022c1074008b05f10022c1094008b07a30022c186c008b06110022c1814008b05f90022c17b4008b05e10022c1654008b04110022c104c008b055d0022c0fcc008b03f10022c14bc008b05250022c0f54008b07ab0022c149c008b05330022c14f4008b054b0022c155c008b05650022c15bc008b057d0022c162c008b059d0022c16ac008b05b70022c170c008b074b0022c1754008b05cf0022c1774008b05ef0022c10ac008b04290022c1904008b07630022c18f4008b06350022c108c008b061f0022c17a4008b05f70022c1804008b060d0022c185c008b06230022c18b4008b085f0022c227c008b074f0022c0f34008b05d30022c1d34008b05c50022c16ec008b05af0022c1684008b05910022c161c008b02330022c1f7c008b000f0022c10c4008b03d30022c181c008b06130022c1dec008b03c30022c0414008b06290022c18dc008b07fd0022c1db4008b03c50022c178c008b07250022c1894008b026f0022c1ed4008b01df0022c105c008b04150022c0364008b00450026c0a1c009b02950026c109c009b02150026c20e4009b020b00ff40116082200458209801160aba004581f98011607e200458297801160a4a004581ea801160f5600458293801160a660045829e801160a96004582ab801160aca004582b7801160afa004582ca80116083e0045820e801160be200458212801160f460045830d801160c2200458302801160bf2004582f6801160bc2004582e9801160e9a004582e2801160b76004582d7801160b42004582c8801160b0e00458215801160e4a0045813780116082e00458211801160852004581e9801160b16004582ce801160b56004582db801160b86004583a5801160b9e004582ee801160bd2004582fb801160c0e004582f7801160c0200458309801160ef6004581e1801160b7a00458139801160b6200458077801160e7e004582ea801160c82004583b1801160c7a0045831a801160c3e00458306801160c2e00458311801160c5a0045842f80116113e004583a780116079a00458119801160fbe00458314801160c6e00458007801160862004583fe801160eda00458318801160c7e0045830e8011604fa0045836e801160db20045802380116008a01fe8023c0f04008f02150023c085c008f08370023c1f740c290045810580116041200458208801160826004582ae8011607e6004581f8801160a5e004582928011607aa004583d5801160a4e00458299801160a7a004582a5801160aae004582b2801160ade004582be801160b2a0045820f80116083a004582f880116084a004583d1801160c3600458308801160c0a004582fc801160bda004582f0801160ba6004583a6801160b8a004582dd801160b5e004582d0801160b22004582c3801160846004582148011607a6004582c5801160b3a004582d5801160b6e004582e1801160e96004582e7801160bba004582f4801160bee00458303801160bde00458300801160c26004583bd80116078a00458215801160baa00458320801160ec60045831e801160c6a0045830f801160c1a0045830b801160c46004583168011610be0045844f801160e9e004581e6801160fbe00458392801160f6a00458312801160c520045831b80116001e00458218801160ffa00458318801160c7e004581e1801160b1e004582c0801160ae6004582b3801160ab2004582a7801160a86004582f180116023e0045841c80116071e0045831c801161016004583f380116067e004581688011606fe004581bd80116075a0045821080116065200458035801160dfa0045811e814e20087041f0021c1074008705f10021c1094008707a30021c186c008706110021c1814008705f90021c17b4008705e10021c1654008704110021c104c0087055d0021c0fcc008703f10021c14bc008705250021c0f54008707ab0021c149c008705330021c14f40087054b0021c155c008705650021c15bc0087057d0021c162c0087059d0021c16ac008705b70021c170c0087074b0021c1754008705cf0021c1774008705ef0021c10ac008704290021c1904008707630021c18f4008706350021c108c0087061f0021c17a4008705f70021c18040087060d0021c185c008706230021c18b40087085f0021c227c0087074f0021c0f34008705d30021c1d34008705c50021c16ec008705af0021c1684008705910021c161c008702330021c1f7c0087000f0021c10c4008703d30021c181c008706130021c1dec008703c30021c0414008706290021c18dc008707fd0021c1db4008703c50021c178c008702890021c0a14008702950021c0a3c008702630021c109c008704170021c1894008702150021c20e4008701df0021c082c03fd) (ReplayFast.packedGroup 4 0x5250019c0f54006707ab0019c149c006705330019c14f40067054b0019c155c006705650019c15bc0067057d0019c162c0067059d0019c16ac006705b70019c170c0067074b0019c1754006705cf0019c1774006705ef0019c10a4006706410019c1d8c0067063d0019c18d4006704230019c187c006705e90019c17dc006706010019c1834006706170019c188c0067062d0019c217c0067089f0019c1d3c006703cd0019c174c0067074d0019c1714006705bb0019c16bc006705a10019c1644006705870019c1f7c0067000f0019c10c4006703d30019c181c006706130019c1dec006703c30019c04140067039d0019c18a4006706370019c1ff40067076d0019c18c40067063b0019c190c006706470019c192c006707690019c144c006705150019c163c006705810019c15cc006705670019c15640067054f0019c1504006705370019c14ac0067051f0019c146c006703c50019c150c006705bd0019c145c006707a70019c08cc0067003d0019c00ec006703970019c19a4006700430019c0b0c006702c70019c0b14006702b50019c0aec0067028b0019c16c40067040f0019c098c0067025f0019c1894006704150019c077c006700d90019c2054006700370019c00cc008305fb0020c14e4008307090020c1f5c008306090020c1084008307c10020c018c00830203002a400ee07a6003b8292800ee07e6003b81f8800ee0a5e003b8208800ee0826003b82ae800ee0b2a003b820f800ee083a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f10019c1094006707a30019c186c006706110019c1814006705f90019c17b4006705e10019c1654006704110019c104c0067055d0019c0fcc006703f10019c14bc0067) (ReplayFast.packedGroup 0 0x19c10ac0067041f0019c10740067))))
def a17 : List (Nat × Nat) := [(25,0xb404800dc068030017004001c006), (35,0x13809801dc0ec072035019e0b004202040fe041)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378208800de0826003782ae800de07e6003781f8800de0a5e00378292800de07aa003783d5800de0a4e00378299800de0a7a003782a5800de0aae003782b2800de0ade003782be800de0b16003782ce800de0b56003782db800de0b86003783a5800de0baa003782e7800de0bba003782f7800de085600378214800de0c82003783b1800de0c7a0037831a800de08460037830f800de0bd2003782fb800de0c0200378306800de0c2e00378311800de0c5a0037842f800de113e003783a7800de079a003782e9800de0e9a003782e2800de0b76003782d7800de0b42003782c8800de0b0e00378118800de0fbe003781e9800de0c0e00378309800de0ef6003781e2800de0786003782de800de071e0037808a800de04a2003783e9800de071200378123800de051e003782d8800de01d20037804a8105a006b0203001ac003c006b0431001ac108c006b0411001ac10a4006b03d3001ac1074006b0425001ac1e8c006b061b001ac1844006b041f001ac17c4006b0595001ac104c006b055d001ac0fcc006b03f1001ac14bc006b0525001ac0f54006b07ab001ac149c006b0533001ac14f4006b054b001ac155c006b0565001ac15bc006b057d001ac162c006b059d001ac16ac006b05b7001ac170c006b074b001ac173c006b05dd001ac17a4006b05f7001ac181c006b0605001ac17e4006b05ef001ac1804006b0613001ac1dec006b03c3001ac0414006b05ed001ac1784006b05d5001ac10ac006b0641001ac1d8c006b063d001ac18d4006b061f001ac1834006b0617001ac188c006b062d001ac217c006b076d001ac0f14006b061d001ac174c006b074d001ac1714006b05bb001ac16bc006b05a1001ac163c006b0581001ac15cc006b0567001ac1564006b054f001ac150c006b040f001ac00d4006f0053001bc00dc0083038f0020c018c0083005f0020c185400830041029c4010e07260043803a8010e050e00438148815aa0083000f0020c10c40083041f0020c1074008305f10020c1094008307a30020c186c008306110020c1814008305f90020c17b4008305e10020c1654008304110020c104c0083055d0020c0fcc008303f10020c14bc008305250020c0f54008307ab0020c149c008305330020c14f40083054b0020c155c008305650020c15bc0083057d0020c162c0083059d0020c16ac008305b70020c170c0083074b0020c1754008305cf0020c1774008305ef0020c10ac008304290020c1904008307630020c18f4008306350020c108c0083061f0020c17a4008305f70020c18040083060d0020c185c008306230020c18b40083085f0020c227c0083074f0020c0f34008303d30020c181c008306130020c1dec008303c50020c0774008301e10020c10b4008305fb0020c0df40fad003b8215800ee083e003b820e800ee0be2003b8212800ee0f46003b830d800ee0c22003b8302800ee0bf2003b82f6800ee0bc2003b82ca800ee0822003b8209800ee0aba003b81f9800ee07e2003b8297800ee0a4a003b81ea800ee0f56003b8293800ee0a66003b829e800ee0a96003b82ab800ee0aca003b82b7800ee0afa003b82c5800ee0b3a003b82d5800ee0b6e003b82e1800ee0e96003b82ea800ee0b9e003b82ee800ee0bde003b8214800ee0c82003b83b1800ee0c7a003b831a800ee0846003b830f800ee0bd2003b82fb800ee0c02003b8306800ee0c2e003b8311800ee0c5a003b842f800ee113e003b83a7800ee079a003b83ef800ee001e003b8218800ee07a6003b8303800ee0c26003b83bd800ee0786003b8082800ee0eda003b8314800ee0c6e003b81e2800ee0c3a003b82e9800ee0e9a003b82e2800ee0b7a003b8161800ee058e003b8162800ee056a003b815d800ee0b62003b8207800ee006a003b801d801060e46004183178010603e20041801e801060406004180288010600a6004180258010600920041803180106081a00418304801060c2a0041818180106061207d4801ec003c007b0431001ec108c007b0411001ec10a4007b03d3001ec1074007b0425001ec1e8c007b061b001ec1844007b041f001ec17c4007b0595001ec104c007b055d001ec0fcc007b03f1001ec14bc007b0525001ec0f54007b07ab001ec149c007b0533001ec14f4007b054b001ec155c007b0565001ec15bc007b057d001ec162c007b059d001ec16ac007b05b7001ec170c007b074b001ec173c007b05dd001ec17a4007b05f7001ec181c007b0605001ec17e4007b05ef001ec1804007b0613001ec1dec007b03c3001ec0414007b042b001ec1904007b0763001ec18f4007b0635001ec187c007b060d001ec185c007b0623001ec18b4007b0629001ec18dc007b05ed001ec1784007b05d5001ec217c007b07fd001ec1db4007b089f001ec1d3c007b03cd001ec18c4007b063f001ec07f4007b0201001ec0774007b0215001ec10b4007b0639001ec0c7c007b080b03f4400ee081e003b801a800ee001e003b8218800ee0846003b8208800ee0852003b81e9800ee083a003b8212800ee0f46003b830d800ee0c22003b820f800ee0be2003b82ca800ee0826003b82ae800ee07e6003b81f8800ee0a5e003b8292800ee07aa003b83d5800ee0a4e003b8299800ee0a7a003b82a5800ee0aae003b82b2800ee0ade003b82be800ee0b16003b82ce800ee0b56003b82db800ee0b86003b83a5800ee0b9e003b82ee800ee0bd2003b82fb800ee0c0e003b8302800ee0bf2003b82f7800ee0c02003b8309800ee0ef6003b81e1800ee020a003b8215800ee0c82003b83b1800ee0c7a003b831a800ee0c3e003b8306800ee0c2e003b8311800ee0c5a003b8314800ee0c6e003b82f6800ee0bc2003b82ea800ee10be003b83fe800ee0eda003b844f800ee0e9e003b81e6800ee0c62003b831f800ee078a003b830e800ee0e4a003b8312800ee03be003b803e800ee006e003b80ff800ee042a003b8108800ee008e003b831c800ee0656042e801bc0e74006f0203001bc0814006f0053001bc046401a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x59d0024c16ac009305b70024c170c0093074b0024c173c009305dd0024c17a4009305f70024c18040093060d0024c185c009306230024c18b4009306290024c18dc009307a30024c186c009306110024c1814009305f90024c17b4009305e10024c1754009305ef0024c217c0093000f0024c10c4009307fd0024c227c0093074f0024c0f34009303d30024c181c009306130024c1dec009303c50024c0f0c009305e30024c0a540093028f0024c109c009304170024c20cc009302150456401160e4a004581328011604ea02848020c1ed4008307b70392400de071a0037820f800de083a003782f8800de084a003783d1800de0c3600378308800de0c0a003782fc800de0bda003782f0800de0b2a) (ReplayFast.packedGroup 2 0x24c10ac009304290024c1904009307630024c18f4009306350024c1094009304230024c187c0093041f0024c1074009305f10024c1654009304110024c104c0093055d0024c0fcc009303f10024c14bc009305250024c0f54009307ab0024c149c009305330024c14f40093054b0024c155c009305650024c15bc0093057d0024c162c0093))))
def a18 : List (Nat × Nat) := [(26,0x2fe0b404f024006e034013004001c007), (27,0x2740de05f02d013e09004581e80d603e01a00b8042010), (29,0xbf05a02bc12003701a004001c007), (30,0x5f82000ee07382d016009003d00dc068010), (32,0x7903b81c80c105f02bc1520a2049023810802e), (33,0x4500ee06082f815e08e01b80b804e007), (34,0x1e40ee073039017c0b605782a014408e045821805c026), (36,0xb802d01620af04800d0060010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x358214800d60c82003583b1800d60c7a00358212800d608460035830f800d6083e0035820e800d60be2003582ca800d6082200358209800d60aba003581f9800d607e200358297800d60a4a003581ea800d60f5600358293800d60a660035829e800d60a96003582ab800d60aca003582b7800d60afa003582c5800d60b3a003582d5800d60b6e003582e1800d60e96003582e7800d60bba003582f4800d60bee00358300800d60c1a0035830b800d60c4600358314800d60c6e003581ce800d60f460035830d800d60c2200358302800d60bf2003582f6800d60bc2003582e9800d60e9a003582e2800d60b76003582d7800d60b42003582c8800d60b0e003582ea800d60bde0035831a800d60c5a0035842f800d6113e003583a7800d6079a003583ef800d600660035832a800d607a600358289800d60a2a0035828c800d60b1e003582c0800d60ae6003582b3800d60ab2003582a7800d60a820035829b800d60a5600358290800d60c9e0035828e800d604620035801d800d60aea00358303800d60c26003583bd800d6078a00358021800d6008200358022800d60e4600358317800d607860035820a800d601b200358007800d6086200358082800d60b7a00358103800d6041200358105800d6006a00378024800de0512003783d8800de04da0037836f800de04e20037820b800de0b6200378077800de03e200378025800de05ea0037801b801361016004d84148109a009703110025c1ee40e21) (ReplayFast.packedGroup 3 0x431001bc108c006f0411001bc10a4006f03d3001bc1074006f0425001bc1e8c006f061b001bc1844006f041f001bc17c4006f0595001bc104c006f055d001bc0fcc006f03f1001bc14bc006f0525001bc0f54006f07ab001bc149c006f0533001bc14f4006f054b001bc155c006f0565001bc15bc006f057d001bc162c006f059d001bc16ac006f05b7001bc170c006f074b001bc173c006f05dd001bc17a4006f05f7001bc181c006f0605001bc17e4006f05ef001bc1804006f0613001bc1dec006f03c5001bc17b4006f05e1001bc174c006f074d001bc1714006f05bd001bc0eec006f01ef001bc07b4006f01f1001bc1824006f042f001bc16c4006f02b3001bc0924006f02710156400d60856))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3382c7800ce0b02003382b9800ce0ace003382ac800ce0a9e003382a0800ce0a6e00338295800ce0a42003381e2800ce0aea00338019800d60c9e0035832a800d60a3a00358118800d6007600358021800d6008200358022800d60e4600358317800d6006a003d801b800f60402003d81e0800f6042a003d801e80136052a0638801bc003c006f) (ReplayFast.packedGroup 1 0x3381ce800ce0c520033831b800ce0ffa003383b6800ce0c620033831f800ce0a260033828a800ce0a32))))
def a19 : List (Nat × Nat) := [(25,0xeac74238c9838ba226612d095844621310887041fc0f2077039019e0b4057828812409004201fc09e04101f00dc068030017004001c004), (27,0xbe05a02bc12008b03d81ac068010), (37,0x1e40df06a033c13e092)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s20 := by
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
  exact h20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1118 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1118 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1118 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1118 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1118 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1118 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1118 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1118 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1118 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1118 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1118 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1118 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1118 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1118 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1118 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1118 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1118 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1118 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1118 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1118 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1118 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1118 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1118 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1118 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1118 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1118 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1118 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1118 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1118 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1118 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1118 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1118 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1118 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1118 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1118 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1118 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1118 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1118 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1118 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1118 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1118 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1118 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1118 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1118 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1118 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1118 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1118 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1118 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1118 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1118 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1118 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1118 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1118 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1118 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1118 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1118 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1118 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1118 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1118 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1118 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1118 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1118 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1118 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1118 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1118 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1118 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1118 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1118 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1118 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1118 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1118 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1118 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1118 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1118 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1118 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1118 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1118 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1118 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 16, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1118 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5008) : outRef i%2≠0 → outRef i/2<1118 ∧ newAt (outRef i/2)=i := by
  by_cases he0_39 : i<2496
  · by_cases he0_19 : i<1216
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
      · by_cases he9_14 : i<896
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
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
          · by_cases he14_15 : i<960
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
          · by_cases he16_17 : i<1088
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
        · by_cases he19_21 : i<1344
          · by_cases he19_20 : i<1280
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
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
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
        · by_cases he29_31 : i<1984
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
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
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
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
        · by_cases he44_46 : i<2944
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := routePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
          · by_cases he46_47 : i<3008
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
      · by_cases he49_54 : i<3456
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
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
        · by_cases he59_61 : i<3904
          · by_cases he59_60 : i<3840
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
          · by_cases he61_62 : i<3968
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
        · by_cases he64_66 : i<4224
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
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5008 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5008 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5008 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5008 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5008 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5008 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5008 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5008 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5008 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5008 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5008 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5008 → wantedMask (newAt (704+i.val))=get4 s20 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5008 → wantedMask (newAt (768+i.val))=get4 s20 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5008 → wantedMask (newAt (832+i.val))=get4 s20 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5008 → wantedMask (newAt (896+i.val))=get4 s20 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5008 → wantedMask (newAt (960+i.val))=get4 s20 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5008 → wantedMask (newAt (1024+i.val))=get4 s20 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 30, newAt (1088+i.val)<5008 → wantedMask (newAt (1088+i.val))=get4 s20 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1118) : newAt i<5008 → wantedMask (newAt i)=get4 s20 i := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
