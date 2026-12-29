import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xaec4b23044c062fe8bea090c48a3014be903880e01328bf82fa046e11a4061122005f121c46d11b02b10c283380a4c3970a743080a2c3360a48be70e7c0dd0c940db036832003642dd01582d80b5c055024004a011c0d503480d0033810b042810902ec0980258095025003700d8035 else (if page < 2 then 0x307cbfe2fc064519b8c313078c0a2fbc11903a466d19acbee028406a191006618f863d303c6353070c133020bfd2fb444c110c5c311145990cf44f10ce84ee16b433c13bc550301cbfc0ca83270ca44cf0c404b90c3454e12dc5790c3c4b81530c1a2fac2e50b8c49114f053714d82bd else 0x163858d1ce0c4a3118c4230f0c343084c183034c002fc85231d3c75d1d3452c1da074e1d6cc101444512145c6ac14506a91d085151aa875613d04f813d84f712e84bd19986631cc8c4130ecc3330a0c20305cbff2fc43c00ed03400d1033f1a106830d086820c4c66219843151b84660)) else (if page < 4 then 0x2a74914244ca9b2444a9a296c8f222fca7b22f8a7622f4a7511eca612974a5c26389ce2608a092610a1d261ca0626d0970239897222c48af24dc93524008ff23ac6021814724181c7221c9477118487721edcc533140c4d3090c193144c4f30d8c233008bf43138c3530a4c223004bf3 else (if page < 5 then 0x2decb8f25e49772db89422460b8623d4b6d2310b6f2308b6c2daca3b187461e187c620189062628b0b0f2894b2c289cb082834ab02830aad2ab8ae42b8ca902a38aea2c40a7f29f4adf151854515109952648a8a26449932ab0a862a149942aeca882640a872aa8aa925cc97529e0915 else 0x2f94b522f80bc12f98bdf2c84bbc2c5cbb32ed4bdb2b2878a1e387971e2c7941e307951e607961e74ac52e78ba02e74ab12accab72e5cab42f4cab62f70a922a58b842a4cbd02a50b822f5ca512e509de276cb802774bae2df89a1267499c2df499f2678b902668b7a2680b99266cb7c))) else (if page < 9 then (if page < 7 then 0x138c36709f847511c8acf14cc7ce1f287c01ee47b81eb076d1d8075a1d447461ce47261c486ff1bb46e81abc67419a864a18e45c616e459e164855b14c051c13e84d612fc49811743cd0d143300c5c2c9096411b03a80a201b0b562d5cb592d68bc92d70bcb2f88b582d6cbca2f30be4 else (if page < 8 then 0x1a3068a19ec67a19dc6751968658195c653193c5a4168057315c857115bc56b15a856915944e213844e013784dc136c4da13604d712a44a712944a312884a1126c3630d843600d7c35c0d643530d3034b09dc27609d026f09b826d09b026909a0264098425e1f087a81c706d71a5065b else 0x1bcc6f10ba42e619202e81b8c6470b9c6e21b806d31b3c6cd1b386cc11d047311c453914e011104403220c8410e0c4809a02642db0b685560d0433b0c3830303900de03700d603440be02f40b80194059011803e00e803800d003f31a4c6831987ba1ec87a71c687151a486911a4068f)) else (if page < 11 then (if page < 10 then 0x2dd4bd82f58a6729a8bd429a0b662f64bd22f3c9c02dc8baf2dc4bad2994a642988adb274088228388752758874272c916242c90a2424905240890123f48c022e48b322c88b0228889d220c87821bc86d22985421e947a31e886731350649125447611dc7370cbc32c0cb86f419c032d else 0x12b82fa2c704bb1ce8147319c36420904b41dbc4b52264afa210423831a8b3c287ca3319f8b9a28c8a311ea8b9b2f1483320e084d208822a08a4839007496618b09672c048d412bc07b03dca43154c2f91b64a4429b4b38150c57d2354a2d2bf09572c2c7672d74aa32a98bdd2a00a83) else (if page < 12 then 0x1e7c7a11cb87521cb473f1f1c3340c087b131ac67f31945ab319054a318c54912b04e531884e43184c5c1ed871e1b04698197457512b42862d505f7316c02902bc6302b4065c1a5cb622d90b65154810d0bf439d17d882b02482330a80a141c2422c22246552c9c3a116a8908246cb81 else 0x42095a29bc949269c8da2924a462c78ba2291c97a2968a181214a1917b89242484923295c08928886962b5863418cc9c6224c88c22608962a646bc0bbc4c5131c4c41318482121048112004830b542d40b5846203c80f101dc0b202d40b302c00b102d003100b802f00b002d00c07a0)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x108c10203fc0ec01c01001f446de15b82fe0cc8548117c07d151c5951218b4e2f1c94528f80a92e4c9682da496a2d788e32a609222f10b4c27948cd2ae0a5917bca5324a846b00a00ae25a48de24981070418534232495c25600862234088021ca84238492f24b091c232c4c813249c1 else (if page < 15 then 0x212884b17086da05041581ef87b5213058613f40321c5836512a81571fdc8500308283150068b238884821503000da48902b8486122b063a22a84fe22f02070cc400701fc90c16f46e9165859800145a3168846103e06fa16f85c003e849f082420808484fc18bc07302100830214424 else 0x2a84a422d0c9fa27f46f92e1ca152e94b912e20ba42e989e82e14b892810b302eb0b232ea0bab2ea86b01d782151c206c92b5421a2b4c2b915983bb094476429d0244050c3bc171c24b1b007af0900232099ca0717a05e7255898b23905bb16f01b41aa038f1cf851911405160e643b2)) else (if page < 18 then (if page < 17 then 0x14106a0241c0ee0ae8154106c3902d4450904106c810ac13a2abc14824c44371b740722ec0b3229c86812cf8ad102987fa2d8084222a456415842f3211051b11806112d846d82580bc308343510d549650da8a3d0db821708583722bf455d13e4b251ea431f0c7831c1b1031d1bec7bd else 0x70019004801a0058015005000a1ad872a1c9c00e029420c05a40ab009474a1d2c7482ea474718ac8851db076b10a466517a845209fc9550b1832b1164a232da857f254c871114c87321d887a0a7ca3c21c07c80da02b217e079e00785671a649f42c1caec253850c236c5f30a1c925) else (if page < 19 then 0x66872c20940810be07660e185da0e90a2b0694b55177c9da2b9c77d1f946f51c6c14621ac78f014caf5249c35b211818d29046930edc85f2194ad81f307ae16c472310b45e931740212c282f404bc5d323608ce0c1814c29b0a89233c71407388bb17fcbb6154469d01045f216b097e else 0x2898a291f14800200c8072e585d1202480509f4ac32ad4b9c2f38abf127091e17948021f3c4682f344672c4c289053845519a06ee17285e018b445b21f887d201883220605d8175c5db023c7c61b6c9862ba494313fc82d08886e72bac7d605586c2106413e10a8051109cb781f8c6c3))) else (if page < 23 then (if page < 21 then 0x24b883c20e855e2becabc04fc6fe2d2080a2e383c61fd87fe2b48ad41ff427912c48571fec868200456309202882bf826b26207e408f423c2d1c96b2dd07ec3180c5e1a0065e15d836f0dc43700a1469a20505132d008431f107ff1fcc7d01fbc82f1fa47fc0a103582c38b0c1f80278 else (if page < 22 then 0x293057e047c37420a03a520207f11dfc3fc0dcc0541078af6185c0fb186498a0ea49d5153445e0864440178c22026145cc1da451817785d50b485eb20f821d05241bf06f883d15709961050aef1a9c1eb066c7f015a0928293ca48107c25a25fcae82b984e6030c71915800c1247488a else 0x4d82970f2c9320a8860929601cc2c50b2e0f2017706c80ca0a6405b0e489890f7c3e00f88897111c14f1d947e81e205771e1c57b0adc47e0a9428e0fd89061e2421e28d81ba04dcb5320d83f410ec85903e42ec14f8601112476a0dfc1af073436d1fd436b0f8c83405ac5c42828a1c)) else (if page < 25 then (if page < 24 then 0x256c810253417b06ec242209c81f263c80b219ca1e1c0017a0a8485305487f810f413921981330f101d91e04b4b1df885626605f42af841510003820d2444e16c07c104d01a004e037908f8380098029c1c342fc13a482c1024254096025b0f3c8a80f300230bec25308fc7ed25787ee else 0x3942de0c603e907043f10f9852007801e107b847c0b3c31a05c016305982cb1c107061c1c2d10b403da0d3c77c10bc34e2b948202e84161010c95d092472b0f445fc0fc87d817f448f1e4c5032178c5524b4b9821248580f94a5027f839a07187831ddc446079c85d21a484506603aa) else (if page < 26 then 0x5e43d305cc0f31c4418f07b43d0077070f102040a0ed419206201b106546431cec3d805741751bc06c506a01f2061c18410c44320f381891b707050a440010a2830505b419906c03b61cc03ef0f903d60f4815c05806df1c7c7531cf40c502dc04e014021b01082a904a805c11f428f else 0x31b03a0089081321fc125205816a098c52406d44c213041ae098821f0e8886404a0454089c4c017e46140d98830205c6b51db8be13150b8d0ef410c17f8640068c1a202342980ee418104ac337060c2eb04a4230)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xa582971fc47db2f88aff1c104de1440be22f8800120283c70d844bd0ea402b12e47de2b8c5bd090877a177414305103760f20778099019209b039e12287d605a00cf148026a030c27201382751f4c7eb06303711c8823f09040c01e909000d003a5202c0c912a0374076c0001c94723 else (if page < 2 then 0x72418a2f8893b201411e06241ff2f882931b384a72f88be220986171b4480417c08072f88be20988be209f8be22f88244250453b102c6d6059c03c2f885b92f885b62f88be22b5037a2f888140634a59136442d0a504392f881e10ba0be22f881bb1bdc2041ed43c42f883492f88295 else 0x2f8854922704ef13b84ed13b04eb13a84e913a04e713982f323945f817dcbe22f88be22f8893a13440d72f88be22f887732f88be22f88be216fc80627d48201a947dd2d146ff1330be22f88be22f887b623fcbe22f8837d2f88be22f88be22f887242f88be22f88be227b8be22f88be2)) else (if page < 4 then 0x2f88be211f88a62f88be20254aa62f88be22f88be22f88be222ac8aa2f88504244c9832f888402268841177c90816644c5225cbe221b8be22f88be22f888af2f886d022b06b42454a2115089ca15e484c14749cb13c8be210a0a3108c84f1273c9310ab042413c0be226a00f12a28be2 else (if page < 5 then 0x24c8be22f88be22f88be22f88be20c1cbe22f880072f88be22f880052f8856c2f88be215ac78027806871a6893716b47b114e0be20b583080de0518145c422109c7f42a4cbe2096c82f2f88be22f883382f88be21f3cbe22f886832234be22f88be2251879c2f8879e2f887b32f88423 else 0x28040829f046e1b7c49112407a123f4865243c80e2f88be22f88be22f8850e2f88aee1f0ca9e1aa88082444b3626388e0165c9102f88be22f88be22f88be22f88be22f88aa01fa01992b70be22f886c60c94be226249242f88be22f889261f00be209649191e4486f2f88be22a04be2))) else (if page < 9 then (if page < 7 then 0x2f88be22f88be20ac8a7a140c2b0114858e2f8859b1154be2115044e114c4512f88be22f88be22f88be22f88be21a14be22f88be2037cbe20274be2027c0d12770be224bcbe22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f8806e204c5b72f889b20ac448e27d009e else (if page < 8 then 0x2f887a22f88be22f8879d2f88a94250cbe22f882021aa07e12a205ac1674be21688b0f1690be2012c9441670be22a54ab11fa88be29a87a30ca418e2f885ab16a8be21b0c9120684be20a382dc2f88aeb2f88be20378be20bd82f510d402800a40272f8848f2f887aa083cbe220481fe else 0x1684be221b4be22094be22f88be22f88be22f88a452f88be219fc7922f88be20ddc7be2f88be21fb4be22f886522f88be22f881082f881372004be22f88be223acbe2043cbe22f88b232f88be20394be22f88be2070cbe22f88be22f88be22f88be22f88be22f889072f88be22f88be2)) else (if page < 11 then (if page < 10 then 0x2f8816206dcbe20884be20ab87821af8be22f883412f886a31ff4be200a835908d438a0b4cbe22f88be22f88be22f88be22f88be22f889bb2f8877e2f88be22f88be22f881ea2f88be206f01cf2a448c82f88be224345c00dd423c2f883b40e80be22cb85a30d08be22f887ec2f88be2 else 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be21fc0be22f884b02f88be22f88ab92f8882b14c0be22ac83ca2760be22f884c42f886f81bec70e1d5c5bc14005192f889de2f8815a113cbe22f881c72f88be22f88194) else (if page < 12 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else (if page < 15 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2)) else (if page < 18 then (if page < 17 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2) else (if page < 19 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2))) else (if page < 23 then (if page < 21 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else (if page < 22 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2)) else (if page < 25 then (if page < 24 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2) else (if page < 26 then 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2 else 0x2f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be22f88be2)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0xc405e029008c101880bc0532f096cbc2532f08fcbc223bc05e02b007ef01780ac04f2d094cb4223d80bc05600bbc05a02b005f602f01680ae5211f948447480e4052025d20290138097380bc04e007ce02f014809ef014809c00fb80bc052027ca02d0148097501680a404b84082021008e102080840338408202100ec101080740238408202100fc1010807c0238404201f00cc201f00c80470808403e01d8403e01d008c7c223840be02100fdb01d806c0176c07601f00ddb00f806c017d807c03600bec03e01d00dfc03a01b005d701b807c02fb807c02e007ae01f00c805f700f806402ff00c805c00f100780340133c05e00f003de01f007801e780bc01e00bbc03e00f005cf008803c017f008803c0173405a011006cd00e804401b6807402200d9a011006802e480a403200992029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xa8c0a5f0a310a1b0a0509ef09d909ab097d09670951092408f708ca08b4089e08700842081407e607b9078c075e0731070306d506a70679064b061d05ef05c2059405670551052304f504c70499046c043f041303e503b8038a035d0331030502d702aa027c024f022101f501c70199016c013e011000e200b400870059002c0000) else (if page < 2 then (0x14f097d3c23f4f088ef02f813c08fbc0be04f025d342834d097d342534d088dd026812c01b6c09e04b005eb02d813c0976c09e04d025d24223a40b2049004e7027811c00f9c0ae04f023cf024811c00f9c09e049023d7027812408f45095e5026812408b41097d0425b41094d0423f41088e08204082021c102080e40438208102080f70408203d010e0810407a039fa04101e8077e810407a02d8203d0168076080f406a02dfa04101e80ee080f407601d8203d01d80b6080f40760359d84a67611ff603b019806fb01980ac037e80ec06601bf4076033015f902080e4033e4082039014c101c80a4033e408203901ac101c80d4053e408203901bc101c80dc03304072037014c101c80dc06b37097cdc223dc07203700bf2037019805f901b80cc04f6603b01b80cecc06e035019f603701a80ce080c4052011,0x9d109bb09a5098f09610933091d090708f108db08ad087f08510823080d07df07b107830755072706f906e306b5069f06890673065d0647061805e905ba058b055c052e050004d204a404760448041a03ec03d603c0039203650338030b02dd02af02810253022501f701c9019b016d01570141011300e600b9008a005b002e0000) else (0x1fc0ee05701bf903b815c06ff40f2075032dc42c3710a7dc429b710a4dc428371097dc425b71094dc423f71088dc010007103701b00d00500187882040e2069f104081c40dbe207103681a7c40e206f018f882040e206ff103881bc0d3e207103781b6de12bde06702780bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06be206d02680b7e81c40da02de206d03280b7881b40d602de206902480a7c81c40d2029f20710348127881a40ca049f20710348196c214db08526c2141b084dec212fb084b6c211fb08447f817c0b601fbe05b027807fe817409a01dfa06102e80770817409a01dfa06102e8137e81740b604dc205d02d8077081740b604dc20590248067c81840b2049f205902b8127081640ae019f206102c815f081640ae049,0x9f509c70999096b0955093f0929091308fd08e708d108bb08a5088f082b07fc07cd079e076f0740071106e206cc069e06700642061405e605b8058a055c052e050004d204a404760448041a03ec03be03900362034c03360320030a02f402de02c802b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x7582ec15e0abbb05782ac117d60ad055822fac15e0ad055d782b415608bbb05782b4157d20a90538296a414e0a5044f382bc14e087e705b82bc14f6e0af053821f9c15e0a9053d782a414e087b705782a414fca0ad05280979416a0ad052f282b41520a5b505682a414bc20c10508247841820a104ce08284132091e1060828413b820a104e8247841820a104fe0828413e091c1050827c13b7e0a104f825e8413e097047d0824411a089cf057827c11f9e09f047821f3c12208f043e682b412208dcd04e824411b9a091046822eb412208d045e482a4122089810388184083020790388106040fa079030c081fc0e20418103f81c40c30207f03c8186040fe079038c081fc0fa0418103f81f40e30207f03e81e6fe17dbf85c6fe161bf84befe12dbe85e6fa171be8506fa12fbe847efa111bc85c6f2141bc84def212fbc847ef2111,0xa1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02ee02bf029002610232020301d401a501760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (if page < 5 then (0xe1068833c193e20d106783377c19e0c7047e7832c18e08fdf067832c18fba0cd06582373c19a0cb045f5833c19a0cbd9064831c113d20d9064831f9c19e0c7043f3835c19e0c7cf064831c10fce0cf064831f5c19e0c9063c001820be05e02e01600a0c10588284083820b905081070417a0a1020e082fc142041c105f82c4083820bf05c8107fc1820bf04fff830417e0b7c105f82dc13ffe0c105f82ef0417e0bb04fe082fc1760b7fd05e82b413bfa0c105e82b70417a0ad04ee082f416a0adc105e82ec15bf60bd05d82cefc17a0bb059fc83041720a9c105c82dc153820b905b82d7fc1ee0bf05bfb82dc1660a7bf05b82cc14f7e0b905b82ceec16e0b3019dd82d4166033b705a82cc067e20c10588247c41620a9048f883041620a9c105882a4123e20b10568247c41820b1056f882c415a0a9c105882b4153e20b10578247c41820b1057f882c415e0a9b105782a4123820b105782a7c41620af056e082c415e0adaf055829c11f620af053823ec415e0ab053f582bc15608b,0xbe80bb90b8a0b5b0b2c0afd0ace0a9f0a700a410a1209e309b409850956092708d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x10107f83f41f3fe0fb07b82fffc1f60f7077fe83ec1ea0dd8083fc1fa0fbff07e83ec1d7f20f706c82e7e41ee0e906cff83dc1ae0b7ff07b839c1affe0f907b835ffc1f20f7073c001e20ee07603a01a00b0f106882c40e30107882c40e30107883440e3e20e905881c7c41d20d1038f883b4162071f107683440e3e20ed07481c7c41de0d1038c041e20ef038ff83bc1ce0afff077839c19ffe0f1077833fc41de0e7067f6839419a0adf1076833415bfa0f107682b7f41e20ed066f883b41ca0adfd07883b41cbe20ed07582b7f41e20ed075f883a41920a9f907883a4153f20f10748327c41d20e5054fc83c41d20e5f1074839c153e20e90738327e41e20e9073f083741b20a1fd070837419bf20e106c8267841b20c904cfc83841b20c9e106c835c133f20e106c835f841b20d7064f883841a2091f10688324123c20d10648247c41c20d1064f8834419a091e10688334123e20e106883374419a0c9048f8834419a0c9f1068833c123e20e1068833f4419e0c9048f8834419e0c9,0xbed0bbd0b8e0b5f0b300b000ad10aa20a730a440a1509e609b709600931090108d108a208730844081507e607b707870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x1580850164f021403d2008500878830414a0710208097c41660a503880cc04bb30596cc06501040ff81fff40fbf607bf903cfb81dfbc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb2059d702be7813f2c09792049c7023e28116f407b7603bb901cdb80ded406b62031af017d680b6ac05752029a7013d080867c03f3a01d9b00dcc8066440231e00f8d006c5802e240130e0078083c41c20c18083e41c20c18083e41e20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1c20c18083fc1e20c18083fc1e20e18083fc1fa0e18083fc1fa0f1,0x731070f06ed06cb068206390623060d05f705e205cd05b805a3058e05790564054f053a0525051004fb04e604d104bc04a70492047d04680453043e0429041403ff03ea03d503c003ab03960381036c03570342032d0318030302ee02d902c402af029a028502700240021001e001b001800150012000f000c00090006000300000) else (if page < 8 then (0x38019c06002767015409dfc0cc03f0133f019807c0267003300c004cce0660138099fc0c803f0123e01900780246401cc091c00c803001233819004e0247002e80c003ace05d0138075fc0b603f00dbf016c07c01b7c02d80f0036e005b018006d9c0b602700db3016c04c01b6402d8090036ba05b00e806dfc0ac03f00b3f015807c0165601cc059580550166702b009c02ccc0560130059900ac02400b2e815803a0165b02b006c02cfe05401f8051500730147002a00c0028a802a80a33815004e0146602a0098028ac05400b0051fc09e03f007be013c07800f4f01cc03dc009e030007a780aa01ece04f013803d6c09e01b007ab013c02c00f54027805001efe04801f8021f809003e0042400e60109002a80433812004e008660240098010c804801200217409001d0042d8120036008560240058010a804800a00213c09000f0043f810a07e85039f002140c10a055ce042813b2010a048,0xad60aa70a850a560a2709f809c9099a096b0949091a08eb08bc088d085e082f080007d107a207730744071506e606b7069506730644061505e605b7058805590537050804e604b704880459042a03fb03d903aa03880359032a02fb02cc029d026e024c022a01fb01cc019d016e013f011000e100b20090007b0059004400220000) else (0x3d81740b77c0ba05bee05700bd7023805fb815c08f7c0ae017ee05f02bdf02b811ec815c02fdc0b2057be05902bf502add02ad902adb02ad702afa035012f2035012ea033012fa035019f2035019dd00e8037d00e8036e8074037e8074037d00d8036c80e403364032009e4032009b201900bf201900bd501ad500eea01dd4033d00ccb015802e5806c0175806c0172c01e00bd803c01758034017b006802fc01a00b8e027003c700b801ee00f003c7004801e7004801ee009003f802400f6007e2c703e046efd6069dfe07e01f80f9fc0f803f01e3f80fc073fe07001f80c1c00730307f03380fc04efc06701f009df00ce03c013b380e604e,0x7ca07a90788076707460725070406e306c206a10680065f064b06370623060f05fb05db05bb059b057b055b053a051a04f904d904ba04990478045804370417040303ef03dc03c903b70396037503550334031502f502d602b80297027602570236021601f701d901c801b00198018001510122010000d100af0080005100220000))) else (if page < 11 then (if page < 10 then (0xf7073831fdc1d20e7ef074839f9418a0a5f50728297d41da0e5e90728297a41ca0c5eb073f583979c1cbee0d704bef835c18fee0d906bec835c18fbe0d906bfa82d414b7a0b5052da82cc14b7a0b5059ec82841336a085b504ece8216d4133320859d04ce582ac1179608f045d5823c1173608f045e582341175608d045cd82341171e08d045e3829c10f4e097043e3823c10f4e08f043cb823c10f4e089043c7822410f8a085a5042c682162410b16087e6033f6073ee073ea073f606b025ef03580afb819c08fa40ce027ca045012e9032809798197d816c0376c09601bbe05b00dfb02f816ef816c097740b601b,0x77807560734071206f006ce06ac068a06680653063e0629060705e505c305a1057f055d053b051904f704d504c004ab04960481046c04570435041303f103cf03ad038b036903470325030302e102bf029d027b02590244022f021a020501f001dc01c801b401a0017f015e013d011c00fb00da00c600a500840063004200210000) else (0x31102a00516980380188003e41ec0e806c02e348194053d08e2e0e5035019ad3155022007102800a40400110076ee358cf020403d88c3480e105082441097004001c40dc06c0268124060029f507881d40e37004001c40dc0650308134060029f7064031c10d88c3660b58003841a00c105f02d013e084aa804f00f803fa01c0e000fd07d03d01d80bcafe0e1050827ffc1be09fafe0cc02670837c19fc20df04fef833c13ff80f507202d00e9fe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488212aa00bc02200faa801f008803f841680a104f8212aa002800dc20d0067832818c08ed983c4182041ee068033c1940c60477c03dc1cc0d605b7402c01520a60520223101680a65006801800a404c0240044b00d803001680a804800c8003841b80d70680282f808003e81b00ca05c01e00d6d415fc038018afe0558003dc1c20d70680283c41ca0b805a82c01520a68003f41e80ec06e02f3f81800bf05982b813c033d980ec06fd00b805802a41480888003841b00d0067830413f6a0afe0b5be05802bc1540a60476cc1760b7e8471707503980fe071037f403601a00c90630313ac1960abfb07582afec1da0ebe7063829fdc1ce0a7,0xe3e0e190df40daa0d890d4a0cd70cbf0c9d0c510be00bb10b400b110aec0a880a560a3e09f409c209a0097b09590937091508d908b708950866082a07ee07b20780074e071206ed06a40674062b05ef05a60586052f04d8048e042a03f803e00396034002f602a0027d023401dd01b8016f014c00f300aa00880066004400220000)) else (if page < 12 then (0x3b41cfc0e5d0c0e5d08e060ea07201a80c9d00e2e0ea03574238183981c806603274038b83980cddac1fc07eb4c09c00e5a604c0063b483f01f007c03c76a3a1e5f06601334e197f1182e8075978c477ec168034c445fbc445f905a00d2fd1744150028ba60ac0165fa2e9dfa2e882b00597e0ba3698affdac1f0078dde0e00306b106b01580a9a7419c04ecbe0c802462305b00dae982a00515f8120010d90690181b20d20102bf1556aa0218108006aa808a042002b901980c50225d02d81680b3afe0c802457f067013b901900c5e40660317b41980c5b301d80d7f81980ac03f004401b6a0afe0c005600f40316a0afe041010807f00081fe0f107083241680910425a62aa012402200d004d54017807c01f69804201f008c001c20de06c034013b9c07f030817eaa013c02200fafe085f106782f01600ad04281c4091f80fb07503741756980c202100fd7f05d00ebb81820bb05802bc11c08bf106482c01320910470233a41ca0c9,0xb560b310b190acd0a9b0a4f0a1d09f809d309ae096f09570932091a08f508dd08b808a0086e083c081707ff07cd07b5079d07780753072106fc06d706b2068d066806450622060a05d805a605770548052304fe04dc04ba04980476042d03e103a2038d033702eb02b90287023d020e01dc01c40161012500f300ce007800220000) else (0x6602b013808d0450033b817c0b0057829811ddc0be05802bc1540a6de05f027c1340960477b02f81700b7053025ba01700b005482981110007083781b80d80504001c20de06c03401410007c83d81e80e805c4001c20de06e03601a10007083781b80d005060028413c09c04c0243d01d80e80728310149800bf05d02d815c09ee605b02a014e0860137f02fc1740b6057027a000bc05c02c0140040ec05e02c015a0a40465e02c015a0aa0520233b01780ad0550290119d80bc05802b41540a4b90538240112008c105f82d016609fce05d02d816604eff06082fc1680b3a203100c8048022d1018804c0240117e01b20d606402635813c09804b821b20150098044821b981ac0c8063821b9816c0ae053821b2c1740ac055da40e405a02b01524a05401a00700314f07501e80dc06c03581280557f07501e80dc06c03581280552f07501e80dc06c03581280556107501e80dc06c03581280554f07301d80dc068033811804d7f07301d80dc068033811804d4107301d80dc068033811804d2f07301d80dc068033811804d6107301d80dc068033811804d4f06b01d80bc05802b811802d1f06b01d80bc05802b811802d6106b01d80bc05802b811802d4f05a01d007803801a80c80497f04e017007802000e80680191104e017007802000e80680191104c016007002000c805801129045012805401a00700300174f045012805401a00700300172f045012805401a007003001711045012805401a00700300171f045012805401a00700300174d045012805401a00700300174f043011804c016007002000f29043011804c016007002000f2f043011804c016007002000f11043011804c016007002000f1f043011804c016007002000f49043011804c016007002000fda8e82072,0x1457140e13c5137c133312ea12a11257120d11c31179112f10e6109d1054100b0fc20f780f2f0ee60e9d0e540e180ddc0da00d640d270cea0cae0c720c360bfa0bbe0b8f0b520b150ab10a4d09e90985092108bd085907f50791072d06c906650601059d053904d50471040d03a9034502e1027d021901b5015100ed008900250000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x58010006102f01600a0020a601b00b805002681280194c036014009a04a022003220050018008002200e0064400a00300100044018008a601b00b80500268110019dc0be05802bc14c0860425d80fc07803b81c80cc056bb03d80f0077033015806d5806c01e00b20560240062b80dc03e01740b404c00e5d01e807c03a81c80c80349401a007003001480980492803400e00600290120022e80f403c01d40e406401a5e010007903a01a00b0038ef05b02a014e0890137f83d81e20ee07082fbfc1f40f607883b81c3e20c9054828012208eff07083701a00c10504a80d402e01600ac015fa0f107083781b00cdee06f033c1940c60477703781a00cf065031bb81bc0d0067832811dd00d8068032418c0c4e806c03401920c60447d03b81d80eb06502abb01600ad05502901190007f83e81ec0ee06f4001fe0fa077037817df40be05e02ec15409ad0058028012208e0447f030017e0ba05b02bbd01780b805a82c81490005f02e01600a00207402e01600a90530293b01a00cd0650310119240520190068028012d180cc056027011c00d4a035016809c04b0057703781a00cf063023ba01a00c90630310111d80bc05802b415408ccc04e024011a08a00656027012008d04500326407201d00d8068033b0050024411c08c0447702f81600af055023bb817c0af055029811d50098048022410c008ae04f024011e08a0436402a01300900448023201300900448218011f00e907303901900a8e806c03401920c40447603701a00cd0650233b01b80d00668310119a00b0050024411c08cd0058024411c08c0447502e81580ab04500aba81740ae0558228055c00c00508278138098,0x132712d01279122211cb1174111d10c7107010190fc20f6b0f140ebd0e660e0f0db80d6f0d260cdd0c940c4b0c010bb80b6f0b260add0a940a4b0a0209b9096f092508dc0893084a080107b7076e072506db0691064705fe05b5056c052304da0490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 15 then (0x8003e41c20de06802d01400848003f41c20de06802d0140084ba05601f408203db4c0558801c4092030014808002200eb4c1100388124060020008803ba083f00f9d041f00788003dc1c20de06803001720b605a0284109dac2f00e106c8324100076034010406ffe0d606082f815e0a104f825c11c0840176701b80bc04f026812404c016007002000f0007f83f41f60f907082e01400780305f02e41560a7050027c11c086042007bb81d00c105b82c015e0a90478210051698aa81100280124060020008803bb81da0e8068033c1920c60470213b817c0b805b82c81600af05302137017809e04d015006802200e005ec83401980b0056026412208d0087883901680b30540294108071019c001dc0e1068033c14008e030013bc41d40e506803341920c60444001c20de06803241680a00427f83b81d00e705b82c015e084f906c0304132096048821c0310007083401820be04f823803d7c0b6050027c134098047021a000f907a03a017e0b7059fc83841bc0d006082d0109dc0c105b82c015e08e043d200e206502c0134092046ff06782dc13e09a047021fb81820bb05782b411c02eee05f02dc1600af04f821e9c05e028013c0940460075701b806002e816809801c87013805c01e007802800d2803400e006002901300234019a0b0050027c12208bbe02000fa07403601700797804001e40ec0740340162f008003c81d80d005801c5e010007903b01d00d00388700b803c010007802800d7a07d01f80f606a02d00eaf40fa03e01ec0d405a01d4b00d803c01800b40540249601b007803001680900197c04001f40f40740360172f808003e81e80d805c01e5f010007d03d01d00d803c9601b007803001680a80196803c01a40cc06402400a29c06e02f014009e0460075380dc050027812808c00ea701b80bc050027812801d6e03f01bc0d406602700ba9806c02e014009a04a0224400a0030010004401c008a401a00b0050024811001148034014009204602200229006802c014009204600458010006102f01700a0020,0x17641700169c1660164815e4157e1559153414a91429139f13151297121a119d112a10ba104a0fdb0f6b0efb0e8a0e270dc30d600cfd0c990c360bdf0b890b330adc0a860a3009da0983092c08d5087e082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x35c1980cb055c001f60e106b03401410007f83c41d60de06b02fb5819609bfb06b026f580b7d60d6067832f841ba0d604efe83841ba0d6e106e835819bba0d6065ef83741adf60dd06b7d03781b80d6065026b5819e0cd065ef8358197f80dd06b8330139f60eb06b02effc1fa0fb06b7e03ec1d40d705d7d837c1adfe0fb075835bf41f60eb06b58010006102f01540a197c1f80cc03881b7a11ac4aa814e07201b80da06402f01500a004f0076b107f02780fe072030817f4e83380fe05f02a7f83f41f60f7077038417c0b4059f42358955029c0e503701780a8050027803a000ff07c83b81bc0be05a02ce50068024810406e030014809802388c36603a01b6b1030817c0a801fafc090027803f8b83e015c07803881bf1c16c0a8053e7032009002f007da8088014009a030014808002200ed6207f02f815003f88cb4c0c105802800fe07b03b81840ba0540268102aa05840d806802e014009a049022003f5881680ac054e8210106081f00f19c0ae00f803f3805e01f007ecc12003a01b0042000fd07c83b01c20de05e02e414009dfd070830417c0b00568280081f20e106082f81600a90500103b81c80be05802bc1520a50477702f81600af0548294140091e807203601920c60445f010007d03601540797c04001f40d805f02d80f2aa04b80dc03701800bc05a01f00774238183900e206f032013ec008003e81840b6050010007fa01c5c0d4066fe06701c40de02fb4c09002080878b83f80e407103780bed4024008202100feb102f815009e01f,0x11a21173112910d210b0108e1079104a101b0fec0fbd0f9b0f790f570f0e0edf0ebd0e810e520e230de70dc50d960d670d1d0cde0c370bde0b9f0b2f0aa20a3e09cd099b095c092a08de08af0873080007c1071a069a0668062905fa05cb058e051004ad044a03e70384033b02f1029a022701ce016a013800fc00ca007e003f0000))) else (if page < 18 then (if page < 17 then (0xd1048817c0a8030017eb1070017c0a804f8003fc1dc0de05d827c11c08ba60440198055028013c092030008803801928034012407003701800bc052011b4c110042014009a041017808002200eb001840bc055028008358858010006102e014004001f8003fc1f80f807b83a41c20d006602fe5e07603701a00ce04f02480dc05f4c036017c0b605002680335883f81c007202f81532f85801c00cc06402000bc0500105a60b081780a0030010007c02200e8003f41e80f106e02f015b10028013405e02d010004401ddc0ec073037c1a00cf06503201880ac04e023811bfe0ee06b833c10007c02e80832f838019805d02b6802c0140092046018008002200e0044001fe0fc07b03b81d40de06bc001fe0f60770378177fe0ee074039c1ae0c60536b107001740ac04dd9069017e0bdbf05e82d81680b3b405401d00d003801b00c002bb81da0e8073834019e0c90470213f41e20e106803341940c48003841a00c905a027c109dc0e806f834019e0c9048823810fb305a80e806db307f01f8074036c440c001a00700310007c83841a00b404f82138b83f80e206f017ca00d003801b80c005e0290127883041740b605981c4083980c8062da805a8157f81f20f7077034019e0b60474001fe0fd07b03b81d60ded625540a701b80bc054028013c09200eff05b82c013c041018807b901be0cf065830413c04100f7703b01be0d006783341940c40477202c413c01e8003fc1e20ee07083401820be05057f04f007b58955029c06e03581780a8050027803b58955029c06e03381780a8050027803b11027803d69816b88c366035fc06601c40da02dfc07d83b41ae0bad62073bf835c0f405e02e016c09401abe835c0f405e02e016c09401ab0835c0f405e02e016c09401ad620d702d0152e20d703d01780b805b025006bf01d80dd06b83301600ad0550173fc1fa0f4070835817807c,0x15901547150814a4141913a8132812de127811fa1189113210e6107310000fa90f450ea10e3e0dff0d830d1f0cd50c7f0c400c100bd40b720b020aac0a5509e509b50978093908e208a3083f07e907c707a2073f06e80668061205af053f0510049f047a03fa037a0355033d031802dc02a00288022401c0015c012a00c600560000) else (0xba802800d47005001a1e00a00352c01400695802800d27005001a4a00a0035401a007003000a0037203501980c805a02b0152de07203501980c92b03901a80cc064b4056005001ab011c06c01800b802a9c0ce03901b80bc054027813409200ea701c80dc05e02d01500a004f00d805c01d2a03500e805c02b0054980cc036014009c00d6007002140d16007f82140d1fe0e106b02140d1fe0f807883b81d60e106b6082140d1fe0fa07c03c41dc0e60708340182041e106b833c192085fe068033419209f04281bff8122085037d801c00d0064821410005e0280082140d00498003f41f20c105f02d01600a00206082bc10a061010ff830415c0a00428042000ff070834018209f0474280c40234c036016c0a004d022006f3c180085010ff82fc1680b304ff883b81d60e106f035819e0c6bc02000f2076034015c09204101bc001fe0ee073037817c0b4059827c11d0107703841960c705f02bc11c085c004281840439e0af0488216000ff077039016609f042e082c015e0ad05482161404201f008ff83c41c20cf06082f8141a00af048823810b1e067830015e08f04281ff8419e0c1057821403d6a010a041010804764040b520fe03f01cad00e803600d00365e0d980e806dac019c04efe07d835c15609b8003fc1dc0de06082f81760b78003e41d00e506c02e016bbe0c105f02ec1540a004f827411dfc0f106881c40de048017f4030416a0b005682a4111a408002f816a0b00206220480043b01820b505802b415408c,0x11481125110210df10bc109910761053100b0fb60f790f3c0f0e0ec60e480dbd0d730d290cf90cc90c8d0c370c150b980b5c0b060ad70a660a4409d30997094e08f708d5087e084f081307b0073f06c10650062105f2059b0552052304cd0491043a03f103b2039c036a032f02fd02d8029c023801e10171011b00c5007b00560000)) else (if page < 19 then (0x62304001fc0dc06102f01500a002000f803ba11c0c0d406603278833c1820b4054824410900071037013409203801a80c005a0290045a805a8070031d08e2e0de068033c11c08403f81c40dfac4b4c16004001c40c2054024810404001f8003741b20be05a02c01400840205a80d2040017c0b5058008403ffe0ee07303841820be04feb12aa04781fe0c105f81780a802000f803b1186cc2000ff07203781830007f03f41f20e106802fc1680b005702100810007c83d81d00e10608266000fe07c83a01ca0e106c82e016c0b5f1070837019e0b4050027c108071f106483041680910470212f808003f81f40f206c03281840b788c348100077034019e09104201822007102480a40400110077883b81d80e406f034019e0cd0650213e01ea0f107202d00e328034010406e030014804400f0007e83e41ec0e806082d7c41ca0bc05a82c015a08cc4617e08003841a00cf060827c11c08003f81b80a801ef1072034019e09f0426232aa06cc222080038815008202000f803a000ff07e83b81c20d00678283641a407703841a00cf048821009d88c2fc08003f81f40f206e02f015003ff20f1070833c1820b40427883b81d00de067832418c0c40427f83f41f20e105a02cf7783fc180084040ff83f41f20e105a82cc0f8078cbc1a407f83841b00d005f814009a03bed674107882d010808103881872f85801e20d106782000bc0500104001820bc05a02c015e0a00206222bfe5e08083401820b0053807c01e006ff07883b819e0c105d82df1100d0038018ba05b014009e04101d00c005202000f804401d0006082d41600af03f0103c41920c105a82c01520a60447883841820b004882381116004001840ae050010007c0336a0aa811004e02600a0030016808002200eed05c02d415a0a90534001e20ee06e83601a00c906302c0153b00c1054828013209604469d06f81c40de060cbe57e08803c41c20d102800c004000e8003fc1dc0de05f028013e09a043e5e0bc03fc1ee0e704001e40d0058020ff83f01f20f107383901b17c04001f40f406c03280ec06bc80e206f03201680ac054027e802800e006e030014808002200e003e5e070828408197817403aee07603781a00cf06602f016a0b005682a8138090,0x199b190e18cf187917ef17bd173d16b0163f15d9158314f6149d140513ae133012c0126a11f91186112f10b2106910050fae0f580ea40e5b0dce0d6a0cf90c790c230bb30b6a0b2b0ac80a4809e2096f090b08f30880082a07f80761070a06a7065105ed05600517049904430404038403130293023d01d9017700fb00c900a40000) else (0x10007f83b81c80b704fc001fe0ee07202ec13ffe0f1072038417c0bb03f4f824411e084cf048823c1099e09f0478213c41da0e6066c001fa0f906c02f41680ac054828010807c03c01033c15e08f04257827c11e084e806683241820b405802a41220840087f83bc1c80aff1076839815be20ef072033ffc1e20ef07277839019e0afafe0910450224068028d005802bc14009104640017c0b305802ac14e0a002057824411e0848a0430213901680ac0528093a81cc0e4e405a02a014a0248003e41ec0e806c030416f6981820a104c0042d3155022007102800b40400110075a804f02400c2021c105802140e2049fe06b81f80b5d042000f1058028013e09104001fc0e206e02f01400810007702f81600af05002380814803401840ae050024811808988c1c00c004f0087841820ae042e082dc152085de06082f81760b705a827c11e084c105f02ec16e0b404f825c109820be05d82dc13e09104240017c0b405802b414008402040017c0b405802a41400840204001f20be05a02c01400840205540a701b80bc050027803801a009e820fe03f62202ae8030417c0b4058028013e0918003fc1f20e807282e016e0b58003fc1dc0c105f027c12208eae0177f83c419e0c105f0244109d08d3a5540a703fc1e20ef07001c40bc05400762308003801ac0be05c02d412c07f03b815f7c1820be05d82dc16bbc0be050027c12208e04682241096a0aa811005a8140092030010004401dac4b500b503c81840ba05902a6b10b0040418208003081780a8050010554088014006002d014808002200ecbe160070034412208002f01400414808801a00a004902200c0040011003e5f0b003801820b4058028012208e04202000bc0500107403941b00d6068033819a0c9f106682d01600a00488238109ac41fe0f705b81840b2054,0x14d9148f144513ef13c0139113621333128e125f123011b311841155112610f710c8107c10330fcf0fa00f7e0f420f200ee40e8d0e4e0ddb0d9c0d600d310c7d0c190bb50b760b470b180aa80a4509ef098b092708c30850082b081307b0074c06e806d3067d05e30556050d049d041d03b7033702c4025101d3011f00bc00590000)))) else (if page < 23 then (if page < 21 then (0x7883981b80cf0668328119dc0e405f02dc1600af04f8213b817c0b005782a813e084cbc1b301ae5e0d982d6000ff07703901bc0b405982bf4e032016c071034010406002f014808002200ee040e006b83300bbfe0fd07883901bc0beee07403781a00cf064831818808f0427f83f41ec0f1072038419e0ccfe07e01f00be01fee072032c17c0b00578238109dc0e406f034019e08e0424001fe0ee072037817c0b4059ff83c41c80e105f02d0167e20e406f033c19a08e0426803241820b4058024411c0840085a02b01500a501680a7b81bc0d0067833415e084f1077037819e0c90470213c41dc0de0678334192084f106803341880b0056828012208f0424001fe0ee072027c074036ce04800bc01f888120010cbc1b305d02da000e106803341920c105a02c01400910420120021a00b405802a413e091d006683241600a004882381099c09000f803eb812001f007c001fe0fd07703901bc0be8003fc1c80de068033c11dfe0fb07b839018fc20be05d82d013e08e0425d22d4dd02d3e9c06601334e032009197816c036ba45a704f007ae8027803d6a413c01eaaa0900086b0067013b401900be05a02c015e09f04882139019c071037819005f0007f83901bc0d006782fbc41dc0e106782d013e084ff07883901c20bb05781fb841a00c905802b41320910478213b81c80be05b82c015e08e0426803201600ab054024411c08604272034019e0c905d02bc1580ab0470213b81bc0cf0648244109bc0be05b82d014009f0470213b81bc0d0067833411c084d005a02c015a0a00488238021dc0d006782f813e08e042013803dfe0f1072038417c0b78003fc1dc0e406f02f816ffe0b705a027c12208e0426783301920b405802b41420910470220108010,0x140b13b5135212fc12d712b2124e11b41175112c10af104c10100fad0f570ef30e9d0e470dd70d8e0d380ce20c8c0c0f0bb80b890b640b320a8d0a4409e109b20983092c08d508990843082b081307ee07c907a40772074d0728070306de066e062505ce0578052204b2044f03df0362031902b6026001fd018d014400ed00970000) else (if page < 22 then (0xff070830016a0a1ed611f08003841bc0d006482000fa07a03b01b00d004101e00de3c0ce05d02400a802000f804001dc00ce06082d415c0a103881b80bc04e02080c005a02000fc001ee0f107703901ac0d006683241820be0578244109d08d625a807882bc11c08804001fc0a804101d80dc05a02a014807ef01600af056829c14808f04277039017c0b005782b411c0848003c41c80c105f02d01600a80528280108071c440f7067030416e0af053821809c03c010622077039819c0c105f02dc1640af04301fc0ec04e014809804001fa081a00bc03801800a404c02000f805800f0007f03c81c40dc06102f015c0a00208003f41ca0e006602d6000d0067030416c0b005602a014009f0488210083c00ce06082e81700b7059027c10007f03701b00bc05001e00c005e02d0064001820b3058028013e09104201078413e091aa80ae04001fc0dc05e02d80f007603000fff03841b20d606082f816e0b204ceb104001fc0fa07903701780b005702a00e006b8883660c1010eb109782000fe06e02f01500a004f00762201a0087f816a0b0057028013c040aa814e070033819807103701800bc04f0076803041680b3058028013e091fe078834019c0b005002441080710378103660fe06702e816c071037ff03c41c20b404882100e206f017c001fe0e106803041600a00420102000c105f02d01660b0050027c11c08402065e05b02000fe07d03c81b80bc038013005a000b505802800810007083401820b4059827c109bb825e08003f81b80bc050027803b1104400a003401800b404001100765e31106cc2220c003880c005e029010003a220c003880dc06002f014808001d0007083401820b4058827c109978180035c440c105882471103381820b103881840bc04f0107c82e416b5fc1c005f027e5e2aa04b817c0bc05c02dc16a08403700c005e0290076b109782000c2054028008003e00eee06082dc1600af0568238109c00ce060028412207102080dbb01ca0d006703341780b00568233e01b20d60640286000fb07b83841a00a0b001e40e206102f015c0a0020ce04f024001f0007f83b81ac0c105f02ec16a0b004f0242000ff07c83b817c0b805b82d7480fc07c03d416988815802cbf411005602000c205e02800c004001f00880380170107883040fc060d202040c203a01b45014009403001680a804001a0088038017a00b0050027c12208cc44085,0x1b701b341a6619f51937188517aa174716e4164c15bf14e4145913dc139212ed11fb118a116810db106b0fd10f9f0f1f0efa0ea40e170db40d2a0cd30c630bf20b670ada0a9d0a3909c6095308c6085507f107cc079a0727070506d3061f05ac054904e60476043a03f0038c035d02d2026e0231020c0165012800eb006100180000) else (0x6cc23c11002f014006002000f804401db307f033815e08f018008003c011fe067017c03f9809c048023c11bca0bd05682a413c09904480c003e011fe07002040e2041ec07502f01740b005702b41498882200ad046822c0a0030010003a000ff07703901bc0c105bc001fe0ee06f03581820bbe003f817c03f55028205e02080ec066030017808003e00ecbc14106782bc12202000f803b2f047819e0af053824410e037010007c01c00bb4c55408801c4092030010007c023ac428208003881840a8049020808003e007d3865e31103b81800be05b02bc140091010007f2f06901e20ee057827c1239782800ee057827c10007e03881a80cc03601800832f05001dc0c0057827c10007101b00c00419782800c0040017408203701800837c19c0c7053821b4810005802781200610200086aa03380e206e02f014009e030017808002200ef1067030416e0b004702100fe071037c001820bb05b82c014009f04702131183f81c00d1064030413e0718003f81e40dc068030817809203801bff03801a20cf064030413e071d6217e07f038010006e02a00ec06f88818206101080467413606f028013e08e03f817c07803b01c00dc064026afc11004802100a004d02480c005e020008d200d00610280124088019008e220b002000c205e028013409203401077033c1900be055829c13e08e045ff83841a20c104f81c6aa05381980c803701780a004f0077f83841a00c1057828311047816a05e02d807c01d55023c11002f014006002000f804401da74c440ff0708338181fe0f107703841680b3050027c10940060020006a03301065e0a003001740ac04001c4041dc0e406f034019e0af0424b00d806501e00c005a0290065802820f106783000e206f030817808203401000700317a03d81a80ba05a01e80cf58847c1e20cf06002780e206f03081070013c0610208086bf84001fa0f106082ec0e206fafe1600a003b81a00c004001c40bc050018008003f5fc23c071037817804001f0076cc2200c805a82400a0030010003ad386cc13c01eee065831c17c0b0057823810969c3660b404f007bfc1dc0e106803381900c005a0278120084028013806e0300107f83841a00ce064830014209904265e0d98300150090038814006802f010006001df80ba056010407bd80d0066831014209dff070830014209f,0x1ab71a3919c81999195d18e018a4184117ce1777172016f1166415fe156414f1146413ca137112ca123d11ca118e112a109010130fa20f3c0ebf0e5c0de90daa0cf80c6b0c070b870b170ace0a5b0a1209b9093908ed087d083307cd077707130661060a058a054e04e8044103db036a033802d5029601cb015b00c10085003c0000))) else (if page < 25 then (if page < 24 then (0xf1073034019e0ca06402bc14e08e8003c41dc0df068033c19a0ca06402c013809104277037c1a00cf04f027013608eddc65e0a7050023c0ac04001b80bc04f02080c004001f0076ee311047816a05e00f803aaa04b825006e034010406e03001780a401fe20ee06803341920bb05802bc122084ee06803341600af05002441099783480e10508247b81c20d7068033c1980c90478213c41c80e106f03581a00cf06683101099783480e1050827efc0e507003641ae0c904001fc0dc06002f5540bf81b80bc030017808003e00ecbc02100f8047c41c80cf066832418e0aa0426220a003f81c00c004f01c40bc030017808002200ef107703b41d00cf066832411c084c440e90678334192020aa816102f014006002000f804401de20ee073837819e0c90620212aa04780de06102f014009e030010007c02200ece030817c03fac42c014e04001b80c2050027808001d0007f833c15e084038c001fe0fd07c83b81bc0bef1070830415e09f04201c7c41dc0e106f033c1600af0424001e20e106f0370182091d2040017c0ba05b02c00817e0afe846b1080830410007f03881840bc0540280082c00fe07883801600a0048823810808003f01c40bc0500278124082020cbc0c105b02400bc050024810407602000fd801c00d006082c014009e04882380e205e028010404001ed982d4120041010df010007f03e81d00d804101deef060021010207ed626220d9830017e08003001780a0030010007c02200ed6216008f02000c205e028008003e00eaa814102f014006002000f804401d5fc34814008f030010005e01d80c004001fafc09000f803f2f96a0afe14108f033c1800af047021010007f03881780a805001b808003f4007f033c1800bc05d82bc13c09004702000e203701000432f84781800af04802000fe07102f00dc04001f008eb104f02140fe05fc441a40a0030010002d0100062800c004000d4066030016f0833c1680910426b10d203381800b405602000c205e02a014009c04d010580278122085007ff03381980c005a02c015a09e048823401fac019c09e007e220a0030010003301800b4052020cf05a02bc140091047021ff81c005f00ff202d01580a803600c005c00d8882800c004000cc06002d010006278120085007e22048007c01ffa0f1068033c1980c105f02c015e0a80470213b81a00cf066031815608eee06082d01660b005782a411c084,0x1b781b081a631a00193f18e6185917dc1779173a16ca164d160e1583151014de147b13d41364131812a5124211a8117910f910af105810020f9f0f480ef10edc0e420d5c0ccf0c100bd30b6f0b300a7c09fc098908fc08ca07d50716066f063005ca057305370483044703bd038b031802c20293023101be018f015d00c600700000) else (0x27412e05701e80dc03c01d80c005e00bd2050018008001b80c00400179d00f0076032015006a800c004000e00600208883c41800ae03880e006002f015008001d40060020007803001050010004101e00e0060020a0030010003c01c00c2b00d803c01800bc05a02a013009001d2e01800bc0540260074b80dc03001780a801d2e03700c005e02a0134d8070037019009802d3a03d00f007602a00d4780bc02000f806801d1e010007c0340160074780bc02000f805801d1e02f008003e01a00b5f810007f03b01b80bd7e04001fc0f406e02f5f810007f03d01d80bd3603b00e006e02600b4d80ec037019009802d6a0afc11005a824010805002680c005e020fe068033c1820a104f024405e01e8003c41a00cf066832416009104201c75884bc10007f03701840a0020fe067830416809e03080bc03da407f830417e0bd05a7883b81bc0cf06082801220848003fc1f40f6078833ed3030012008002800ec060029008803b1103c419e0c103f81c40c205e02b00bc03e00e003f702c015e0aa04762207883b819e0c1017803f5881a80cc064a001e40e204101e00c0052020d6265f078838419e0cd06082000e2054020da8088033c16a08f04201400920300107883901bc0d7068033c19a08b0426b132f96a41e20e1067833410007102a010758974c1e20e505c02d416006a017809e000f1070833c19a0c9038eb104001fc0fa07903881b00d005e02a014006002f8003841bc0d00668304168084bf61b3f106e034019a0ca0640232000ff07e03b81bc0d906b834019f0007083781a00cd05a0280109e20de068033c19a0af0424001f40f406c02e01040780380180083e01ee0d90640286000ff07d83b81c20d0067830414009cafe09c04c010404201fc461b308f830010006e01800bc04000ef1070834019e0cd06482100e3e20d006783341920af04702100e30006082f816003d010d5409701b806002f01680a401d0007083781a00c906082d0109e20ee072833c19a0c904277034019e0c104f821358955029c11e037015009e02000f803b2f03c41c00d006783301920c105a82bc122080034018006001f,0x185e17e0177c173216e8165d161315bc157214f514ab1461141713cd1383133912ef12a5125b121111c7117d113310e9105c0fec0f6e0f080ea50e5b0df80dae0d2e0c870c4b0bf20bc00b5c0acf0a4f09df095208d2087b07d40770075807020691062d05d7055a051e04a0045403d40371030102b7025101ed0197014e00ce0000)) else (if page < 26 then (0x55408f01b80bc05002780c005e02000f803a800c004001c406e02901062208f030414209102f006801d600a603f81e20e003881bc0be05002680bc04001d0067f038019c05faa811e02f012c08e02000f803a5c07103700bc05a02a0076220a0030010003b01800a4041a70b4c0d1067024410007f037018409e0200077003380fe05fddc5a60b002000c205e0280124041bb8b4c16004001840bc0500278134041c005f027807f5882000e406e03081500a004f010007c01dac4b5011e02f015007602000f803b58969823c061010007c01d55025e06e02f014009e02000f803b7715500d604f025811fa003940d4066a0030010007101d80b404169825e0c00400140060020008803a5e09e03f814009e01e0076ee06b816b5885f810007f03e81e40dc05e02a6b12d304780bc054010007c01dd08e0655409702d014a08403700c005e02d0076b12aa04780bc05401d808003e00ed6255408f01780a8037010007c01dac42fc16004001fc0dc06102800835885c410007f03701840a0020b4c1b30a0030015808001800b0052020aa811e05b017807602000f803b7701680ad7e05b02000fe07d03c81b80bdbb8aa811e02f008003e01d008eee2aa04780bc02000f807401dbb8aa811e02f008003e019008eee2aa04780bc04f010007c033bb8aa811e02f008003e0190076ee2d3047809e02000f803b77169823c05e010007c01dbb80be04f00ff160720192d3050018008003c80ec060020b4c14006002000fa0370180082d3050018008001b80c005a020b4c14006002000fa0300148082d305002200c00400140060020008803aaa04b825006802080ec06e03001780a402200eddc0d602b70207001839f03a80d5d001d40e6035019a400dc05001800bc05a0200088038017b80bc05002780c005e00e006802e78120050018009c04001f00d004400fb80a004701800bc040011003cbc10007f03701780b6050027803a3c0b602f00ec04001f007001f3812008003f81c40c204f017808002340088030010005002080c003201100752023c06802f01600a0049010007c00f5501d407a03601ac09e04d01780a804d55023c05e00f8074034011,0x18c3183617df177916c71698163215db157514db14ac143913b9138a12fd128a123111be1172114010e91076101f0ffa0f870f210e870e140da10d2e0cc80c480be20bbd0b590af30a8d0a2709c1095b090208a90877085207ec0786072006ba063a05a0057b0556053104f2047504060389032702b6025201d5015700d900590000) else (0xddc6b032f1888aa814008f03f81e20c105a02b014009104201f80dc05e02800c005e02d015008003e018007622060818404201faa814e07f03801820ae04f82440fc06e00767830415c09f0488213f815c085aa812f070030012206e01800bc05a0100077f82ec16809f0488212c014e0a004781fe0e0060021010006e016808003801800755407081b806002f01680a80214007f83841800b501855408f040019c0c105a82c014005e027010403e00e9782000dc06501e00c005a02a96019407803501800b405555025e0fe06702000dc054010007c01d55012006e01800bc05a02a0086b109781fc0dc06102f015009e00ec4657f07f838419e0c1042008403f88c3660ff07703841a00c10425540b004781c009e048004001d88c1c009e04801840435500dc03001780b4054010007e232bf83000fe06e03080c005e02d0157f03801a20c104f824410804e020c001a00ce06082d41580a604f824411c0870420107fc19e0b404f821003db207f833c122084cf05a027c122084a3c3c34bdc0e907383781ba0d006783335883f80be05400fd5407603701ac0d0066821005a011006e230d985f82f817808083c41c207f03a01b80be05c02c01075895500a804f026812c08fac42c011e07002000a002000f803ba11698aa8141072838019c071028008003e00eaa811e02f008003e00e0068026aa053013c090036017c0b605002680c004e02000f80475885f82000f107783801a00cf06482f01700b5048821010007f03881780a801fc461b30a0047818008002a00c004001f00755407702d810007e03601a80d0066028013c08203b01b80c005c029010007c03801100750010004101c00c005a02000eeb12aa02000fe07903701780a8037010007c01d9782800ac04000e006002000e0062d3030010005e02800c004001f00c804401d88cb505540b084001dc0e006f83581a00cf06482f81780b805a82100fe05e02a008003e00f,0x163014d31494140713be139c130f12c6120711a1115710b0104c0ff50f750f0f0e9c0e290dc30d5d0d110cab0c2b0bbb0b160acd0a900a540a4d0a460a3e0a3509d209930913085207f9078606ec068605d204d00443032702c3022901b601290000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1712 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3180 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x400000000000000100000000000000000000400000000000000400000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000400000004002000000000002001010010002001040004000400100000001a40181004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3181 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3181 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3181 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3181 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3181 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3181 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3181 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3181 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3181 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3181 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3181 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3181 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3181 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3181 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3181 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3181 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3181 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3181 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3181 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3181 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3181 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3181 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3181 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3181 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3181 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<3181 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 48, refAt (1664+i.val)<3181 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1712) : refAt i<3181 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3181, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1712) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3181, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1712
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x135823b804d60d6e013584d7804d6135a0135820a804d61926013584d5804d60682013582ed804d60abe0135829d804d60ee201358213804d6026a0732823dc172408f703ab023dc179c08f705e306ae40ebe1a5203af869180ebe01fe03af803b80ebe024a03af81d7811ee10e6047b823d8122e144a048b81d58122e1992048b86658122e150e0aa2823dc34a408f70cff023dc15c408f70819023dc2f4408f705e3023dc104c0bcd03af869480ebe075e047b866f80ffa07bf033901efc355407bf00c701efc03fc07bf007701efc049407bf032f01efc075c07bf09cd01efc0f7c08f705e7023dc104c08f70573023dc173408f70d29023dc104c08f70873023dc11ec091705c90245c2f4409170cff02b8411ee1a4a047b84ce811ee1a5a047b84b582c4207bf0d2901efc349c07bf054301efc0cbc07bf05e301efc29dc07bf081901efc226c07bf0d2d01efc337c15f101b58692806d61a5201b58183806d6044a01b5807f806d607be01b58143806d6052201b5814b806d6166a01b582e4806d607fe01b58512806d6080201b581fe806d6075601b582f3806d60ae601b582f1806d6082a01b586ae806d60abe01b58551806d6036a060081efc34a407bf0d2701efc349407bf030701efc089407bf00ff01efc01dc07bf012501efc1a2407bf032101efc11ec07bf025101efc093407bf03df0245c0fa4091705e70245c104c091705730245c203c091704150245c17f40917055f0245c1804091701b50245c1f440917099b0245c122c092b05c9024ac15341889048b86948122e0bce048b82098122e0e1e048b83898122e1056048b868c8122e0b8e048b8522817a207d305e301f4c240c07d3081901f4c3574198103df869380f7e1a4a03df82e680f7e075e03df81ef80fa607d2048b82b98122e0a32048b82098122e1a5a048b82f38122e07fe048b82f18122e159a048b85fb8260a08f70d29023dc348c08f70d27023dc349408f70307023dc089408f700ff023dc267408f70477023dc104c08f70893023dc179c08f705e3023dc177c08f70819023dc175c08f70cdf023dc28dc08f70d5d023dc25bc08f709830566411de1a520477803b811de024a047782b9811de101e0477820a811de0b9a047782af811de0c02047780da811de08ee047b81d5811ee0b92047b868b811ee0bce047b82f18357208ef0d29023bc049408ef07d1023bc203c08ef05fd023bc03fc08ef007b023bc2f4408ef0c0d023bc1f1408ef0d49023bc1f340e2d01b58692806d61a4e01b580da811de157a09348063c3494018f0d270063c0c1c018f02250063c1564018f01cf0063c094c018f08c30063c27e4018f09a10063c0b54018f0a830063c26540d79005386938014e1a4a005386a18014e1a6e005386798014e1a9e005386aa8014e044a0053807f8014e0672005386ab8014e1ab6005380298031e13f200c780e78031e1ab200c7867b8031e011a00c78063811de11260477823b811ee06e2047b80d6811ee16ea047b8566811ee157a0982823bc34a408ef0d27023bc349408ef00ff023bc1c4c08ef070f023bc179c08ef05e3023bc269c08ef019b023bc05bc08ef0c59023bc316c08ef0c8d023bc127c08ef0499023bc11dc08f70495023dc23bc08f7013b023dc059408f70579023dc04c408f7057f023dc1b64146100c786948031e1a4a00c786938031e19ee00c780468031e0bce00c782f18031e134e00c780e78031e13f200c781128031e0ae600c782e68031e035a00c786258031e1a8200c7856a8031e15a200c7844d8031e067a00c78063811ee1a66047b8523811ee14ba047b84c1811ee0d7a047b81dd811ee1462047b81fa811ee063a09788046c349c011b0d290046c0494011b04130046c1724011b05730046c1734011b01ad0046c1f441a81005386a78014e00a6008d85c780236075a008d840c802360762008d8434802360bc6008d82098179a00a70d270029c34a400a70d370029c350c00a70d4f0029c33cc00a70d550029c356c00a700ff0029c01dc00a701250029c0cdc00a700530046c1c3c011b07130046c3354011b0cf50046c0efc011b05cd0046c06b4011b07d10046c023408f70ad3023dc178c08f7041302f340efe1a5203bf869380efe0ae603bf855c80efe082603bf85ba80efe0bce03bf844d80efe0bc60ad48029c349400a70d270029c34dc00a70d430029c353c00a70cf30029c355400a70d5b0029c0ce400a70d570029c089400a7007b0029c01dc00a7047b0029c173400a703af0029c0ffc00a705730029c0a1c00a709f70029c104c00a705e70029c178c00a70bf70029c150c00a7097b0029c260c00a706890029c0efc00a703f70029c0c8400a7013f0029c14ac00a700530245c2b4409170cb30245c32e41251047b8692811ee1a4e047b8694811ee0672047b86ab811ee1aaa047b8112811ee024a047b8222811ee1452047b81d5811ee050e047b84fb811ee1892047b8627811ee159e047b85dd811ee009e047b8026825da088b0d290222c3494088b0d270222c0494088b01ad0222c1f44088b03390222c355c088b02250222c05bc088b03370222c0234088b05e30222c25fc088b05e70222c0cbc088b05890222c0124088b05c90222c28d4088b089b0222c2b3c088b02870222c27dc088b0c250222c25ec088b0a5d0222c260c088b05db0222c171c088b05e90222c04fc0ad9008d8694802361a4a008d8693802360336008d80d68023618b2008d824f8023618b6008d8092802360fa2008d80698023600ee008d86ae8023618c6008d862f80236198e008d86a2802360e02008d837f802360916008d823d802360826008d822880236088a008d861f80236171a008d82f380236011a0d0486adc349c1ab70d2906adc34941ab7033906adc355c1ab70cf306adc03fc1ab700d306adc01dc1ab7033706adc26a41ab7040b06adc157c1ab7041506adc15cc1ab7041306adc179c1ab705e306adc356c1abf03b506afc2e3c1abf0bf706afc150c1abf0d5d06afc32cc1abd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdf82f18037e15aa00df85688037e113600df805c8037e1a8e00df84be8037e01c200df806f803ae0a7600eb8075832fa025f0d250097c34a4025f0d270097c33cc025f03af0097c0c1c025f016f0097c03fc025f047b0097c04d4025f05710097c0eb4025f08190097c178c025f05e70097c104c025f081d0097c206c025f0c390097c04ec025f0d490097c0594025f03450097c030c025f05790097c04bc074b065f01d2c0e940767023901d9404d61a4a01358694804d61a4e01358679804d601fe013581d7804d608f601358389804d6060e0135803c804d61aba013582c4804d60092013582f1804d6146a0135844d804d6157a013582f3804d606ea01358612804d6082601358327804d60ae6) (ReplayFast.packedGroup 2 0xdf86928037e1a4e00df86948037e067200df86a18037e1a6e00df86798037e1a9e00df86aa8037e00a600df80638037e044a00df807f8037e00f600df81ef8037e036a00df84fb8037e075e00df80978037e081200df82e68037e193600df81ff8037e0bfa00df82b98037e0e1e00df83898037e082600df866e8037e0bce))))
def a0 : List (Nat × Nat) := [(41,0x2aa03f80dc03001780b4054010), (70,0x34e84bc1c00ce03f81b80bc00e), (99,0x1fe0c1057027c122010), (111,0x55404201b80bc03001780b4054010), (471,0x155025e0e006702780dc05e01800bc04000e), (479,0x1bb825e0fe07003040fe06e02f013c04200e), (500,0xcbc55408f03041740b604f01840bc00e), (546,0x55409783f818209e04881fc0dc06102f013806002f016807c02000e), (573,0x19c0c104f018409c021)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b819f8016e0a3e005b835a8016e13ca005b826f8016e105e066e8026c349c009b0d250026c27dc009b05e70026c104c009b080f0026c17f4009b05730026c1054009b01390026c04ec009b013f0026c30b4009b05e90026c2794009b0a5f0026c17ec009b0c4d0026c09c417f900458694801161a4e00458692801160076004582dd80116125e004582f1801160bce00458209801160ae60045820a801160abe004584d480116144e0045809780116034a004582e68011606720045869a801160b1e0045800e801161ab20045840f8011600420045806180116035a0045866280116008a004d82e880136146a004d8020801361136004d82918013612fe004d800d80136003e004d8479801361896004d86348013613ee004d8112801360d7a004d8344801360642004d80268016e0272005b809d8016e027e005b861c8016e0bd2005b802d8017e1306005f80dd8017e067a09de8026c34a4009b0d250026c349c009b01650026c013400bf033d002fc14ac00bf048f002fc017c0333037903584030e1a4e00c386948030e035a00c380918030e03320cc68026c3494009b0d290026c0894009b09870026c1784009b01230026c02e40e2d00458692801161a4e004582c78011613ee0045811280116125e004582f1801160ba20045851a801160bae0045851b801160a26004582a18011612f6004584c18011614ba004582ed801160bd2004582e380116027e056c8020c349400830d270020c27dc008302250020c178c00830c250020c1594008305430020c25ec008309830020c2974008305db0020c17a4008305c70020c04fc0ad90021802080086008a00218024800860a4a0021844d80086146e002186128175a003b0d29000ec349c003b0d25000ec00ec003b0a27000ec16ec003b092f000ec178c003b05e7000ec104c003b0573000ec1054003b055f000ec26a4003b012f000ec0694003b05cd000ec34d4003b0225000ec06b4003b080f000ec17f4003b058f000ec148c003b05c9000ec06a4003b0323000ec1e94003b081f000ec073c003b0a83000ec0c84003b001d0010c2f04004303130010c0c54004307730010c1dc40043013d0010c334400430c290010c0664004301330010c1c5c004307b50010c030c0043095f0010c15941135001d8692800761a4e001d8694800760076001d8513800760b76001d8497800760bc6001d82f3800760826001d82b980076082a001d82af800761352001d809780076034a001d82e6800761a6a001d8291800760b92001d80d4800760f4a001d840f80076039e001d8112800761506001d819080076003a00218010801360646004d80d6801360b1e004d819b801361386004d856f80136009a02358634808d6066202358027808d6099e02358698808d613ae02358398808d6097a023582f4808d6027e02358127808d60e92023585a6808d6046a026f82f2809be01660ae08127c349c049f092f0127c178c049f05e70127c104c049f05730127c1054049f055f0127c26a4049f05cd0127c06b4049f05230127c092c049f024f0137c179404df05c50137c02cc04df0b450137c06640e2d004f86928013e039e004f81128013e148e004f84d28013e049e0ae28026c34a4009b0d270026c3494009b02250026c06b4009b05e70026c104c009b007b0026c312c009b00c30026c0134009f004f0137c1c5c04df08f10137c04fc04df033d0137c260c0bd101a98693806a61a820cf280d2c348c034b0d2900d2c349c034b0d2500d2c24bc034b05e300d2c179c034b041300d2c15cc034b041500d2c157c034b09a900d2c163c034b052300d2c0ce4034b033700d2c2b74034b029900d2c15bc034b081f00d2c0944034b07a700d2c1724034b0cf300d2c2b4c034b037100d2c06bc034b01a900d2c069404df059f0137c226c04df07710137c1dcc04df02250137c159404df096704d6409461a4602518693809461a4a025182b7809460532025182f1809460bce0251820980946069e025184fb809460aaa025185ce8094609a6025182b2809461136025182df80946128a025180d780946186a025181128094606320251816580946124202518344809460ce202518190809460cfe025182518094609820251829c8094609c6025181378190a025f092f0097c178c025f05e70097c104c025f080f0097c148c025f087f0097c04bc04a308690128c347c04a30add040f404be1a4a012f8691804be125e012f82f1804be0bce012f8209804be0b1e012f8291804be01be012f81ac804be15ba012f8182804be103e012f83c0804be0b92012f81668256a01bf092f006fc178c01bf05e7006fc104c01bf0573006fc163c01bf0523006fc173401bf0aa7006fc1ef401bf05c9006fc207c01bf0d2b006fc15941a59003b8693800ee1a4a003b819c800ee1a6e003b8679800ee024a003b803b800ee01fe003b86a1800ee1a9e003b86aa800ee00a6003b8063800ee01be003b81ab800ee01d6003b80da800ee0bce003b8209800ee025e003b82b9800ee065e003b82e6800ee0076025181d68094610fa025182e480946059a0c4480dac03ac036b05e300dac2064036b0ce700dac04d4036b0bd301ff404d61a4a013584ce804d61a5a01358128804d6049a0a4a8097c104c025f05730097c1734025f012f009ac269c026b07bd040c404be1a52012f8692804be0826012f82b9804be0b9a012f8075804be06ae012f8097804d60ae2013585e8804d60b9201358166804d61a5a01358622804d60aca05428097c34a4025f0d250097c349c025f080f0097c15cc025f04150097c157c025f06010097c1734025f0bd30097c345c025f0d2d0097c1594126900eb81c2803ae150200eb81c3803ae06fa00eb82f1803ae0f7a00eb82098179a01bf0d27006fc349401bf0d29006fc014c01bf0d43006fc34dc01bf0cf3006fc353c01bf0d55006fc089401bf0125006fc0ce401bf00df0075c2a0401d708db0075c230c01d709c70075c178c01d701630075c0cbc01d703810075c262c1195) (ReplayFast.packedGroup 4 0xdc34a400370d27000dc34940037003b000dc289c003705bb000dc24bc003705e3000dc179c00370413000dc15cc00370415000dc157c003709a9000dc04bc003701a5000dc173400370d35000dc0894003701ad000dc203c003705fd000dc174400370a35000dc163c00370523000dc0ce40037001d000dc27dc00370d59000dc207c00370021000dc312c00370bc1000dc33140037097f000dc31a40037001f000dc006c008303310020c23fc008308f50020c0104008b089b0022c0114009b05430026c074c009b01d70026c096c009b02590026c0974009b05130026c28dc009b004d002dc059400b7035f002dc124c00b7005b002fc171c00bf0c4d002fc17a400bf0137002fc017c0333056900ccc170c033301b70491404de1a4e01378692804de1a52013782b9804de0b9a013780d6804de082a013782af804de13ca01378687804de15ca013780ce804de0ee601378089821c200bf0d25002fc349c00bf0d29002fc178c00bf0c4d002fc17a400bf033d002fc27dc00bf05e7002fc104c00bf0573002fc173400bf01ad002fc105400bf055f002fc203c00bf05fd002fc0b9c00bf0a11002fc1d7c00bf0849002fc210c00bf04e7002fc17dc00bf05cb002fc191c00bf02bf002fc13d400bf0999002fc2b9c00bf0773002fc1b8c00bf0c5b002fc044c00bf00bd002fc06840e5d005b86938016e1a4a005b82498016e06be005b81988016e026e005b80998016e11be005b82e18016e0ee2))
def a1 : List (Nat × Nat) := [(13,0x7f03400dc03001780b4054010), (16,0x2bf818404201f), (29,0x15500dc03001780b4054010), (39,0x2000d006703041680ac04f8244108041), (97,0xd6212d03f81b80c2020), (111,0x57f07f838012205f), (117,0x70027810a05f), (151,0x57f048817c06002f), (154,0xcbc0ff0678304122084), (210,0x57f07f038412206e02f00bc05a02a), (212,0x1ac40fe06e03081780a804f01780b405400e), (218,0x19781fe0e0060827812205f), (296,0x311838419e0ac04882100fe054)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8694801360b7e004d81ba801360aca004d845c801360ab2004d82f1801360bce004d8209801360ae6004d820a801360abe004d8612801360bae004d851b8013606e6004d8250801360bfa004d82cf8013614de004d83e28013610fa004d849e801360ee2004d802f80136113a004c802fc348c00bf0d27002fc16fc00bf059f002fc336400bf0c79002fc02640f7d00518691801461a5200518692801460b3e00518643801460ab2005182f1801460bce00518209801460ae60051820a801460abe005182df801460aca0051821f80146070a0051802d801460ee60051818080146009a005186a8801460a7a0051848981df2009b0d230026c3494009b0d270026c0c04009b05590026c178c009b05e70026c104c009b05730026c16fc009b05650026c0dd4009b059f0026c0cbc009b00510026c1734009b0b2b0026c0b540ef900458691801161a4e00458692801161a52004582df80116003a004582cf80116003e004582dd801160a82004586798011600ea00458025801161622004580cd8011603220045807980116030a004582f1801160bce00458209801160ae60045820a801160abe004582b280116064a0045819c801161aae004584d480116035e00458022801360b92004d801d8013608ca004d82338013608d2004d80268017e065e005f80288017e0b9a005f82a98017e00b6005f83b98017e0622005f83be8017e0526005f81468017e0b8e005f82f48017e002a0878802dc349c00b7013d002dc02f40f29004d8691801361a4e004d8694801361a4a004d82f1801360bce004d82e4801360b3e004d80d7801360b76004d82a0801360826004d82b9801360b7e004d82b280136064a004d86448013616a2004d8430801360b9a004d81ab801361a36004d82f4801360a7a004d84898307a00970d290025c349c009703250025c1e1c139500458691801161a5200458693801161a4a004582cf801160bc6004582f3801160826004582b980116082a004582af801161352004580d7801160672004586ab8011602de004580698011600ea004582df801160aca004580228012e1896004b84308012e18ea004b82e68012e0bd2004b805e8012e0a7a004b84b08012e054e07728022c3494008b0d290022c349c008b05510022c179c008b04130022c15cc008b04150022c157c008b032f0022c0144008b05cd0022c0a14008b0a1d0022c0b4c008b083b0022c1d44008b0c1f0022c1df4008b07710022c171c008b07cf0022c04cc02c9001f86918007e1a4a001f86948007e1a4e001f82f18007e0bce001f82098007e0ae6001f820a8007e0abe001f82df8007e0aca001f82cf8007e003a001f81928007e0a46001f82c78007e103e001f800f8011613520045869a80116035e004582e6801160aa6004582ad8011600760045814280116143a00458169801161076004583a880116183e004583be801160ee2004582e3801160bd2004583b9801160f9e0045809980116002a0045805e8011602ca004580b681c5a00770d27001dc34a400770413001dc293c007707c9001dc172400770ad306794007e1a46001f86938007e1a52001f840f8007e0b1e001f82f18007e0bce001f82098007e0ae6001f82df8007e0aca001f86128007e0bae001f851b8007e0b3e001f800e8007e064a001f819b8007e1276001f86978007e149e001f86798007e00ea001f80698007e190e001f82928007e0b46001f8025831d2003b0d23000ec00ec003b05bb000ec289c003b058f000ec24bc003b001b000ec0074003f05bf000fc0dd4003f0565000fc007c008b081f0022c27e4008b0d530022c280c0b65001f86918007e1a4e001f801d8007e0b76001f85138007e0036001f800e8007e003e004582df80116184a004582eb80116146e004581b7801160b1e00458497801160bc6004582f3801160826004582b980116176a004582cf801160a460045819c801160b42004583d38011619e6004586098011601a60d0c800fc3494003f0d29000fc348c003f092f000fc16fc003f0565000fc0dcc003f036f000fc163c003f05e3000fc179c003f0413000fc15cc003f0bb5000fc04bc003f0287000fc27dc003f02cd000fc1534003f0b9d000fc34ac003f0a0d000fc2844003f081f000fc26f4003f0867000fc0484003f0125000fc04a4003f0bad000fc31a4003f0c79000fc02240f7d001d8692800760036001d801d800760b76001d8497800760b1e001d851380076003a001f86968007e133a001f81ba8007e0aca064e800ec3494003b0d27000ec34a4003b003b000ec289c003b05bb000ec148c003b092f000ec178c003b012f000ec0ce4003b001b000ec031c003b081f000ec0074003f0225000fc179c003f0413000fc203c003f0573000fc1724003f07a7000fc33cc003f0077000fc03fc003f016f000fc1c3c003f0713000fc007c008b05c70022c0104008b05cd0022c0084008b0c5f0022c318c008b04890471401061a460041869280106060e0041811280106125e004182f1801060bce00418209801060b1e00418291801060ade004182a5801061586004182ce801060ce20041826980106099e0041814d80106182a004182e58010608f20c5e800fc3494003f0d29000fc349c003f0307000fc24bc003f05e3000fc179c003f0413000fc203c003f05fd000fc15cc003f0415000fc163c003f0523000fc036c003f00d9000fc1eac003f00e9000fc1224003f097d000fc318c003f013b000fc04c4003f032f000fc0084003f0165000fc1734003f00c90561400761a4a001d8693800760bce001d820980076101e001d819c80076050e001d814880076052e001d82e4800760f4e001d82f4800760b8e001d86798007601fe08e4800dc349400370d27000dc00ec003705bb000dc289c0037012f000dc24bc003705e3000dc179c00370413000dc15cc00370415000dc157c00370523000dc26a4003701a5000dc173400370d35000dc006c003b0287000ec0a5c003b05c9000ec2d2c003b01a9000ec1e94103d) (ReplayFast.packedGroup 3 0x59f000fc0074003f001f0022c16ec008b05410022c33cc008b01250022c01d4008b004b0022c2c44008b00450026c0144009b004d0030c172400c30d2f0030c134400c304cd0030c2274123900518693801461a4a0051849d8014602c608da8026c348c009b0d290026c349c009b0d250026c0644009b016f0026c03fc009b00d30026c01ec009b00750026c01dc009b01250026c16ec009b05e30026c179c009b04130026c15cc009b04150026c157c009b05bf0026c2054009b03750026c0dcc009b059f0026c321c009b00510026c013400c307730030c04f400c300bd0030c059400c307170030c1c8400c30d490030c31c400c300110030c0ddc00c300610064c18ec0d61004d8691801361a4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4582af80116190e0045868b801161a1a00458292801161226004582308011608c6004581c28011600b6004582dd8011611d2004583b980116000a0045815380116058600458369801160b8e0045814d83472003f0d23000fc349c003f0d29000fc178c003f05e7000fc104c003f0573000fc16fc003f0565000fc3094003f05d7000fc28dc003f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x118192800460b7e00118612800460bae0011851b800460f060011837c800460022004585bf8011606ae00458384801160bc6004582f3801160826004582b980116082a) (ReplayFast.packedGroup 0 0x118691800461a5200118692800460b3e))))))
def a2 : List (Nat × Nat) := [(8,0x188c2f81600a004782200cd060020006002d00f804401c00a), (13,0x3f80dc03001780b4054010), (14,0xdc03001780b4054010), (15,0x31183000dc03001780b405401e), (29,0xd3a0ce04802000fe06e02a00bc05a02a), (32,0x2bf84781fe0e1068032418209102f011c03e00e), (37,0x1698aa811002080b402200e), (40,0x6ef0b003fc180081), (45,0x2f808003e815408202d), (47,0x311850018008003c80c005a020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x243009bc245c0a9100dd8692803761a4600dd869380376133e00dd85e18037606ca00dd836e803760a0200dd82a580376060a00dd83608037606de00dd84eb80376063e00dd847b80376066200dd81ad8037603be00dd83318037605de00dd8118803760fce00dd81ba80376113600dd82df803760a8a00dd83398037606a600dd806e804de0292013782e4804de0756013782f3804de008e013782f182bb201bb0d27006ec349401bb0d29006ec055401bb015d006ec056401bb08eb006ec1c3401bb03c1006ec0ec401bb03ef006ec0374026f000b009bc011c10b1012586928049609ba0125819a8049606ca0125861e8049617860125833d804960966012584eb80496098e012584f780496052601258092804de026e013981ba804e6026601398182804e614c2013982c080b9a026f0d23009bc349c026f0d25009bc0a4c026f089b009bc16fc026f0319009bc0de4026f02e7009bc13cc026f02b904e8404ce1a4a01338693804ce02620133826e804ce092e0133819a804ce06ca013381b9804ce06ea01338250804ce11d6013381ad804ce13a6013383ab804ce0d8e013380f2804ce047a0ac68098c349c026301470098c0524080d01258691804961a4e012586928049605260125827580496055a012580f48049605ce0125818c804960b7e012581b9804960eae03748079c349c01e70d250079c0cc401e703250079c2f0c01e703650079c0b6401e702d70079c0b1c01e709e70079c16a401e7035d0079c07a401e705010079c07b401e705030079c1b7401e700e90079c038401e706a90079c1b2c01e7031d0079c0a8c0d3100e98693803a61a4a00e98694803a602ba00e98002803a601d200f382e4803ce0b5e00f381fe803ce075600f38449803ce07ba00f382f3803ce0b7600f385bd803ce17c600f38384803ce007a0cc88074c349401d30d270074c34a401d301590074c053401d300dd0074c0fec01d303b50074c103401d303e50074c23ac01d3002b0074c035401d306030382403861a4e00e181f580386029a03f2806dc349c01b70d25006dc12a401b704a5006dc129c01b704ab006dc0dfc01b708c9006dc1b1401b70381006dc0b6401b702d7006dc279c01b705030354403661a4e00d9869280366133e00d985e180366066a00d980ac8036606ca00d9806480366187a00d9806c8036e13b200db84668036e095200db82538036e06fe00db846c8036e0dba00db83628036e05da09e6806cc349c01b30d25006cc348c01b30365006cc0cd401b3099f006cc2f0c01b300c9006cc19ec01b30331006cc30f401b304b3006cc034c01b30497006cc0d6401b3037b006cc0e7c01b30a4d006cc0e4401b3039b006cc275c01b305e3006cc053401b30149006cc0c7c01b304bb006cc179c01b303a3006cc1b5401b30915006cc0c1401b306dd006cc23ac01b30501006cc0d6c01b309e7006cc281c01b309fb006cc274c01b306c5006cc1a9c01b30393006cc198c01b30395006cc1fec01b301f1006cc137401b30519006cc139401b304e9006cc16fc01b30545006cc090c01b3091702a44034e1a4a00d382aa8034e179200d3845680dea01930d250064c08540193020b01c8401761a52005d807f8017601c2005d802e803260c1200c983888032608ea00c98241832fa017b0d29005ec1c3c017b0713005ec0384017b0cdd04be4024607fe009182e68024619ee009181df8102a00f70d25003dc0c6400f70553003dc0a34184d0061869380186027e006181fb801861026006182a981df200230d290008c349400230d270008c00740023092f0008c16ec002305410008c33cc002300750008c0134002300910008c01ec00230a810008c004400c303250030c0ce400c30c950030c263400c308610030c1be400c307090030c16dc00c3053b0030c15fc00c303210030c0c7400c304a30030c323c00c3041d0030c001400c3041f0030c088400c30061005ec0584017b00bd0064c1c840193045b0064c1174019303730064c319c0193089b0064c06cc019300c50064c032401a70379028b403261a4a00c9815b80326057203f08062c08dc018b023901f0402f6018a00bd822c802f606e6089a8030c349400c30d270030c088400c3033d0030c01ec00c303370030c0184017b089b005ec0dcc017b0a79005ec1164017b045b005ec179c017b05e9005ec171c017b0d49005ec1c84017b0413005ec0ae4017b0363005ec04e4017b0c39005ec0d74017b009d005ec14c4017b0517005ec08dc0c81009d8692802760512009d84ea8027609f2009d8276802760ea6009d8359802760d1e009d83458027609c607ea8030c349c00c30d250030c088400c3033d0030c034c00c3007b0030c0cdc00c300b90030c352400c30c730030c0d0400c3045d0030c027400c307210030c0d8c00c3015f0030c04e400c3013d0030c0184017b0413005ec28cc017b0a31005ec0a24017b02b9005ec145c017b09d5005ec13e4017b04ed005ec1d4c017b06b3005ec1a3c017b068b005ec138c0fd500618692801860442006182b98018618720061820a8018606ba00618315801860abe006181b3801860ee2006183d480186056e0061828b801860cde0061827b82752009b0d290026c2b44156d00118691800461a4e0011869480046003a001182cf800460b7e001181b9800460022004d854080136125e004d82dd801360a82004d86798013600ea004d8069801360096004d851a801360ba6004d800f801360bce004d8209801360ae6004d802280136173e004d856882ada008b0d270022c167c008b01af05da4007e1a46001f82df8007e155e001f853b8177200230d230008c34a400230d270008c16fc00230c250008c175c00230a370008c167c0023001d0008c0c94002303390008c178c002305e70008c104c002305730008c10540023055f0008c007c00230a410008c1e0c00230cf30008c3254002301250008c01dc002300750008c034c002301910008c2184002305e90008c0044008b01af0022c01441351) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd270074c349401d303350074c0d9401d30c3d0074c27bc01d301250074c038401d304dd0074c2f0c01d3067b0074c12cc01d309d70074c131c01d30a7b0074c0c8c01d304970074c03a4026705bf0099c0dcc026703750099c04cc026f01e903ab403a61a4e00e98692803a6026200e984eb803a6063e00e9847b803a6066200e985e1803a606ca00e9818c803a60a8a00e98577803a603ca00e980f9803a601d20137814680b9a01bb0d25006ec348c01bb04dd006ec0d1401bb0331006ec267c01bb0bc3006ec0d9401bb0305006ec152c01bb06dd006ec140401bb00dd009bc274c026f0a75009bc281c026f07fb009bc0dd4026f0663009bc1394026f04e9009bc16fc026f01f1009bc1514026f) (ReplayFast.packedGroup 2 0xdd86938037606ca00dd819a80376133e00dd85e1803760cf600dd861e80376096600dd84eb80376063e00dd847b80376097600dd853d8037613de00dd819180376092e00dd8079803760d8a00dd835380376024a00dd806e803a6026200e98074804ce06b60133866d804ce11d6013384d4804ce029a04008074c348c01d3))))
def a3 : List (Nat × Nat) := [(8,0x18880dc03001780b4054020), (15,0x32f1888bf20c0), (34,0x3778300108081), (38,0x188822003401800b402200e), (46,0x1bb825e086037019c0be04f0178038010007), (48,0x2000d006602d014009f04201b40c002d), (61,0x1c20cd06082d013e084), (72,0x12f07f038019c0c1037018004200e), (78,0x1d80e806683241680ac0528230110024), (94,0x1d08e066ee2aa05380dc06402f013c01c007), (98,0xc105c82a40f0036), (100,0x5882bc058010), (105,0x1dc0e106782c015e010), (108,0x1c206f01700b0056010), (109,0x1600aa05382140d002c), (110,0x12b07082c015a08403780b8056011), (112,0xfe06703200de048), (152,0x7f03380de067)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8390099c0c14026700f50099c0b9c026702c70099c0b1402670a330099c1dcc026708750099c032c02670c750099c329c026700a5044a403d61a4600f58692803d61a4e00f58694803d60bce00f582df803d60b3e00f580ae803d602b600f5815b803d6057200f583dc803d6146200f583b0803d6019600f5863c803d6195200f5804c8225201d30d270074c348c01d30d250074c2abc01d30ad10074c16fc01d30a770074c052c01d301510074c053c01d3015d0074c0d9401d3035b0074c0b0401d30cdb0074c30e401d309a90074c289401d303050074c0a1401d30b9d0074c0b9c01d302b300034036e1a4e00db86928036e01b200db80398036e029600db824b8036e02ba00db806d803a6043a00e9810d803a6043200e98074803d601ea013381ad804ce187201338209804ce0bce01338557804ce15a20006807ac348c01eb0d27007ac349401eb00e9007ac086c01eb05bf007ac0dd401eb02e5007ac054401eb0359007ac0d9401eb00f50099c252c026705c90099c1e24026705e70099c2c0402670a770595403d61a4a00f58691803d61a4e00f5810d803d60b7e00f58612803d60bae00f5851b803d60b3e00f5810c803d6043a00f5816d803d605be00f58172803d600e600f580a8803d602ba00f58411803d60f0600f58003803d60bce00f5848a803d601ea05c88003c348c000f0d270003c34a4000f057f0003c220c000f05bf0003c2abc000f0b070003c2ad4000f00070384403d61a4600f58693803d61a4a00f58497803d60b7600f582bf803d6110600f582df803d6184a00f581ba803d606e600f582cf803d600e600f580a7803d6067200f5819a803d602ba00f580ad803d606ca00f58532803d601ba00f58065803d6156600f5863a803d618f200f58678803d6165200f581a2803d6013e00f58420803d6107e00f5841e803d60eae00f58092803d6065600f585bc8196201d30d230074c349c01d30d250074c086c01d305bf0074c309401d305d70074c28dc01d303750074c0dcc01d3059f0074c086401d3021d0074c0b8c01d302db0074c0b7c01d302e50074c01cc01d3014b0074c054401d303390074c125c01d303350074c0d6401d3015d0074c056c01d301570074c0d9401d305e30074c159401d305e70074c104c01d309150074c172401d305730074c30e401d30a1d0074c105401d3035b0074c208c01d304170074c299401d307570074c1e0c01d308390074c287c01d300e9007ac289c01eb039d007ac0e3c01eb0125007ac0e6401eb05ab007ac03d4026704bb0099c1964026703450099c08ec0267084d0099c31d4026703950099c08cc026700cd0099c064c02670b690099c02a402670a6b0099c3184026703a10099c11d40267079303d5403d61a4600f58692803d61a4e00f58694803d6144e00f582df803d6067200f580ad803d602ae00f581b2803d60d2e00f582db803d6096a00f5821b803d600d600f58216803d6127e00f583d1803d6072e00f5867e803d601aa00f5807a81bea024b0d250092c2994024b09570092c131c024b02790092c09c4024b07e30092c1a5c024b09d30092c12cc10a500e98691803a61a5200e98692803a61a4e00e980a8803a60bc600e982f3803a60b9200e981ac803a6122a00e982df803a6184a00e982eb803a6146e00e98039803a602ba00e98074804960b7601258291804960ba20125851a804960bb6012580798049612b2012583d9804960b62012586158155a01e70d270079c349401e70d230079c16fc01e7015d0079c056c01e7003d0079c032c1a1900e98692803a61a4600e98693803a6092e00e980a5803a60bc600e982f3803a6082600e9861c803a606b600e980a8803a60b9200e982df803a6184a00e981b9803a60b3e00e98039803a602ba00e980ad803a601ba00e98065803a6129200e9863a803a618f200e981de803a6014a00e9804a81efa01bb0d27006ec349401bb0d29006ec0d9401bb0a65006ec01cc01bb015d006ec1c2401bb06f9006ec10b401bb05b7006ec14ec01bb04c7006ec000c01bb0957006ec176c01bb03b9006ec28d410e900db86938036e1a4a00db81718036e01b200db80a58036e029e00db824b8036e151a00db81ea8036e0bc600db82a58036e0bce00db82098036e187200db81ad8036e01b600dd82cf8037612d2089a806dc348c01b70d29006dc349401b70d27006dc125c01b700d9006dc052c01b70a8d006dc178c01b705e7006dc104c01b70c39006dc0d6c01b702e5006dc054401b703cd006dc252c01b70823006dc053c01b703d5006dc152c01b702e3006dc287c01b70365006dc0d6401b7095b006dc0e4401b703cf006dc01cc01b7015d006dc056c01b70257006dc011c01b705bf006dc309401b705d5006dc28d401b705d1006dc16ec01b70949006dc1dd401b70875006dc0f2401b70c2b01e5403661a4600d98694803661a4e00d986928036602ba00d980ad8036606ca00d984cf8036601b200db81928036e01b600dd810980376042200dd8105803760b3e00dd82df80376076e00dd81bf80376151a00dd8612803760aca00dd82f1803760baa00dd82f380376146a00dd82e8803760f0e00dd8661803760b7600dd8065803760aea00dd829f803760b2200dd81d380376143a05c8806dc349c01b70d23006dc349401b700d9006dc267c01b70bc3006dc125c01b70335006dc0d6401b70159006dc056c01b70365006dc30f401b7067b006dc0c8c01b704b3006dc036c01bb09ef006ec275c01bb0a7b006ec0c7c01bb06d5006ec23dc01bb00dd0074c2a3401d303d10074c0f3401d303cf0074c0e9c01d305e30074c053401d301490074c179c01d303d50074c23ac01d304130074c245401d303050074c1b7401d3035b0074c15cc01d307810074c29bc01d303670074c140401d30a070074c27ec01d304150074c0f4c01d309d30074c0f1401d303c70074c2f1401d3055f0074c1fec01d300470074c180401d302eb0074c322c01d305cf0074c060c01d3017b0074c02640e51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13b8630804ee18fa0894809cc348c02730d27009cc349402730365009cc252c02730be9009cc2cac0f1101378693804de1a4601378694804de1a4a013782f3804de0b7e013781b9804de0942013782cf804de00e6013780a7804de092e013780ae804de02b601378163804de058a0137815e804de13ce01378519804de19320137843a804de0bfe01378065804de18ea0137863c804de014a0137844a804de194e0137804b804de013201378208804de0bde013782f6804de054a090c8099c348c02670d270099c349402670d290099c179c026705bf0099c0dcc0267059f0099c01cc0267014b0099c0ce4026704970099c05740267015b0099c0d9402670a210099c32ac026702850099c1e2c0267) (ReplayFast.packedGroup 2 0x4ee1a4e013b8694804ee1a4a013b8691804ee0bce013b82df804ee06e6013b80ae804ee02b6013b81b2804ee060a013b8173804ee056e013b815c804ee055e013b807a804ee1462013b84e9804ee082e013b83b0804ee11ae013b820a804ee007a013b8065804ee19a6013b8657804ee18ea013b8243804ee014a))))
def a4 : List (Nat × Nat) := [(3,0x65e311030015009001800bc04000e), (108,0xe103780b805802b), (109,0x1c20b104201bc05802b), (110,0x2fd15502200ec07203781a00cf05402100de04101780ac040011), (116,0x32f18881ca0e106002c015a08403781a805e00e), (121,0x311844418006f02a008003e00e), (122,0x38b9a70b4c554074830015c0a9037808002200e), (146,0xff07703b01d00e406f034019e0cd0570278120084), (153,0x34e1698aa80e407083001600ad05482100de06401780ac040011), (155,0x69c2d303b41c80e106002b410806f01780ac040011), (156,0xcbc0e407083401680b304f82100de02f), (157,0xd385a62aa03fc1d80e407083401800b005702a40de02b010007c02200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd25006ec0a1401bb0319006ec299401bb0a1f006ec27dc01bb00dd00afc279c02bf09d300afc04e402bf015500afc151402bf094100afc1df402bf00a5036b4055609a6015581208240201bb0d25006ec0a1401bb0a65006ec27dc01bb0319006ec287c01bb00a9006ec134c01bb0241006ec037402ab013b00aac096402ab089b00aac0dd402ab04db00aac195c02ab065b00aac0b1c16f100dd86928037609de00dd81428037604d200dd81768037610ae00dd836780376058a00dd8535803760d4e00dd832b8037604ea00dd826f8218a01530d250054c13bc015302850054c0c64015305450054c1df401530133009d4022e1a46008b86938022e1a4a008b80a58022e02a2008b819c8022e092e008b819a8022e06b2008b81b28022e0b7e008b81b98022e06ea008b8045802a60bc600a982b2802a60bce00a98209802a6122a00a982e4802a60ae600a9861c802a6082a00a981ad802a6082e00a9841c802a6060a00a980548037609de00dd806e805560a920155809f8055605da0155842b80556053e01558369829aa027f0d25009fc0c14027f0285009fc04ec027f04d7009fc19b4027f07e7009fc1fac027f0c43009fc13fc0d9d013b8692804ee060a013b8142804ee0cd6013b83fe804ee0fd6013b8621804ee09fe06ce806ec348c01bb0d27006ec349401bb05bf006ec0dcc01bb0375006ec02a401bb0285006ec0c1401bb0a1f006ec287401bb04cb006ec165401bb00dd009dc0b5c027702c7009dc0b14027705a9009dc308402770bd7009dc1924027702e9009dc215402770665009dc1d1c0277056b02a7403761a4e00dd869280376099600dd82778037605ce00dd815680376055e00dd81558037609fa00dd8324803760eae00dd842b80376048e06568054c3494015302850054c0c1401530a1f0054c299401530b9d0054c279c015309d30054c04e4015300a9006ec165401bb013d006ec1f5401bb07f30363402a61a4e00a98692802a6060a00a98173802a616f200a9809d802a60d8a00a9815b81d5a01170d230045c349c01170d290045c3494011705bf0045c3094011705d70045c28dc011703750045c167c011700730045c052c011701510045c0ce4011704970045c0cd4011703590045c05740117015b0045c0d94011709a70045c022c015304130054c2454015305c90054c15cc01530c390054c0a14015304150054c0d6c015304170054c29940153094b0054c20e4015309f70054c2064015303050054c287c015308830054c1e0c01530bb30054c02a401bb02e7006ec0374027f02af009fc0adc027f09d3009fc235c027f0139009fc04f4027f0671009fc1654027f0aff009d404f61842013d8272820b202770d25009dc235c02770305009dc152402770b79009dc0a7c027706a7009dc19b40277084d009dc0294027702330416404e61a4a013981388255a01bb0d29006ec348c01bb0d27006ec349401bb0339006ec01cc01bb09a7006ec022c01bb0413006ec0d6401bb0915006ec125c01bb014b006ec30e401bb0151006ec172401bb0285006ec0d6c01bb094b006ec15cc01bb0415006ec105c01bb0839006ec206401bb0305006ec287c01bb0365006ec299401bb09f7006ec220c01bb05bf006ec309401bb05d7006ec28dc01bb059f006ec1e0c01bb015b006ec057401bb0bb3006ec02a401bb092f006ec16ec01bb0375006ec0dcc01bb0335006ec0374027300cb009cc31d402730d4d009cc0d1402730757032b402a61a4600a98693802a61a4a00a982b9802a6082a00a982af802a606b600a982df802a606ea00a981b9802a606ca00a9816b802a6058a00a9815e802a613ce00a983b9802a6026600a983fa802a60b9600a98235802a608e600a9823a802a601520139809b804e60ee201398174804e610aa01398332804e60e8e013982b5804e6044e054e809bc349c026f0d25009bc0564026f015b009bc05ec0e5900a98693802a61a4a00a98691802a61a5200a982df802a606e600a982cf802a602ba00a980ad802a6030200a980c1802a6031200a9837c802a618c200a98643802a618ea00a98594802a6085a00a98229802a60152084a8099c0bb410ad008b86938022e1a46008b86928022e0b7e008b81ba8022e00e6008b80a88022e092e008b819a8022e06ca008b82f38022e155e008b800f8022e14ee008b85688022e0ba6008b851a8022e01d2008b8045804ce158a0133814c804ce173a013385f7804ce060a013382a5804ce14c6013383be804ce0efe01338338804ce0cd60133860f804ce080a01338201804ce06a601338052804ce057a013384f3804ce017e013381768215a017f0d27005fc3494017f054b005fc0c14017f059f005fc0574017f0159005fc056c017f0365005fc1f9c017f07f1005fc1b0c017f05f1005fc243c017f00bf0099c062418e900a586928029606aa00a581828029605ce00a584018029610de00a583f381b6a01170d270045c348c01170d250045c34a4011704970045c01cc011705e70045c03a40117001f0045c174c01170a350045c2abc01170ad10045c24bc011705bb0045c16fc011703730045c167c011701510045c0cd40117015d0045c056c011701570045c220c011700070045c04cc011701370045c022c014b02850052c0a4c014b028d0052c0fac014b0a330052c1d84014b00d50052c03bc014b00cb0052c31d4014b03450052c0294027306a7009cc225402730321009cc2d5c0de9008b86918022e1a52008b86928022e1a4e008b851a8022e026e008b82df8022e0bce008b853b8022e06ea008b82cf8022e00e6008b80a78022e0672008b80ae8022e06ca008b809c8022e1456008b809d8022e0f12008b82aa8022e14ca008b8045804f60eea013d843a804f61462013d860880fea01170d270045c349401170d230045c16fc011703730045c0cd40117015d0045c056c0117003d0045c032c01170c750045c31e4011703450045c0294011706a70045c2254011704bb0045c022c027b05b7009ec10cc18c1) (ReplayFast.packedGroup 3 0xcc9008cc0584023306c1008cc28fc023309fb008cc26c40233036b008cc1014023303e7008cc242c023300b7008cc31cc0233071b008cc025c023301190494405861a4a01618693805861a460161869480586092e016180a58058602a2016184498058618720161806a805860b5e016182dd8058607fa0161819a8058602b2016180ab80586049a016186238058607ce016183538058600d601618190805860a760161843580586000a016183d58058608d6070680afc349402bf054500afc0c6402bf0c2700afc1d1402bf082100afc1df402bf00a5036b403761a4600dd869280376063200dd81428037601ba015f81608057e05ce015f82798057e0cae015f81208057e0a8a015f86238229201bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x893008cc30e40233035b008cc2dbc023303dd008cc1724023305e7008cc178c023305af008cc16ec023303fd008cc01cc0233014f008cc05740233015b008cc055c0233015f008cc0a6402330293008cc0a3402330b37008cc0e6c02330a31008cc28cc023303ab008cc2f8c02330b3f008cc03bc023300e5008cc00f4023300cb008cc06340233) (ReplayFast.packedGroup 1 0x2330d27008cc34a402330d25008cc022c02330545008cc0d9402330335008cc037402330151008cc0c6402330497008cc052c0233))))
def a5 : List (Nat × Nat) := [(69,0x7083001600ad04201bc05e02b), (82,0xff07e03e01dc0ec07083741a00cc05f82c015a0aa), (84,0xff077039c1c20de0678304168084), (95,0x65e2d303fc1ce0e106e835818007d03c81bc0b0020), (110,0x1fe0ee070837819e0c105802b4154084), (140,0x3fc1d80e106f02d01600ad04201bc05e02b), (153,0x8003fc1f80ee075039c1bc0d7), (155,0x5e00fa07903b01bc0ca058), (156,0xee07603ac1c80de068033c19a084), (157,0x7f83b81ce0e106f035819e0a0), (158,0x10007f83b81d60de06c835c1a00cf), (159,0x7f83b81ce0e106f035819e099), (170,0x7703b01bc0d006783301820b505802b4154090), (175,0x7f83b81d80e106f03401820b405802b4154084)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf18045803c60b3e00f182df803c60f0600f18612803c601e600f182ea803c6146a0774806dc349401b70d27006dc348c01b70d29006dc0c1401b70159006dc01cc01b70bcf006dc267c01b70145006dc052c01b70285006dc152c01b70365006dc284401b70a57006dc304401b70323006dc27d401b700db0078c176401e30a8d0078c0f3c01e303910078c0f2c01e303a70078c28dc01e305e30078c179c01e304130078c30e401e3035b0078c287c01e3008b0078c167c01e305bf0078c1e0c01e30c250078c03cc01e305d50078c28d410e900db86938036e1a4a00db82a58036e06ca00db80ac8036e00e600db852b8036e064600db85088036e060a00db85e78036e133e00db80a28036e029600db81428036e02ba00db806c8036e06b600db81608036e0b0200db861c8036e05ce00db82098036e043200db82f38036e0436000782f18001e155e000785688001a01b30d27006cc349401b3054b006cc295c01b30285006cc304401b30bed006cc16ac01b30bd7006cc279c01b309d3006cc1f5401b308b7006cc1fcc01b306c7006cc12d401b304c504eb401ce11920073846c801ce11a203808035c349400d70d270035c056400d700d90035c0ce400d701510035c01ac00e70d570039c232400e703830039c236400e708d101c0401ae1a46006b8694801ae1a4a006b8693801ae01b2006b8038801ae00e6006b80a5801ae02a2006b80a7801ae092e006b81ac801ae02ba006b81b2801ae01b6006b8035803c60bb200f18546803c6079e00f181ea803c6079a00f1851b803c60bc600f18182803c6050a00f182f3803c612b600f18209803c6072200f1861c803c606b600f18532803c6129600f1850f803c6074e00f18045803c60b3e00f182df803c60f0600f18612803c601e600f182ea803c6146a00f183ba803c610ea00f181e4803c6182203ca8045c3494011702850045c0c1401170d3d0045c226c011702590045c251c011706d70045c19c401170c210045c04ec011707fd0045c1fac01170c430045c234c011706cf0045c0a84011704b502b3401c61a4e007182aa801c60a9607888035c34a400d70d250035c349c00d7008b0035c0c6400d700710035c052c00d7014f0035c125c00d703350035c057400d701590035c0d9400d7006b0078c20e401e307890078c26a401e304170078c0a1401e30c050078c336c01e304150078c0ed401e30a650078c32ac01e305730078c27dc01e304130078c0e8c01e305e70078c2f8c01e305e30078c24bc01e300f100c2c0b1c030b02c500c2c279c030b05a900c2c28cc030b041100c2c2f5c030b0a3100c2c0354030b0b3f00c2c0604030b00ef00c2c0394030b006300c2c0634030b011900c2c060c030b04d300c2c0904030b0b7900c2c196c030b01dd00c2c0de4030b057f00c2c002c0a59018386938060e1a4a018381428060e0632018380ac8060e02b6018380ab8060e0a8a018384a08060e0ce2018383358060e081e018381a98060e06aa018380bd8060e0dc20183806081cba02330d27008cc349402330d29008cc178c0233092f008cc16ec02330159008cc055c0233089b008cc241402330a77008cc29e402330671008cc19ac023305dd008cc0d4c02330355008cc174c02330707008cc1bd402330a3502cd403c61a4e00f18694803c61a4a00f182f3803c60bc600f181b2803c6050a00f18602803c6076a00f18532803c613ee00f181d1803c617c600f18206803c6113200f1818c803c602ba00f18173803c601e201198613804661822011984ab8046602720119812080466110201198518804660fc6011984e9804660cae0119813a80466186601198157804660556011982948046600c6011982bf80466081e01198482804661a4a011986938046602ba011980ac8046606f20119805081b9a01e30d250078c0a1401e303190078c0b9c01e30a650078c27dc01e301550078c151401e3077d0078c19ac01e303550078c348401e308030078c274c01e307f30078c1ff40d8d006b8693801ae1a4a006b8694801ae0116006b818c801ae00e6006b80a5801ae02a2006b824b801ae066a006b80ae801ae02b2006b80ab801ae06ca006b806e801ae0b92006b82d7801ae1126006b82f3801ae0b76006b861c801ae0bc6006b81ad801ae16de006b81ee801ae0232006b819e801ae0482006b853b801ae15a2006b844d801ae00d600f18440803c60cae00f18190803c603ba00f181bc803c6077600f1804a803c6106e00f180788060e00c60183837c8060e16e2018381cd8060e0b6e018385e38060e037e0183821b8060e06aa0183837e828ca00d70d270035c349400d70d290035c054400d705c90035c179c00d70a770035c226c00d705e30035c0cf400d70ad10035c0d9400d703190035c125c00d7014b0035c224c00d70c390035c0d6c00d70b6f0035c0f7400d705af0035c16ec00d700730035c057400d701590035c0b6400d702c70035c0b1400d702bd0035c279c00d70a330035c101400d701330035c2db400d703e70035c01ac0307053b00c1c0584030706dd00c1c20840307050100c1c0ba4030701db00c1c09740307091b00c1c100c0307039b00c1c0eec030700990483405861a4e01618692805861a46016186948058606ca0161818c8058616da016181f380586016e016182e4805860bce016180ac8058602b6016180ab8058604b20161849b805860dae016183fe8058606a6016181aa805860d8601618174805860806016180bd80586121e016180cb81cba02330d27008cc349402330365008cc0cd40233008b008cc037402330151008cc0c6402330497008cc052c02330893008cc30e40233035b008cc2dbc023303dd008cc0ff402330071008cc05640233015b008cc15140233011900b0c0b6402c302c500b0c0af402c309e700b0c1d1402c30ac300b0c208402c3067100b0c101402c3013300b0c100c02c3025300b0c0d4c02c305cb00b0c026402c3017b00b0c0eac02c3002d00b0c05f402c306e100b0c061c18a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x199842a806660cca019983a3806660ad6054e80c8c3494032304ef00c8c152c0323030500c8c04cc032302ed05354061e1a4a018781428061e0a96018785328061e13ee018784a58061e060a0187860f8061e058e0187809c8061e17d6018785818061e0cd2018784e98061e053e01878369804ca030b0d2900c2c2cfc030b00130292403c61a4a00f18691803c61a4e00f1806d803c6060a00f180ac803c600e600f185e7803c6133e00f180a2803c6029600f18142803c60a9600f181ac803c602ba00f181b2803c60bb200f18546803c6079e00f181e4803c6146e00f182f1803c612b600f182f3803c6072200f18209803c6187200f181ad803c614ca00f184a5803c6143e00f18191803c6074e) (ReplayFast.packedGroup 2 0xc8c34940323054b00c8c0c14032307d500c8c22dc03230c4300c8c12d40acd013f8691804fe1a4e013f8692804fe0a96013f8142804fe060a013f850f804fe1296013f82df804fe06ea013f85e7804fe0322013f809d804fe027e019982a4806660b2a0199854d8066605560199817480666127a))))
def a6 : List (Nat × Nat) := [(3,0x19781800a804800c005e00e), (53,0x7081bc05802b), (56,0x70837c0de02f), (57,0xff070833c10a068), (69,0xc460ff07703841bc0cf06082fc11e084), (108,0x7f83b81c80e1067832415a084), (109,0x1fe0e106783240de02c), (120,0x1fe0e106782b00de02c), (140,0x65e0a605202000e106f03400de04d0248110080011), (159,0x3fc1dc0e7072038419e0cc0640300168084), (176,0x3fc1ce0e106f03581a00ce06082fc0fa06f032813809a041), (193,0x2f817807f03841bc0cf06082d010807e03e81bc0ca041), (194,0x2d40440120084026812406002f010006002200d), (195,0x3fc1dc0e4070833c19a0c406002d015a084), (200,0x7f83b81d60e106b033c19008f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe980a8803a60bc600e98517803a6120600e984cf803a6125e00e98441803a6103200e98578803a60cf600e982dd803a617c600e985de803a6066200e98259803a601f200e982dc803a6005600e98002803a60c0e0708803cc348c00f30d25003cc349c00f30d29003cc152c00f30305003cc0d9400f30b6f003cc02bc00f302dd003cc0a6400f3028d003cc2cdc00f30057003cc1b0400f3036b003cc1b7400f30367003cc2f1400f30a3f003cc2a5400f3015d003cc0d7400f30501003cc0ba400f302ed003cc01e401d3099f0074c1bcc01d304a30074c03a401e301430078c03c401ef0413007bc179c01ef0a31007bc28cc01ef05e3007bc240c01ef092f007bc220c01ef0819007bc16ec01ef0be3007bc2ef401ef05b7007bc03dc02bf003300afc003c02bf0613037c403c61a4600f185e2803c60ae600f1861c803c6082a00f182af803c60ee600f183b8803c602f600f18083803c6026e00f180788057e08ca05ca8083c349c020f0d290083c3494020f015d0083c056c020f01570083c0604020f01970083c1c64020f0c0d0083c02dc020f05870083c244c120500f18693803c61a4a00f180bd803c602b200f180ad803c6026e00f18394803c6020e00f1804c80f6201d30d270074c349401d3015d0074c056401d3015b0074c172401d303fd0074c224c01d303eb0074c0f7401d303e70074c0e6c01d303ab0074c101401d304030074c179c01d305cb0074c2f8c01d300b70074c026401d308b50074c062418e500798692801e61a4e007980ac801e602b6007980ab801e602a200798510801e607fa00798449801e607d6007981ee801e607ce00798202801e60806007982e5801e6016e007980bd801e6116a007980cb81c6200af0d25002bc349c00af0d29002bc2a5400af015d002bc056400af0157002bc2f0c00af099f002bc054400af05c9002bc16bc00af03fd002bc224c00af03eb002bc194400af03e7002bc0e6c00af03f5002bc0eac00af05e7002bc16ec00af0375002bc2f8c00af05e3002bc226c00af0b3f002bc095400af0a73002bc2ef400af00ef002bc01d400af057f002bc31b400af0331002bc344400af0675002bc1eac00af031d002bc11ac00af0471042c400e61a4600398692800e61a4e00398057800e60a96003981b2800e6060a003985b7800e60436003980ae800e602b20039801c8015e13a6005780748015e133e005780a88015e1442005781ee8015e0ca2005781ba8015e1136005780788015e04a6005784278015e04b2005781d58015e0ce2005783d38015e027e005780998015e053a005781628015e0806005781738015e16e60057804c8015e055e005781bc8015e07760057802b801e6106e0079803c831b2027f0259009fc1b5c027f054b009fc1fb4027f07ef009fc0fd4027f01610202403c61a4a00f184e9803c6015e00f182a5803c6060a00f1836e803c60d8200f1851f803c6104200f18174803c605da00f182c5803c603b200f18324819b201d30d250074c274c01d300af0074c152c01d303050074c2f0c01d30b330074c1b7401d306c10074c28fc01d301d90074c0ba401d302ed0074c162c01d306490336400e61a4a00398691800e6015e003982a5800e606ca00398182800e616de0039810d800e609de0039815e800e605ce0039801c803a6133e00e985e1803a6166600e980fc803a60dba00e983fd803a6178a00e982a2803a604b600e98175803a60cae00e980ee81a4200730d25001cc349c007302bd001cc086c0073054b001cc057400730159001cc0d9400730151001cc00e401d305c90074c16bc01d306510074c179c01d305bb0074c0dd401d305e30074c16dc01d3089b0074c07ec01d3015f0074c0cf401d302410074c220401d30ad10074c195c01d301b90074c077401d3039b0074c293c01d30a7301dd402be1a4a00af81b7802be049a09fa801cc349400730d27001cc0544007305c9001cc179c007303dd001cc224c007303fd001cc0d940073021b001cc0c14007302bd001cc0b9c007304ef001cc152c0073015d001cc0564007303e7001cc292c0073089b001cc036c0073036b001cc141c007302f5001cc1f540073015f001cc101400730807001cc0904007300b7001cc00e4015f06570057c3194015f01dd0057c0de4015f00af0074c0eec01d30095041b4036e1a4a00db82a58036e060a00db83618036e11a600db83608036e05e200db812c819c200b30d27002cc349400b3054b002cc0c1400b3006b002cc056400b30365002cc0a1400b30073002cc2f3c00b300db002cc03c400b300e9002cc086c00b300dd002cc0164027f0a65009fc287c027f04c5009fc0934027f09d7009fc1a0c027f04b5009fc14240d9d00598693801661a4a005981b280166180a0059810d80166179e005984cf80166028a005980a58016602ba005982768016606b6005981608016618720059817380166082600598159801660bce00598518801660bc60059809a80166125e0059861d801661032005982bf801661106005982dd8016617c6005984ac8016600ea005986368016600b2013f802b804fe0b72013f8517804fe0946013f849581a0a01d30d270074c348c01d30d250074c0c1401d301590074c01cc01d30bcf0074c267c01d301450074c052c01d3015d0074c16fc01d3013f0074c0d6c01d30c390074c104c01d305e70074c178c01d30a770074c24bc01d30b9d0074c16ec01d305c10074c150401d300070074c086401d1013f8693804fe1a4a013f8691804fe1a52013f82df804fe0b3e013f80ac804fe00e6013f8142804fe0a96013f80ae804fe06ca013f8532804fe0646013f84fb804fe027a013f86a6804fe1772013f806582c4a027b0d23009ec3494027b0d27009ec16b4027b054b009ec0a14027b0305009ec287c027b0a65009ec16fc027b0375009ec061c027b013f009ec279c027b09d3009ec0644027b013d00ccc16540333066d00ccc1f7c0333093d00ccc0bd40333082d00ccc25540333023300ccc21340ab9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9981758026601d2009982b980266082a009982af802660ee6009983b88026601e2009982e48026607fa009981f58026607ba009981f3802660736009981d5802660bce009983d580266013200f7805b803de17c600f785de803de08fa0c1a8078c349401e30d230078c349c01e3080f0078c17f401e305730078c105401e303510078c2f1401e3028d0078c056401e3015b0078c055c01e3078f0078c05ec01e301070078c04dc01e307290078c119401e300c10078c026401e307ab0078c1c6401e303a90078c0f6c01e303d70078c046c01e300e70078c00dc01e301110405403a61a4a00e98693803a61a5200e9854a803a6043600e980ae803a606ca00e98209803a6144a00e982f3803a61462) (ReplayFast.packedGroup 2 0xe61a4e00398691800e61a4a00398694800e60a9600398182800e602ba003980ad800e602ae003981b2800e60436003985b7800e6015e0039801c8015e05ba0057814c8015e051a0057859b8015e152a0057802b801e60dba00798360801e6147e007985e2801e606ce007981b5801e600f2009984e9802660ff6009982838026606a2))))
def a7 : List (Nat × Nat) := [(28,0x1fe0e407083381900c105682100de02a), (44,0xff070833c0de02c), (87,0xff07203841820bb), (109,0xff07d03b81d20e60708340182041), (120,0x1ac42000e4070835c1a20c105f02e816c0b004f01f40f407903b01bc09e00e), (158,0x1fe0ee072038419e0c806002d015a084), (159,0x7f839c1c20d606803381820bf037819409c041)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5807a803de07c600f78202803de0ee600f780a8803de029200f780a1803de0abe00f7820a803de01f200f78656803de016a00f785fb803de1a1600f7801e803de0afe00f78384803de057200f7818e8221a01eb0d27007ac349401eb0d29007ac269c01eb033d007ac057401eb015b007ac02dc01eb00f7007ac28bc01eb03dd007ac179c01eb0413007ac03d4020f003d0083c02b4020f00cd0083c1be4020f07090083c3194020f0c730083c1134020f04470494403de1a4e00f7805b803de01ee010782f58041e01f20107820a8041e0abe010783008041e091a010783c78100201f30d27007cc349401f30d29007cc177c01f305d7007cc28dc01f3092f007cc16ec01f3015d007cc056c01f30573007cc289401f30cad007cc2fdc01f30baf007cc00f401f300ad007cc31cc01f306f9007cc319401f30097007cc113412ed00f78693803de1a4a00f7805b803de052600f782a5803de060a00f780ac803de02b600f780ab803de15fa00f7805f803de01f200f7807b8041e0abe0107820a8041e0ae6010786568289201f30d27007cc349401f30293007cc152c01f30305007cc057401f30159007cc056c01f30365007cc065c01f30193007cc1db401f30c73007cc19b401f30919007cc02540afd00f78692803de1a4e00f78149803de0a9600f78182803de02ba00f780ac803de02b600f780ab803de0e3200f7838d803de0ad600f781aa803de0d7200f78336803de03ba00f78150803de0eda00f782bf803de0ee200f780c4830da01d30d250074c349c01d308170074c0a4c01d3054b0074c0c1401d301590074c056c01d301570074c178c01d305c50074c179401d305e70074c104c01d305c90074c15cc01d3080f0074c052401d301430074c105401d30c390074c157c01d306010074c1dcc01d300b70074c2bf401d300e9007bc03d401ef0a2d007bc03dc01f30719007cc1c6c01f3017b007cc0d5401f30771007cc0a840cd900f78693803de1a4a00f78149803de0a9600f78182803de02ba00f780ac803de02b600f781b2803de032e00f780c9803de0eda00f78639803de0cda00f7848c803de012a05c2807ac1e04017d00e98693803a61a4a00e98149803a60a9600e98182803a602ba00e980ac803a602b600e980ab803a606ca00e98233803a6106200e983ca803a6183600e9851b803a6032e00e9804a803a60eda00e982e1803a61232066c805fc349c017f0cc1005fc2c540b7500a58693802961a4a00a5802c80296052600a581828029606ca00a584108029603a200a580ed80296152a00a58197802960a9600a583608029606d600a5836e8029606ce00a5851f80296015e00a585b78029602b200a580ad8029602ae00a582ec80296151a00a581e880296079e00a581e680296078a00a581e38029607a600a581d380296146e00a582f18029612d200a582f380296113600a5820980296160a00a582b9802960f0200a5820a8029619c600a582af8029615fa0600801cc349c00730d25001cc34a400730059001cc152c00730305001cc0dbc0073006b001cc05740073015b001cc055c00730365001cc00e4014b05d90052c2a34014b03cf0052c0f34014b03c90052c28dc014b05e30052c0544014b01490052c050c014b05e70052c267c014b04130052c2f0c014b0a1b0052c30e4014b06c10052c28fc014b00570052c0f1c014b036b0052c0f4c014b09690052c2f2c014b089b0052c0e9c014b0b050052c1e04014b00790052c0e44014b0a950052c1e0c014b0ce30052c00f4014b00ad0052c063c014b06f90052c1c24014b0c650052c242c014b042b0052c1134014b00090052c001411e100798691801e61a4a00798182801e60532007982b78208200730d27001cc349400730d23001cc16b40073054b001cc0c140073015d001cc0d9400730039003cc16fc00f30375003cc015c00f30bc3003cc267c00f30151003cc288400f305c9003cc0fac00f305e7003cc178c00f30aaf003cc007c00f30a77003cc2b4400f305d3003cc22e400f30a35003cc28ac00f307a7003cc026400f300790052c0d0c014b050f0052c2154014b08950052c0224014b039b0052c0a64014b0bef0052c1484014b06710052c19ac014b077d0052c1dfc014b03530052c1014014b05330052c02fc080500898691802261a5200898693802261a4a008984cf802260b7e008981b98022602ba008980ad8022619ae008983ba8022618da00898044831da01330d25004cc0874013302190003401e61a4e00798691801e61a4a007981b2801e61786007982df801e606ea007984cf801e602a2007982e4801e60bce0079853b801e6117200798332801e604660079836d801e607ce007982f1801e6003e007982e9801e61456007983d3801e60a9600798182801e600f20099804c80296064a00a585f780296141600a58529802960ffa00a58335802960efa00a583bf802960fb200a58408802960a0e00a4804cc349c01330d25004cc267c01330151004cc1724013305e7004cc178c0133001f004cc174c01330a35004cc224c01330573004cc105401330417004cc2abc01330ad1004cc16bc013305bb004cc167c0133015d004cc056c01330365004cc001c01330883004cc03d401330775004cc0b9c013300cb004cc0b1401330c75004cc02dc080900798691801e61a4e00798692801e61a52007982df801e606ea00798117801e6045a007985e1801e6133e007980a8801e60b92007982f3801e60bc60079800f801e60ba600798515801e60f4e0079851a801e6155e00798568801e60b5e007982dd801e61126007981fe801e606b2007980ae801e602b2007980ad801e602ae0079816e801e6053200798146801e6000e00798441801e607ea0079833a801e617660079859f801e619ae0079806a801e6063a00798077801e601ca00798636801e60e0a00798688801e608e207aa802bc348c00af0d25002bc16fc00af0375002bc0dbc00af0a07002bc27ec00af0a61002bc292c00af0565002bc2cb40bcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa50051c167c014705bf0051c015c01470bc30051c267c014701510051c1724014703fd0051c224c014705e70051c15cc014705e30051c2abc0147001f0051c29dc014704150051c2b44014705d30051c2114014707510051c16740147055f0051c28d401470a2b0051c2c24014706690051c2a540147039b0051c17bc014705950051c2ecc014703530051c0a6c014702a10051c172c014707710051c11cc014700a30074c31e401d301890395402961a4e00a5869280296007200a581498029600b200a582a580296060a00a581b28029616de00a5805780296014a00e985e1803a6133e00e980a8803a6144200e98328803a606ea00e9844d803a604b200e98338803a6053600e98150803a60ffa00e9809f8234a014b0d230052c34a4014b0d270052c3494014b00af0052c152c014b03650052c0c14014b0b6f0052c00e4014b02930052c3024014b00590052c01ac014b015d0052c1b74014b06c10052c28fc014b08210052c0d9c014b0a3b0052c0dac014b032f0052c0744014b01db0052c2a54014b00a50074c086c01d302410074c2f1401d3025d0074c03a401eb0819007ac220c01eb00f5007bc0f9c01ef0927007bc054401ef057f007bc267c01ef02b9007bc077401ef0af1007bc2bcc0d6900f58693803d61a5200f58692803d6125e00f582dd803d60a9600f581b2803d6060a00f585b7803d6015e00f5841a803d6048200f5810d803d606de00f580ae803d602b200f580ad803d602ae) (ReplayFast.packedGroup 1 0x1cc348c00730d27001cc349400730d29001cc01640073054b001cc0c1400730359001cc057400730159001cc056c007300390051c0a4c0147))))
def a8 : List (Nat × Nat) := [(28,0x1fe0e407082100de02c), (43,0x1fe0e407083381800be), (60,0x31183fc1dc0e106082f8122084), (68,0xb4c0c005701bc092037015008002200e), (76,0x19781800b105680c005e00e), (95,0x8f02d80de05e01d808003e00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc75007ac328401eb044f007ac00f418c500cf85be80e3201430d230050c16fc01430c250050c175c01430a370050c167c01430bb90050c1e1c014307830586402261a52008982d78022607fa00898449802260756008981cd802260b760089868f82eba008f0d230023c349c008f0d250023c16fc008f03730023c167c008f00390023c0574008f015b0023c0d94008f02850023c2994008f094b0023c2c94008f03230023c27dc008f099f0023c053c008f08390023c0ed4008f03a30023c105c008f00470044c1054011305730044c104c011305e70044c178c01130aaf0044c007c011305d30044c28d4011300590044c0fcc011307750044c02240143003d0050c032c01430c770050c20fc01430c750050c02d4014300a70050c24a4014304430630401661a4e00598694801661a4a005981b28016600720059814280166164a005984cf8016610720059820b80166082a005982b9801660826005982f3801660bc60059800f801660ba60059851a8016602ba00598532801660646005984fb80166000e0059804c80166029e005981d1801660b3e005984a580166076a005980238016602b600598608801660572005981fd801660b56005985368016610ea005985eb80166096a005980658016613a6005984f38016613ae0059863a8016603f60059825d80166068a06a6801cc349400730d27001cc0d640073015d001cc05640073015b001cc0d9400730a81001cc235400730d57001cc23240073038b001cc178c00730bc3001cc082c00730381001cc0534007305e7001cc0a4c00730383001cc2454007308bb001cc163400730345001cc31d4007300cd001cc22840073069d001cc1aac007301f9001cc099413a5000b86928002e1a46000b86938002e02b2000b81b28002e060a000b82a58002e00b2000b8005800e609aa0039846a800e606fe003981c1800e60b7e003980a8800e601ea003981ba800e614ea099e8005c349c00170d250005c01640017054b0005c0c14001703650005c00e40017035b0005c028c0017099f0005c2f0c001706dd0005c1b04001700e90005c082c001700cf0005c2f2c001700a10005c0524001701430005c336c00170c390005c104c00170b950005c179c001705e30005c03dc001708190005c0b74001702990005c0a4c0017028d0005c220c00170a310005c20cc001700f90005c2f8c001705450005c26c40017000b0088c0bac022307e70088c19cc022302f30088c0a94022302610088c090c0a9100a18693802861a4a00a180678028606b600a1805180286133e00a185e580286041600a182a580286060a00a181b280286178600a18360802860dba00a182e480286112600a181d5802860bce00a182b9802860bc600a1820a802860abe00a1807b8028605ba00a1814c80286052600a1814680286110600a1854a80286146200a184198028617c600a1807c802860a8a00a184d880286001600a18175802860fce00a183398028605e600a181528028604c200a181218152200170d250005c349c001702c10005c0574001701590005c1dc4001701070005c199c001703790005c077c0017057f0005c02840017000b0088c25640223006303724041e1a4a010786918041e0a96010781828041e151e010783ed8041e05f201078272819ca01f30d25007cc0b0401f304d3007cc078401f30241007cc197401f30657007cc0c8401f304bf0352403de1a4a00f78105803de058200f782a5803de060a00f785e1803de0d8200f7836e803de09da00f78599803de014a00f782a2803de03aa00f780ed803de120a00f7812d803de09e600f782c0803de056200f78278803de129e00f7832b803de183200f78190803de097e00f780fa803de0cda00f78352803de0b1600f7813a8211a019f0d270067c348c019f0d250067c34a4019f054b0067c0c14019f03650067c0d6c019f00a30067c267c019f0bc30067c1b04019f06dd0067c0574019f015b0067c16fc019f03750067c03d4019f05c90067c224c019f05e70067c15cc019f05e30067c2abc019f001f0067c29dc019f04150067c2b44019f05d30067c1f1c019f07c30067c157c019f0a350067c2a3c019f07730067c1dc4019f00cf007bc2a6401ef00a5007bc2c0401ef0bef007bc0acc01ef0581007bc2a5401ef0b0b007bc220c01ef057f007bc3104112900cf86938033e1a4a00cf82f38033e0bc600cf800f8033e0ba600cf851a8033e155e00cf85688033e0b3e00cf81608033e02ba00cf80ac8033e02b600cf816e8033e053200cf81498033e051a00cf84418033e146200cf84198033e0cce00cf80f18033e03be00cf82bf8033e014200cf80058033e194600cf806781b9201eb0d23007ac349401eb0d27007ac16fc01eb0375007ac0b0401eb054b007ac0c1401eb0365007ac0d6c01eb00a3007ac267c01eb0bc3007ac1b0401eb06dd007ac057401eb015b007ac052401eb0143007ac336c01eb0c39007ac104c01eb05e7007ac178c01eb0aaf007ac007c01eb0a77007ac24bc01eb0ad1007ac174c01eb07c7007ac1f0c01eb0a35007ac2a3c01eb0773007ac03d401ef02dd007bc0a6401ef0293007bc0a3401ef07bb007bc220c01ef0a31007bc20cc01ef0775007bc199c01ef00cb007bc077c01ef0ca302bf403d61a4600f58693803d61a4a00f580a1803d6029200f5866d803d606ca00f581ad803d6014600f584cf803d6178600f5836e803d60a9600f58182803d60d8200f582df803d606ea00f5861c803d6082600f582f3803d614ee00f583e3803d60ee600f582f1803d6003e00f582e9803d6146a00f58557803d615a200f581b9803d6094200f582fe803d612fa00f5820a803d602ba00f580ad803d6153200f58052803d6160200f58159803d6172a00f5840c803d60afe00f58658803d6019a0ca28074c349c01d30a8d0074c0f3401d305e30074c052401d301430074c179c01d30c390209402961a4a00a5816080296041602e68051c349c014701510051c052c014701450051c30e41125) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1188023c00e4008f001f0023c1554008d001f86918007e1a4e001f86928007e0b7e001f80ae8007e06ca001f83c48007e133e001f85e18007e0416001f85788007e0646001f84f68007e13b2001f80508007e019e001f85bd8007e0222001f82f38007e0bc6001f800f8046e1106011b82e98046e146a00f48088c349c022304130088c1724022305730088c0534022304150088c26a40abd00a786938029e1a4a00a786918029e02b600a782df8029e06e600a785948029e02ba00a7863c8029e18ea00a786318029e18be00a782278029e014e0111863e804460886011183df820f201eb0d27007ac349401eb0d29007ac057401eb015b007ac174401eb0d03007ac16ec01eb057d007ac2ebc01eb) (ReplayFast.packedGroup 2 0x33e1a4e00cf86928033e1a5200cf841c8033e082e00cf820a8033e0ae600cf82098033e0bce00cf82f18033e125e00cf80a78033e074600cf818c8033e02ba00cf829b8033e14ee00cf86048033e184e00cf81f98033e07f600cf806a8033e167e00cf80778033e01ca))))
def a9 : List (Nat × Nat) := [(5,0x7f83840de02c), (15,0x3f81c80ce06002b410806f), (28,0x1fc0e407082b410a06f), (35,0x3f81c80e106002b40de02a), (44,0xfe07203841bc0cf064830015a06f), (68,0x14107f033813c09002700c004000e), (80,0x600278120021), (81,0x6701bc0c802f), (82,0x4001dc0e8072834015e0ad), (83,0xa0047818006f02f008003e00e), (103,0xd983f81c20de0680304120084037819405e020), (116,0xce05601bc0c802c), (122,0x2d303000de05e010007c02200e), (123,0xcbc0ff07703941c20d006082bc15a084), (124,0x3941980c105a82c015a090), (131,0x7f83ec1f00f707a83841680a0), (136,0x34e83f819c06f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8028040c02040f8102fb817d81f1a08cb082503664118e03460cd08230c0c9414b901c180e08210a08b7059903c84116617860a228229c13341431044d819682822087f0bc303ae400660032075a821bc0c940eb102cf81ac81d5201eb0597007a404ee059e013a8099c13bc0265008d86768023208670a27069d410b609f60d2080d3c069c176d0427829782c8a083f052f0605410260aa20bfa8102c081415e50209810482a8207fb0bc3058740fd617860af081f8c2aa4152103ef80e782b2a07cf046704c840f96049209b481f1c0db4127103e184988167a07bf0abd04d840f6e157a09ac8181c0c0c128d03d982c08261207af0bc304e040f4e0102095281e8c073c134903cf855e826ba07970aa904d140f26049a088e81e3c2f0c14f903c582ac821ea078709e9053a40f0617860a6681dfc1544104d03bd83bc8333a0517028b052240ee60f3e059e81dbc1e740b3d03b380d1832f207630bc303cd400fe007e0cba8021c010c196d03a98656832d2074b0bc303cc40e7e0656061c81cdc20340fe90399840481fd2072f033d031040e560636060a81c9c0c6c0c190391818d8181a06bb035d031540e3e0636060481c6c0d840c71037781a88188a06e30351031240dbe06ba062c81b3c0d740c5d036381ae818a206bf035d031840d0e0656061e819fc0c7c0c31033b818f8183a062f031f030840c46064e061a8183c0d440c4d030581b0818d20603031f030a40bfe063e0616817cc20140fe902f581b0818da05e70361031940bc617860a168177c0c94141502d1816881d3a05db032703a640bae065a074a804cc0cec013102e984f082c9205bb047f058f40b6605fe0bcc816bc0924136502d581878254204a7025304b640b4e08ca09808165c0c5c12c902c784928167a058b0309046040afe114209ee8158c2aa411190217810b8221a055f0bc3053d40ab60b120ce08155c0db4100102a581b781f2a0547033b041440a760a9a0a3c8149c27e4140501c380e181cfa051b0339039e40a261786073a813ac2f0c0a35026f81aa81cda04d308fb039a4098611f60726812ec0dac0e49025781b581c8a04ab0bc303794093e093a06f08123c0d9c0ddd024381a981bb2048303550375408f6093606e8811dc126c0dc50239823d8066a018f03250063408de06b20d38811ac0cb41a5d023381248265a045f08c306ab408b6042e08a88112c227c137502198407821a203f70333052d407e6066206de80f9c11e411cd01f185e181aea03c70321035240786064206a280eec12840d4101db85e18144203af0bc3034d40756063a069880e9c0c740d2901d1818e81a4a037303350342406ce0642067e80d7c2f0c0cf901ad85e1819ea03530bc30332406960662066280d0c2f0c0cc1019b858d8167a033304b905aa4065e17320b8880c9c07441601018d8462822ba030f089103fb4060e09b2084c80bdc0c740ca9016181a38193202bf0347032540526081a0898803ac0d1c0b69004786928011e1a4e004786948011e008e0075810d801d606320075801c801d602ba007581b2801d6050a007582aa801d614ca007584a5801d6179200758191801d613ee007584cf801d6029e0075841c801d6081a0075844c801d6076a007581d1801d6082e0075820a801d60ae600758209801d60bce007582f1801d617c600758497801d60b760075803a80526019e014981fd80526184e0149860880526132603f28067c3494019f0d290067c179c019f05e30067c24bc019f03190067c3144019f0b3f0067c3024146100758693801d61a4a0075801c801d6008e00758142801d60aaa007581b2801d614ca007584fb801d60436007585e4801d6133e0075841c801d61956007580a7801d60746007584a5801d6076a0075820b801d6082a007582b9801d60826007582f3801d617c600758067801d61136007582f1801d6125e007582dd801d606460075818c801d602ba007580c0801d601de00758072801d6007a0075803a80526031a0149863680526023601498269805260482014985fb805260292015f86088057e0b56015f85f68057e02be016185eb80586193a016182088058613ce016182358058608e60161817380586026e0161815a8103a02930d2500a4c34a402930d2700a4c0cc40293003900a4c0a140293055500a4c0d9402930a6500a4c27dc0293021b00a4c2f240293099f00a4c20e402930cab00a4c053c029303a300a4c252c029303b500a4c105c0293041500a4c15cc0293041300a4c179c02930be300a4c033c0293089b00a4c178c0293092f00a4c16ec0293031900a4c05740293015700a4c0fcc0293014900b0c096402c3025d00b0c058402f703fb00bdc344402f70cbf00bdc11ac02f7047103a0405861a4a016186938058606ca016185328058613ee016180a7805860746016184a580586076a0161841c80586082e0161820a805860ae601618209805860bce016185f1805860646016180ae8058602b2016181638058612ae0161809c8058605ce016182638058613a6016184eb8058609fa016181578058609620161833b8058614e603c280afc349c02bf0d2500afc34a402bf02c500afc134c02bf03a300afc0ed402bf015d00afc055c02bf03fb00afc2de402bf0d1100afc197402bf09c500afc137c02bf07ef028e405261a4e01498692805261a52014982b9805260826014982f3805260bc601498497805260b7601498142805260aaa014981b28052614ca014984fb805260746014984a580526076a014985f18052602ba014980ab805260ce201498335805260292015f81538057e0fde015f81fd8057e1a2209c480a4c349c02930d2500a4c0d540293035300a4c16b4029303f300a4c15540293028500a4c056c0293015700a4c10440293014900afc2fac02bf09c500afc0a7402bf048500afc103c02bf017b038e405261a4e014981fd805260fbe014983a08052608e20c9c808dc34940237018d008dc060402370555008dc0a1402370319008dc151402370183008dc1df40821) (ReplayFast.packedGroup 3 0x4db85548258a09b301a304a14135e0ab208b28265c29b40d5504c1818681e8205ef02f703b3412f6065a0764825dc27bc1425036181b08320a043f021f04f540ce606720c7e8199c0ccc0ec504b181a78239209570337063740226152a0088809cc13b4027104a7869f824ba094b04c5059c4127e099a0b08824ec2b741a65049b81ce82bea0933052f05c940b2605920a9c814fc0a7c15b1049585ab8167a0927054d06104073e039e0ade8106c08341701048f846882fb2091b0ac302cf4122e0b320be48242c12941329047f855e825c208f70559048840926049209b680d8c06c412b9030f81878231a02fb017d045a411de178608b080e6c07341115007f803f821da02a701530436411a606aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x59905b440476023a0ada8272c0d44133104e382a281dba039701cb03b54137e069e07688045c1554011500dd82aa8037206130309060b406ae03560b48826ec15841805) (ReplayFast.packedGroup 0 0x4f580df82e5a09e701a3055f40936049a0a928278c151c158104ef814d82f9a09d3))))
def a10 : List (Nat × Nat) := [(12,0x37017809e04d015006802200b), (31,0x1bb8aa811e02f007c03a011), (33,0x1bb8aa811e02f007c032011), (35,0x3f81c80e106782b40de02a), (58,0x3901980c5), (63,0x9401a009203801b80bc052011), (64,0x9401a009204101b80a404c011), (68,0xa083f819c09e0480138060020), (69,0x62307f83b81c20cf06082fc11e084), (70,0x1a7425e0e006701fc0dc00e), (76,0xcbc0c005882b405e00e), (99,0xff06082b813e091), (103,0xd385a808803841bc0d0060824010804d01800bc040011), (110,0xff077038419e0c105802b4154084), (122,0x169818006f02f007c02200e), (141,0x4441fc0e1067830416808403f01bc0ca041), (142,0xaa80ae04001fc0dc05b01e00ec06001f), (153,0x4001fe0fc077039c1bc0d7), (156,0x7703b01d60de068033c19a084), (157,0x3fc1ce0e106f035819e0a0), (164,0x16a41fc07e), (169,0x9781d80d0067027812406e02f), (175,0xa20130090045), (176,0xa20190090045), (189,0x5c829c120089), (190,0xbc02000f206802b8124082037), (193,0x5f82f416c0b3), (195,0x7f03ec15609b), (198,0x5782140c2021), (201,0x7f838414209f), (203,0x58027810a00f), (204,0x6f833818e0a7), (205,0x6002780c2021), (208,0xfe05f82e816c09e), (210,0xe605b02a014e086), (211,0x5f00fe07d03a01b008203b), (212,0xc005f82e816c09e), (213,0x7f03c81b80d006102f0124070037), (214,0xee05802bc1540a6), (215,0xee05802bc14c08e), (216,0xbe01fc0fa07903601940c205b), (217,0xcc056027011a08a), (220,0xea05d02b015608a), (224,0x7703a01be0d00678324122087), (225,0x1fe0cf05b827c134087), (229,0x1fe0d606082bc14209f04b823810802e), (230,0x6f830417c0bb055027c13a08e), (231,0x8003041660b004f8244108041), (232,0xc804c0240112086), (233,0xc80540260120089), (234,0xa804c0240112086), (235,0xee05782a814c08e), (237,0xb005782a814c08e), (238,0x13201d00d8068033), (240,0xac04e024011a08a), (241,0xcc04e024011a08a), (248,0xfe06002fc1740b6), (249,0x4701b006002e00a), (252,0xef05b02a014e089), (253,0xb4056029405a029), (258,0x2f015e0ad053829011e084), (260,0x3b81820b705782b411c084), (262,0x7703041680b305782a411c084), (267,0x1d00c105a82b4152088), (268,0x6b107f03800be054), (271,0xe806683241820b40548244108010), (274,0xe1067830410a01e), (278,0xc105782b4152085), (279,0xc1057028010a010), (281,0xdf06082ec16e0b5), (282,0xff06782d013e084), (283,0x62304f02400c2021), (284,0xce04f018409c021), (285,0x2e80f403c01d40c8034), (286,0x2e80f403e01d40c8034), (288,0x2b807c02e816809801c), (289,0x2b007802c8158090018), (291,0x2ec07803b81980ac036), (292,0x6f03041760b705a827c11e084), (294,0x2000ff07703581820bb05a82c013c090), (295,0x2ec07e03c01dc0cc056), (297,0x1fe0ee073038418209f), (298,0x1dc0b0057829810c084), (299,0x2f407c03d81a80b403a), (302,0x2f407e03d81a80b403a), (304,0x5c01e008003c014006), (308,0x9c02e00f003c014006), (311,0x2b806002e816809801c), (314,0x1fc0c005f82cc13c033), (324,0x1dc0b705802bc13e087), (325,0x3341920b0050024411c084), (326,0x1dc0c105d82bc15a08e), (329,0x1fe0b705a027c122084), (334,0x2000ff072034019e08e), (335,0x7f03841b20c105f02dc164099), (337,0x1fe0b704f010406201e), (338,0xd6209e03f81c80c205f), (341,0x1fe0fd07a03841ac0bc), (342,0xd625a608f018403e00e), (343,0x1dc0b005782a813e084), (344,0x2000f907403941b00b5), (351,0x23c0cf06002bc11e07f), (354,0x1fe0e1068030413e08e), (355,0x2000b505802bc0fc040), (356,0x72834019c0cd05e02c015a08c), (357,0x1f20f60740384182099), (359,0x8003b81c20d0067828011c04e), (360,0x3fc1d00e705b82c015e084), (361,0xd620ff07b82dc0c2059), (362,0x1fa0f907b03a01820b5), (363,0x1820bb05b827c122084), (364,0x1fe0fd07c83b81bc0be), (366,0x2f407b035017407a033), (372,0x1c80de068033c15e084), (373,0x4001c20d006082f813e08e), (374,0x3e41b00c104c8258122087), (375,0x3401680b0056828012208e), (376,0x3b81c80b705802bc11c084), (377,0x5840f406e03601ac09402a), (378,0x5fc0f406e03601ac09402a), (379,0xff07e83ec1f20e105c02800f0060), (380,0x5c40f405e02e016c09401a), (381,0x7f83f41f60f707082f81680b3), (383,0x53c09402a00d003801800b), (384,0x4bc09402a00d003801800b), (385,0x3fc1fa0ee070834019e0a0), (386,0x4bc0f406e03601ac09402a), (387,0x53c0ec05e02c015c08c016), (388,0xff07d83b81c20d0067830414009c), (391,0x7e83e41820be05a02c0140040), (392,0x4440b0038010006402c008), (395,0x47c09402a00d003801800b), (409,0xee074030416e0b005782a411e084), (412,0x13a09701e80dc03c01d80c005e00b), (413,0x53409402a00d003801800b), (415,0x4a409402a00d003801800b), (417,0x5fc0b803c010007403400c), (430,0x4bc0ec06e034019c08c026), (431,0x53c0ec06e034019c08c026), (432,0x55403d01b00d604f02680bc054026), (433,0x5840ec06e034019c08c026), (435,0x5fc0ec06e034019c08c026), (439,0x5040ec06e034019c08c026), (440,0x47c0ec05e02c015c08c016), (443,0x5840ec05e02c015c08c016), (454,0x53c0f406e03601ac09402a), (455,0x47c08c02600b0038010007), (456,0x44408c02600b0038010007), (457,0x53c08c02600b0038010007), (458,0x4a408c02600b0038010007), (459,0x53c0e803c01c00d4064024), (460,0x5840f405e02e016c09401a), (461,0x5fc0f405e02e016c09401a), (463,0x4440b803c010007403400c), (466,0x3b81600af0548294140091), (468,0x1bb8aa811e027808003e019), (472,0x3b81c80b005782a414a08e), (473,0x5f816c07f03e81e40dc05e), (475,0x3e41c20be05802a4140040), (476,0x3f41c20be05802b4140040), (478,0x1ac4b4c11e02f008003e00e), (479,0x3901be0cf065830408201e), (480,0x3b81c80cb05802bc11c084), (481,0x4001fe0e406f02d01660af), (482,0x4001fe0ee05d827c11c08b), (483,0x3b81c80b705802bc13e084), (484,0x4001fe0ee06f03041760b7), (485,0x4001fe0f9074039416e0b5), (487,0x40017c0b00548280108040), (488,0x3401820be05a02c013e091), (489,0x4a00d004101b80a4022007), (491,0x4001dc0b0057828011c040), (492,0x3941b00d6068033819a0c9), (493,0x4001f20be0580280108040), (495,0x40017c0b00568280108040), (496,0x4001780b405802bc140040), (497,0x3fc1fa0f907082d4166078), (498,0x3041760b705a027c12e084), (499,0x1ac4b500b503c81840ba059), (503,0x3401820b405982c013e091), (504,0x4001fe0f907702f816e0b5), (506,0x3b81c80b005782b411c084), (510,0x3b81960c705802bc11c084), (516,0x3b81be0d0067827013608e), (527,0x155025c06e01780b405200e), (531,0x4b00d806501e00b405200c), (534,0x3a41ce0de06e834019e0cc), (537,0x58023c0e004f024002000e), (539,0x6c83401980b0056026412208d), (543,0x7702e016e0b205802bc14c084), (550,0x77034019e0be04f823810804e), (553,0x7083401920b0056826412208f), (556,0x6803201680b0057827c122084), (557,0x2aa04b80dc03701800bc05a01f), (560,0x6803241820b4058024411c084), (561,0x35885f80fe07d03c81b80bc054), (562,0x7703b01a00cf066832818808e), (564,0x7e03b01ba0d706602c015a0aa), (571,0x8083b81c20cb06382bc11c085), (573,0x8003fc1dc0be050027c134087), (575,0x8003741b20be0580280108040), (578,0x6f02f814009f048823811a089), (581,0x2aa05fc0dc05e01800bc04001f), (582,0x8003fc1c20d00580280108040), (583,0x7703841ae0d0067833019208f), (585,0x8003fc1f80ee06c835c1a00cf), (586,0x32f050018008002e80dc060020), (588,0x311050018008001980b4052020), (589,0x8f0338174090010007c02000e), (590,0x7f034418209f048821009c041), (591,0x7f83841a00ce0648300142099), (594,0x77033c1900be055829c13e08b), (595,0x2bf83fc1c20cf060821004201f), (597,0x6c01e00c005e02d015009804800e), (600,0x14e03901b80bc054027813409200e), (605,0xe4068033c1920ba05782b0156084), (606,0xbe05c82ac14e0a004f823810c084), (608,0xfd07c83b01c20de05e02e414009d), (613,0xee07403781a00cf0648318188084), (619,0x10007f83b81cc0be05a02cc13e08e), (620,0x6230bf01fc0fa07903701780a801f), (621,0x10007f03e41d00e5070836416c0b5), (622,0x6b12aa053823c06e02a013c04001f), (623,0xdc05e027813409202600b0038010007), (625,0x2000f707083781a00b905b02d0142084), (626,0xc4610007002f81700b504b01fc0ee057), (628,0xaa814102f010407603301800bc04001f), (631,0x2fc0e506c835c19208003f81b80c005e), (632,0x2000c105f02d01660b004f8238108040), (633,0xcbc0b603f81f40f206e02f00e004c016), (634,0x1fc0ce06002d01600ad04f024411a00f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f80378063e01fa018f82e68063e0aa6018f851c8063e17d2018f85078194201fb0d23007ec34a401fb0373007ec0dd401fb006f007ec289401fb059305cd401be0452006f81138194200ab0d25002ac349c00ab0d29002ac348c00ab0111002ac179c00ab05e3002ac24bc00ab05bb002ac164400ab0407002ac050400ab0131002ac289400ab0c39002ac0d6c00ab0401002ac17f400ab0789002ac267c00ab03ab002ac0c9400ab0a95002ac0c8c00ab09a7002ac2a0400ab0bc3002ac056400ab015d002ac055c00ab015b002ac0d9400ab0213002ac2d3c00ab0bcb002ac0abc00ab01af002ac0fd400ab0a2f002ac0ffc00ab0219002ac0cd400ab0331002ac2a3400ab0bc1002ac005400ab06f7002ac106c00ab05b9002ac07bc00ab01e7002ac274c00ab03bb002ac07fc00ab00550037c2f1400df052b0037c025400df006f0373403b61a4e00ed8692803b6022200ed82f3803b60bc600ed8540803b6146600ed83c4803b6133e00ed811f803b601da00fd85f1803f615a200fd81da803f6155e00fd85e5803f61686040a8076c349c01db0d250076c34a401db01110076c28cc01db023f0076c103401db05f30076c147c01db04150076c101c01db01430076c179c01db05e30076c177c01db05d70076c28dc01db092f0076c16ec01db0a810076c1e2401db099f0076c04c401db015d0076c055c01db015b0076c0d9401db07b30076c1be401db07090076c15fc01db03210076c169401db000f0076c004c01db02110076c16dc01db053b0076c128c01db01f70076c108401db00010076c095401db02af0076c24a401db01e90076c206401db0aaf0076c279c01db05230076c149401db0cad0076c344c01db06a70076c13b401db00fd0076c063c01db03450076c091401db0cab0076c1ce401db04110076c03b40a4d023f8693808fe1a52023f8692808fe0222023f82f3808fe0bc6023f82ef808fe0bae023f851b808fe125e023f82dd808fe1502023f83c4808fe133e023f8098808fe02ba023f80ab808fe02b6023f81b2808fe029a023f80a0808fe144a023f861c808fe06b6023f81d5808fe0f66023f837c808fe0e12023f81dd808fe0642023f800a808fe001e023f8009808fe0422023f81e6808fe0b6e023f829d808fe003e023f81fa808fe0946023f8263808fe098a023f8000808fe13da023f812a808fe1252023f840c808fe03d2023f85bd808fe1a26023f84e9808fe13ce023f80c7808fe0d8e023f8353808fe06d6023f8122808fe047e046782028119e1216090281d5c349c07570d2501d5c178c07570a8101d5c2f8c07570ad101d5c0eac08cf0aaf0233c2f2c08cf0b4301ff411061a520441837c811060e120441800781106000a053a81c3c13540a25034b81c38141a051f034b014740db608ce059e81b4c0da406d901a380d181102061b0d570186401f60a82007c8278c27dc09f104db827a82a5203970653027840726039201ca8045c0b34011500dd81668037209af0b8b01b940c26059a03088253c136c0561049f845c8135a05ef0369017b4087e064a021e8199c26e40665049b82c78129a03b301d9024f412661486049a8249c126406e5029f814f80dd2091f02cd024941216070e0ab0813fc09fc091d045381c382aea07070387060440c3e070e0c2680e3c071c090902498119809220497030f02cf40736049601cc817ec0b3410b902fb81c18298a050702fd017d40706050601c0814ac0a5408a5044d84fa811320a97038702b140b3e069e02ce82a3c276c0a39013b82a6804ea0a8b0b9f01b9414f607060b6e81f1c0da407c503e1855e80f82060702cd0181414e6070608aa81c4c0e2414c9053781c182942074b0383051f4083e041e03a48299c0e0c140902eb81c380baa0a2b0387028a414c6165203728152c203c0549052f81c1827fa066f038304fe409d604ea037280fdc0cdc03f50529847681c3205f3063d038a405961a52016586938059605f2016480cfc34a4033f0d2700cfc067c02c901778694805de1a4e017780bb8059202db0d2900b6c349c02db016d00b2405ae1a52016b8693805ae02d6016480cac34a4032b0d2700cac065402c901718694805c61a4e017180b88059202df0d2900b7c349c02df016f00b24059e1a52016786938059e02ce016480b4c34a402d30d2700b4c05a402c901738694805ce1a4e017380b98059202eb0d2900bac349c02eb017500b2405e61a5201798693805e602f2016480c5c34a403170d2700c5c062c02c9052583008325a0a47060102fa414860c0205f8828fc18040abd0375869180dd606ea05be81b9c348c06e7037302df414761a46051d81ba816f20a370d23028dc0dcc0b79051982ee8174a071309e5069240e1e06320d248166c0b341a49038384f18349202a30d2900a8c349402a30d2700a8c057402a306f900a8c055c02a3006d038b403fe1a5200ff8693803fe02a200ff8635803fe01fe071081c0c34a407030b3501c0c16ec0703092f01c0c178c070305e701c0c104c0703080f01c0c155c070305b101c0c148c09610037862f800de1982003782dd800de125e003782e2800de0a4600378631800de006e038182f180e060bce0381820980e06005a07aa8153c0d3c054f09f502264058e054e016386928058e0586068a8071c34a401c7037d0071c0dec01c708a70071c22fc01c7058f0071c16ec01c70bab0071c03ac01c70bd90071c237401c703870071c349c01c70d250071c058c01c706ff0071c2a0401c705e30071c179c01c704130071c2ec401c7003d0071c1c2401c700e301c0c0e240703038501c0c056407030ce501c0c0e0c0703093301c0c232c0701051385b5834020a230cad05fc4033e064a00ce8287c0d5c16810509826a82a920a0f032d04a6414061a960abc827fc217c0d99028f81478292208cf046703d740db606da09f08020c0a5400810441822082b5a061b030d04b3413f60f620d06827dc0d3c19dd04a982548333200fb007d064f413e6064a0a00827bc01f417e9) (ReplayFast.packedGroup 3 0x3eb00c7c1914031f03bb00c7c2d84031f032700c7c0254031f0d090682403f61a4a00fd8691803f60bc600fd8540803f6053200fd8490803f617de00fd8344803f6095e00fd825f8275a01db0d270076c349401db0d230076c179c01db05e30076c0d9401db0b5d0076c206401db09a70076c2f0c01db015b0076c2d7c01db00fd0076c2fbc0b9900558692801561a4e00558691801560222005582f3801560bc600558497801560b76005584d3801561502005583c480156133e005585e1801561466005580988015602b6005581928015601da0055819180156152a005582c880156080e00558512801560756005580a0801560ae60055861c8015606b60055802a8063e06e6018f81ba8063e003e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd2300c7c3494031f0d2700c7c178c031f0a8d00c7c15cc031f041500c7c105c031f080f00c7c17f4031f036500c7c2d74031f081900c7c2a04031f09d900c7c0854031f01af00c7c30f4031f092f00c7c16ec031f09a700c7c0574031f015b00c7c275c031f05b900c7c12fc031f020100c7c1a24031f069f00c7c1434031f029700c7c07a4031f) (ReplayFast.packedGroup 0 0x31f))))
def a11 : List (Nat × Nat) := [(27,0x47816c05e01d808003e00e), (32,0x15fc23c0ff070832418209102f011c03e00e), (42,0x2200fe06703300de011), (55,0xce05a82cc09c033), (62,0xaa812e09401a008203b01b80bc052011), (69,0x31183fc1c20cf06082fc11e084), (103,0x69c2d404401c20de068030410804d01800bc040011), (110,0x7f838419e0c105802b4154084), (113,0x700278120085), (118,0x6ef34e03381800b605782b012207f037813809a020), (126,0x32f03841820b0055829c12208e), (127,0x13c09404601800bc05400e), (157,0x1fe0e7070835819e0a0), (168,0x3780f005a02a010004401c00c), (177,0x1fa0e1068033418808c), (178,0x2000f406e03601a00bc05c02d812806001a), (179,0x22208003701b00d0030), (180,0x23e08003701b00d0030), (181,0x25208003701b00d0030), (182,0x25a08003701b00d0030), (183,0x25e08003701b00d0030), (184,0x28208003701b00d0030), (185,0x29208003701b00d0030), (186,0x29a08003701b00d0030), (187,0x29e08003701b00d0030), (188,0x2c208003701b00d0030), (197,0x2f208003701b00d0030), (199,0x1ac4cbc0ce05782b014009104301fc0de061027010406e020), (202,0x2fa08003701b00d0030), (207,0x2fe08003701b00d0030), (209,0xd6207f03e81e40dc05e02c015c070035), (224,0x3b81d00df0678324122087), (227,0x37817c09f048823811a089), (228,0xff06b030415e0a104f825c10802e), (229,0x10006082d01660b004f8238108040), (230,0x37c1820bb055027c13a08e), (236,0x3fc1c20d00670324142099), (253,0x5a029405a029), (263,0x1dc0af0548294140091), (271,0x7403341920c105a02a4122084), (292,0x3041760b705a827c11e084), (293,0x3f41f20be05a02c0140040), (314,0xfe06002fc16609e), (319,0x3b81c20d7067833019208f), (321,0x3fc1fa0fb07b83841680b3), (327,0x4001c20cd06483041680b00500244108010), (330,0x3841920b0056826412208f), (335,0x3f81c20d905f02dc164099), (338,0x6b104f01fc0c205f), (339,0x1dc0d006782f813e084), (358,0x3fc1de0cf), (359,0x4001dc0e1068033c14008e), (373,0x1c20d006082f813e08e), (379,0x7f83f41f60f907082e0140060), (380,0xf007203481980c805a02b0150090028), (381,0x4001fe0e406f02f81680b3), (382,0x3fc1ae0cf04001f00ba020), (385,0x1fe0fd070834019e0a0), (388,0x7f83ec1c20d0067830414009c), (390,0x1fc0fd07c83841a00bf05a02c015c040), (391,0x3841bc0d00668304168084), (409,0x7703a01820b705802bc15208f), (411,0x10007f839017609f), (421,0x31185f81c20d0067830413e08e04001fc0dc054), (436,0x4001fa0f906c02f41680ac0548280108040), (438,0x188cb4c0b005001fc0f6077030817409a040), (441,0x180032), (442,0x1800b2), (448,0x5381980c8037017809e00e), (449,0x3841bc0d00648304168084), (451,0x6232d415502c210007703801be0d6068033c1920be05e02e016a07f02a008003e00f), (452,0x1c80de068033c11c084), (466,0x2000ff07e83901bc0be), (469,0xcbc0ce0578138042011), (496,0x2000bc05802bc140040), (497,0x1fe0fd07c838416a0b3), (544,0x2aa044009a049018008002200e), (550,0x3b81a00cf05f027c10804e), (553,0x3841a00c105a02cc13e084), (578,0x3841a00c105a02c413e084), (583,0x4001fe0fc06c835c1a00cf), (585,0x18882800c004000b4052020), (588,0x47819c0ba048008003e010), (589,0x15fc1fe0e1067830404201f), (591,0x8003fc1dc0e605a02cc13e08e), (595,0x8003f81f20e8072838416c0b5), (596,0x1d08e0655409702d014a06e01800bc05a00e), (619,0x311050018008001800b4040018), (621,0xfe06703001680b0056827811a00f), (632,0x19e0cc06482d01600ad0508244110084), (635,0xaa812e09401b80d004101b80bc05200f), (637,0x1a70b4c0d104882000fe06e030813c04000e), (638,0x1ac4aa808003f81e40dc05401b808003e00e), (639,0x7703b01cc0d006783281900c4056027011c08d), (640,0x2aa04782000ce06082d41600a002f013803e00e), (644,0x65e2aa04b817c0bc05c02dc16a06e01800bc05200e), (647,0x13a09b028013e08e03f817c07803b01c00dc064026), (648,0xddc65e0a7050023c0ac04001b809e041018008003e00e), (650,0x1c20d8068033c18209f), (652,0x3111744168034), (653,0x80032), (654,0x164040), (655,0x1da8e06072), (656,0x76a38b83a80e406a), (657,0x76a38b83980e4066), (658,0xed40ea07301c80d4066), (660,0x3f01c80de06a033019009c02e), (663,0x10007f839016e09f), (664,0x140060020006a020), (665,0x2000ff072037817c0b7), (667,0x2000ff072027c074036), (668,0x2000ff07202cc13e085), (670,0x2000ff07203781820b7), (674,0x2800c004000d406002d), (675,0x40017c0b0055829c140040), (677,0x3841a00c105f02d013e084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x105801a804160e7201058212814ea02070d270081c349402070d290081c0cc4020701110081c179c020705e30081c29340207092f0081c16ec020709a70081c2a04020707890081c267c020701310081c05640207015d0081c055c020704070081c2894020703ab0081c0ffc020701410081c30e402070bcb0081c206402070a950081c2dec02070c630081c332402070c5f0081c0f740207046f0081c0794020701eb0081c1eac020703bb0081c16e4020708bd0081c000c0207049102964023e1a52008f86938023e1a4a008f80888023e0bce008f82f18023e0172008f85268023e00aa008f80478040e023e010385408040e0f12010384cf8040e1786010385198040e0262010380ad8040e06ca010381ac8040e19ee010380768040e0dfe010383808040e06a6010380898040e022a010380f48040e029a010380a08040e144a010382028040e1872010384288040e06b60103808180416020201058082808c608da02318237808c60806023181f5808c6125202318185808c6056a02318557808c6042602318122808c60662023180c7808c607ba023180f2808c603d6023181e3808c603da023184e7808c607760231840c808c604620aea8122c0954048b01af0122c12b4048b04b503cb407a61a4a01e98694807a61a4e01e98088807a6146601e982f3807a60bc601e9805c807a6149a01e9802a807a6023e01e980ad807a606b201e9867b807a601da01e98380807a6022a01e9837f807a6019601e98047807a6007a01e98497807a60b7601e98540807a60f1201e984cf807a6026201e980ae807a606ca01e98206807a6080e01e982f9807a60b2201e980a1807a60a3e01e9820a807a617aa01e98538807a6076a01e9864e807a616b601e98082807a608da01e98237807a6092a01e98494807a6031e01e98555807a6066201e984f6806ba031f0c5500c7c115c18a500ed82f1803b615a200ed85a182aba01730d23005cc349401730d27005cc0444017305e7005cc178c01730a81005cc28cc01730789005cc267c01730365005cc0854017309d9005cc2d7401730c3d005cc06bc01730819005cc03b40173014d005cc048c0173040b005cc02e4031f0d5d00cd4048e1a4a012386918048e0bc6012385408048e0532012385f78048e0d120123835e8048e097e012382578275a01730d25005cc348c01730d27005cc34a401730111005cc28cc017300ed005cc05340173040d005cc17cc0173051f005cc1054017301e9005cc179c017305e3005cc1e240173099f005cc0d9401730b5d005cc206401730b7b005cc056c017300fd005cc02e402470aaf0091c146402470a350091c32bc024701210674402e61a4600b98694802e61a4e00b98692802e606b200b980a6802e6081a00b982f9802e60a3e00b9820a802e6022200b982f3802e60bc600b983c4802e6133e00b981b2802e616ba00b9840c802e616f600b98540802e613b200b9810a802e6187a00b9819a802e6125e00b982dd802e602b600b982a1802e612be00b98518802e6031e00b985df802e6024200b98091802e6025200b981d4802e6197200b9805c8091604120245814680fa201730d25005cc349c017305e3005cc24a40173015d005cc055c0173015b005cc0f5401730d05005cc02e4048b045d03904063e1a4a018f86938063e06ca018f80888063e0bce018f82f18063e1502018f83c48063e133e018f84ec8063e042a018f80d78063e187a018f85e18063e0a8e018f817082b2201fb0d29007ec0d6401fb0415007ec179c01fb05e3007ec177c01fb05d7007ec28dc01fb0a33007ec2fdc01fb0121007ec1c0401fb0115007ec29c401fb0977007ec247c193900ed8692803b61a4600ed8693803b61a5200ed80f4803b6022200ed82f3803b60bc600ed83c4803b6133e00ed81b2803b616ba00ed840c803b616f600ed8540803b613b200ed810a803b6035e00ed861e803b60bbe00ed82eb803b6146e00ed8497803b60b7600ed84d3803b6026200ed80ad803b6080e00ed8512803b6028200ed82b9803b6187200ed81ad803b607ea00ed8178803b6145e00ed8100803b601da00fd8664803f601fa018f80908063e07fe018f837f8063e0e02018f84c78063e022a018f84288063e031e024580828091612ee05428100c2894040305730100c178c04030ad10100c08e404030aaf0100c03f40b9901e98692807a61a4601e98693807a6022201e982f3807a60bc601e983c4807a6133e01e981b2807a616ba01e9840c807a616f601e98540807a613b201e9810a807a6035e01e9861e807a6125e01e982dd807a6026201e985ca807a60ac201e982b9807a6101e01e98203807a6082a01e982fe807a6028201e9820b807a60aee01e980f48080615a20201811c80806155e0201807e8173203d30d2500f4c34a403d30d2300f4c349c03d305e700f4c0d9403d3021500f4c178c03d30a8100f4c276403d302f100f4c28bc03d303f500f4c2a3403d30b5d00f4c2e5403d3057300f4c105403d3041700f4c203c03d305fd00f4c24bc03d305bb00f4c206403d3056100f4c06bc03d3033100f4c30f403d309a700f4c2f0c03d3015900f4c057403d3015b00f4c03b403d300fd00f4c0ffc03d30bc100f4c063c03d3054300f4c221403d3023f00f4c275c03d305b900f4c161403d3020100f4c108c03d3090300f4c143403d300b300f4c07a4048b03bb0122c0254048b0ae90639408fe1a4a023f8407808fe0bfa023f819a808fe0bc6023f82ef808fe0bae023f851b808fe134e023f8257808fe03de023f80f3808fe13a6023f81dd808fe03fe023f857a8240a031f0d2700c7c348c031f0d2500c7c0d94031f021500c7c178c031f0a8100c7c2764031f02f100c7c28bc031f03f500c7c2a34031f080f00c7c17f4031f0c3d00c7c0cd4031f0b5d00c7c2064031f01af00c7c177c031f05d700c7c28dc031f09a700c7c2f0c031f015b00c7c151c031f018f011fc12bc047f01ef011fc079c047f09d3011fc0eec047f01ff011fc2bd41205) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb90073c293401cf00550073c03ec01cf00cb0073c018c01cf003d0073c03bc01cf0a810073c28cc01cf07890073c267c01cf015d0073c056c01cf03650073c039c0207059f0081c2abc02070ad10081c31d402070c790081c0d140207044b0081c2e84020709290081c2a340207032b0081c02d40207020b0081c007c020709030081c0b04020701f50081c30f402070b7903534039e1a4e00e786928039e1a5200e780888039e0bce00e782f18039e149a00e784978039e0b7600e785408039e0f1200e784cf8039e020600e782c88039e029a00e782068039e0be600e782058039e0a3e00e785e58039e082a00e7840c8039e195a00e785f18039e18c600e7862f8039e08de00e7865f8039e01ce) (ReplayFast.packedGroup 2 0x4bc178c012f0097004fc027c01f70a2f007dc07940afd00b58692802d6068a00b582f1802d6065600b5805d802d6016a00fb8546803ee120600fb8160803ee03ea00fb861e803ee16f206a68073c349c01cf0d230073c349401cf008f0073c044401cf05e70073c178c01cf))))
def a12 : List (Nat × Nat) := [(71,0xfe06703300de061), (75,0xcbc0af0538104072019), (90,0xcbc0ee07283301600af048010407a01d), (92,0xfe067033012206f), (115,0x1fc0ce066029c0de059), (118,0x32f0184042011), (126,0xe0469c06602d410006102f008003e00e), (145,0x19781c20b0055829c12208e), (199,0x26c07601b80d404c016), (256,0xcbc0ce05802ac14e09e048823809c021), (287,0x35899781c80ce05782ac14e08e04382000fe04e02080dc05a01f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2982ef800a60bae0029851b800a6125e002982dd800a602b2002980ae800a602b600298143800a6170600298281800a60972002981fe800a613ae002982dc800a617fe002980fb800a603fa0029825f800a612be00298546800a61206002984ee800a60d0e0029819e800a618020029818e800a6036e002982bf800a60f6e002985c2800a6005200318019800c60062006d84bb801b6004a006d802a801b60166006d804b801b615d20c72802ac146c00ab0227028e400ce19f6003382118317200530d250014c349c00530d290014c05640053015d0014c056c005301210014c0194005306ff0014c1c04005307330014c112c005309290014c04540053011701fc4003e1a4a000f82aa82f2200070d250001c34a400070d270001c0574000701570001c0d94000707890001c04440007099f0001c179c00070a330001c178c00070a810001c24bc000709a70001c16ec000700b90001c2934000700550001c03bc0007003d0001c01b4000700cb0001c023c000700c10001c000c001f009f0007c035c001f08190007c2a54001f0b7b0007c317c001f00a70007c318c001f02130007c06b4001f01af0007c0cd4001f04c50007c16dc001f000f0014c10d4005300350014c00cc0053002f0014c1bec005309030014c07d400530a8d0014c1c5c0053052b0014c117c005304910014c24a400530029007dc1eac01f70a25007dc053401f7040d04844035e1a4e00d786928035e0bc600d785408035e02ba00d780ad8035e06ca00d784f68035e179600d785ac8035e035e00d7867e8035e0422057e804fc349c013f0d25004fc178c013f0a81004fc2f8c013f0ad1004fc2064013f0bcb05574000e1a4e000386928000e011e000380608000e0222000382f38000e0bc60003805c8000e149a000385408000e0f12000384cf8000e013e000385e58000e1032000385f18000e1a4a000386938000e0222000382f38000e0bc6000383c48000e133e0003804f8000e1502000380478000e0182000385e58000e1032000385bd8000e01720003854a8000e0632000381098000e149a0003802a8000e0196000380318000e007a0003862f8000e000600d786318035e01ae00fb8073803ee012e00fb8494803ee012600fb804d803ee145e00fb80f2815fa01cf0d270073c349401cf02130073c178c01cf092f0073c16ec01cf0a810073c057401cf015b0073c0d9401cf002b0073c14ec01cf05b90073c00cc01cf04b30073c1d0c01cf09030073c28bc01cf028d0073c009c1a09002b8692800ae1a4e002b8198800ae0bc6002b80ac800ae02ba002b80158039e083a00e785178039e0e6600e780f2815fa01af0d25006bc349c01af0331006bc178c01af092f006bc16ec01af0a81006bc2f0c01af0159006bc057401af0365006bc241401af03cf006bc0f5c01af06b7006bc15fc01af04b3006bc0d0401af0733006bc10740b71000386938000e1a4a0003804f8000e011e000380608000e0632000383c48000e133e000381098000e01ce000380888000e0bce000382f18000e0172000385268000e00aa000380368000e007a000380728000e01de000385e18000e1466000380018035e120a00d7805a8035e07c200d785468035e068a00d68060c349c018303ff0060c0534081500b58692802d60bc600b58540802d6063200b5848280f7a00070d250001c349c000707890001c267c0007009f0001c084c000701110001c179c000705e30001c02e400070a4d0001c0154000700cb0001c00f400070a810001c05740007015b0001c0d9400070003005ac31cc016b0d09005ac113c016b00b50060c2a34018303f50060c0c8c018309ed0060c206401830b7b06314000e1a4e000386928000e0656000383c48000e133e0003804f8000e0426000380738000e0222000382f38000e0bc60003805c8000e149a0003802a8000e00da000380318000e007a000380728000e01de000384978000e0b76000385408000e1466000381b28000e01820003807d8000e01ae000385468000e07ea000381918000e13da000382598000e1032000382dc8000e16f60003862f8000e0056000385178000e03da000384f38000a01af0d25006bc349c01af0d29006bc044401af05e7006bc178c01af0a4d006bc004c01af092f006bc16ec01af0a81006bc1e2401af099f006bc056401af015d006bc055c01af0365006bc1c5c01af071f006bc0cd401af0497006bc0abc01af0c3d006bc206401af0a95006bc12cc01af0b7b006bc275c01af05b9006bc318c01af031f006bc321401af0451006bc00c401af08e1006bc1bd401af00d70081c124402c100fb8692803ee1a4e00fb804f803ee018200fb8088803ee0bce00fb82f1803ee017200fb8526803ee146600fb8009803ee065600fb83c4803ee133e00fb8109803ee00aa00fb8036803ee00c600fb801e803ee125e00fb82dd803ee150200fb8098803ee02ba00fb80ab803ee06ca00fb81ad803ee01f6010380748040e0e2e0103819a8040e092e010381578040e18720103840c8040e152a010385128040e16f60103865c8040e029a0103820a8040e081a010382f98147a01f70d27007dc349401f70341007dc084c01f705e3007dc293401f70a81007dc057401f70365007dc0b0401f700f9007dc152401f70003007dc28bc01f70095007dc15fc01f701e7007dc077c01f702b3007dc275c01f70517007dc07dc01f702af007dc195c01f70b77040c4000e1a4e000386928000e0426000381988000e149a000384978000e0b76000385408000e02b2000380ae8000e06ca000380f28000e03d6000381048000e0afe000382dc8000e040e000385bc8000e000600fb8362803ee06f2052c804fc349c013f0d23004fc3494013f0111004fc179c013f05e3004fc02e4013f0a4d004fc0154013f00cb004fc2a04013f0789004fc267c013f015d004fc056c013f0365004fc167c013f0aaf004fc2b44013f0c75004fc31e4013f0097004fc2e84013f0929004fc2a34013f001f004fc082c0169) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x98517800260b6e000980568002601060009828e80026085600098058831ea00030d270000c349400030d290000c0574000305e30000c24bc000305bb0000c00a400030a4d0000c2eac00030bd90000c2ebc000303650000c2a04000302130000c003c000309ef0000c30f4000301af0000c056c000304390000c000400130b830004c0a04001300310004c1c24001304490004c0024006706ff01f6400c6007a00318031800c618c6003180738317a000303310000c24bc000305bb0000c2a04000303490000c12e4000305b90000c0094000300010018c0e3c18bd00298693800a61a4a002981b2800a60bc600298540800a6042600298007800a613de002980d7800a606620029861e800a61786) (ReplayFast.packedGroup 2 0x261a4a00098693800261a52000980ae800260bc600098497800260b76000985d78002606ca0009810980026187a0009819a80026035e000982ef800260bae0009851b800261502000980ad8002612ee00098494800261a0a0009801880026051a000981048002603ee0009837c80026165e00098481800260b66))))
def a13 : List (Nat × Nat) := [(0,0x197819e0cc06082bc0de05e01c008003e019), (1,0x7f033819806f), (4,0x65e06082bc11c06f02f00e004001f00e006002200e), (7,0x1dc0e106782c015e084), (20,0xcbc0cf066030415e091037817804001f), (21,0x65e09402bc14e06f01c007c02e007), (42,0x2dc16a040), (79,0x65e07082bc042011), (90,0x19781c20c105f02c015a040), (96,0xfe07003380de060)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5730058c104c016305df0058c175c01630a370058c2a040163015d0058c02b401630a890058c033c016300ef0058c03940163003d0058c2fdc016303830058c046c016303f30058c0354023100ad8692802b61a4e00ad8694802b602ba00ad82f1802b6125e00ad82dd802b6149a00ad85f1802b6005200ad82cc802b60bbe00ad82eb802b6146e00ad8540802b6155e00ad807a802b6014e00ad851a802b6007a00ad86288146201370d29004dc349c01370d25004dc24bc013705bb004dc16640137032d004dc20e401370417004dc105401370573004dc104c0137014f004dc17cc0137040d004dc052c01370145004dc2a040137015d004dc056c01370365004dc2e3c0137040b004dc00a401370bd9004dc2f7c013706ff004dc1c0401370113004dc043401370411004dc32fc01370313004dc2a5c01370101004dc103c01370a31004dc0ad401370bd7004dc0b9c013702bb02924024e1a52009386938024e1a4a009382b98024e0826009380ae8024e02b6009381ab8024e0aaa0093813d8024e17b2009382058024e0dfe009383808024e06a6009380868024e197e0093854b8024e0202009382078024e14620093815a8142a01070d270041c01b40107032d0041c00040107099f0041c05140107014b0041c053c0107040d0041c17cc0107008f0041c178c01070a810041c000c010703890041c15540107040b0041c020c01270d5d00cd4023e09d6008f82768149201070d250041c349c01070d290041c00040107099f0041c053c010700830047c2714011f006d0047c178c011f092f0047c16ec011f05990047c20e4011f04170047c1054011f05730047c104c011f03fb0047c2a04011f015d0047c055c011f015b0047c2e3c011f040b0047c29c4011f00fd0047c1c04011f01210047c04a4011f012d0047c2f64011f0c630047c029c011f05c10047c1224011f05430047c1bf4011f032103444020e1a4e008380368020e0002008384cf8020e10720083820b8020e082a008380a78020e0be6008382068020e0296008380a28020e0bc6008385408020e0006008381b28020e193a008380478020e06ae008382aa8020e0106040a8047c1b34011f03890047c1fcc011f04eb02924020e1a4e008386928020e1a52008380368020e0bc6008384978020e0b76008380008020e133e008382cc8020e10720083820b8020e082a008382b98020e0826008380a78020e07f6008380a58020e028a008385408020e0006008380ac8020e02ba008380ad8020e01fa008380418023e0242008f80948023e0256008f85ec8023e18be008f80538023e0b82008f82378023e08f2008f84af8023e0a86008f81f98023e0d7a008f818e81c0a01070d290041c349c01070d250041c17cc0107040d0041c056c010703650041c1bfc010707010041c2a5c010701010041c044c0107040f0041c28c4010704110041c0c2c010702b50041c0b9c010708490041c0aec0a49006d8692801b61a4e006d8694801b60bc6006d8497801b60b76006d8000801b6133e006d82cc801b6065a006d841c801b6082e006d820a801b6029e006d82ef801b60bae006d851b801b60006006d80ae801b602b6006d8142801b6050e006d8444801b6171e006d8205801b6149a006d84e4801b617b2006d837f801b60e02006d8080801b614e20c9c8000c3494000305e30000c24bc00030a810000c000c000303650000c27bc000300250000c2064000300010036c0cbc00db0be30036c2b4400db05c10036c0cf400db0aaf0036c085400db02870036c25ec00db095f0036c2e4400db0a15061e400961a4e002586928009613de002585e180096069e002582a880096089a0025852b8009605ca002580d780096055e002582528009613ae0025825c80096096e00258368800960cf2002583ff81fe200030d270000c349400030d290000c178c0003092f0000c16ec00030a810000c000c0003015d0000c056c000303650000c0004004b00250036c0d5c00db0b8f0036c2f2400db02110036c082c00db02150036c15fc00db0a8d0036c293400db0bab0036c263400db00cb0249400961a4a0025855780096065a002582f1800961502002584f780096125e002582dd8009606ca0025803180096035e0025861e80096001e00258012801b61252006d8195801b60062006d82e0801b6050e006d85c1801b60a06006d825c801b607fa006d84eb801b617fe006d825f801b613ba006d82c181a020063053f00184018e1a4e006386928018e1a52006384978018e0b76006380ae8018e02b6006381088018e04160063810a8018e0afe006385468018e149a006385d58018e175e04928012c349c004b0d250012c167c004b05e30012c2a04004b09ef0012c24bc004b05bb0012c0564004b015d0012c056c004b03650012c06bc004b0c3d0012c0cc4004b00970012c31e4004b00290012c1704004b02870012c2e0c004b05030012c12e4004b03fd0012c275c004b05b90012c2ffc004b04bf0012c009400c706870031c2ba400c701b702bf400a61a520029829f82eba00030d270000c349400030d290000c000c000305e30000c2a04000309ef0000c24bc000305bb0000c0574000303650000c084c000301af0000c003c00030b8f0000c00a400030a4d0000c2eac000300010031c00c400c700330031c24a400c704430031c111c00c70c5f0031c00f40e11003382f1800ce08ae0033828d800ce01260033804d800ce145e003380f2815fa00630d250018c349c00630d290018c057400630bd90018c056c006300310019c1be40067003d0019c32040067003f0019c11440067070102e6400061a4a00018693800061a52000180ae800060bc600018497800060b760001801480006149a000185d58000617b2000181b28000615020001810980006001e000184f780006035e000180ad80006000200338004800ce00620033837c800ce007a00338031800ce19020033862f800ce005e00338015814ea00630d290018c1154006300130018c1c0407ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x40d0033c17cc00cf008f0033c01d400cf006d0033c2a0400cf00830033c27dc00cf0a4d0033c2f8c00cf092f0033c16ec00cf08390033c105c00cf04150033c166400cf00930033c026c00cf03590033c2a2400cf0cab0033c15cc00cf04130033c057400cf05df0033c175c00cf0a370033c033c00cf00b30033c02e400cf00b10033c039c00cf025b0033c096400cf003d0033c0d9400cf0bd70033c09fc00cf05250033c327400cf07f30033c22dc00cf04750033c12d400cf0c610033c275c00cf03290033c131400cf00fb0033c19b400cf07e70033c1fbc00cf06bf0033c1b1c00cf0a690033c240c00cf02bd0033c1dec00cf0a8d0033c169400cf006700a8403ee1a4a00fb8154803ee04da00fb83f2803ee0a0a02e68073c060401cf05730073c104c01cf066b0073c19c401cf03550073c0d4c01cf00d70073c28c401cf029b0073c0a8401cf0c9d0073c1fbc01cf040f0073c11cc01cf013705344035e1a4a00d786938035e1a5200d780728035e01de00d780ab8035e06ca00d783a08035e01aa00d781a48035e0e1600d781a681b3a01730905055e402ce1a4a00b38072802ce01de00b381ac802ce151200b382f1802ce150200b381c1802ce023600b381f9802ce01aa01188058c349c01630d250058c0d64016305e30058c293401630be30058c24bc016305bb0058c1664016308390058c05140163014b0058c053c0163040d0058c17cc0163008f0058c32ac016304170058c10540163) (ReplayFast.packedGroup 1 0xcf0d270033c349400cf00030033c178c00cf00010033c267c00cf014f0033c0fec00cf01450033c052c00cf))))
def a14 : List (Nat × Nat) := [(0,0x65e07f033015e06f), (18,0x1dc0cf06602bc13e084), (20,0x155028205e018008003e011), (24,0x55407003300de05e010007c03a011), (25,0x65e057829c072035), (49,0x31103001620af037817804001f), (51,0x32f03f81980c906082c00de01f), (54,0xcbc0fe06883300de01f), (65,0x19781fc0cc05802380de01f), (71,0x76a07281c80d4066), (73,0x1bb8aa80fe06f834019e0c404781f80de04d010007c02200e), (77,0xc440fe07003781a00cf06202c00de04d017808003e011), (86,0x32f030012006f02f013405e01f), (88,0x32f03f81c20de068033c12006f02f013405e01f), (92,0xcbc10007082d4160040), (107,0x2220de068033c0de06502e016009a049)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x277004dc1f8401370351004dc13840137085b004dc142c01370701004dc171c0137012d004dc03540e15009386938024e1a4a009381968024e0426009382cf8024e0bce009382098024e122a0093858e8024e0aaa009381ab8024e13de009381b28024e0a6a009382738024e0fae009380498026e03ae009b804d802c603fa00b180ff802c613ae00b181358274a01370d27004dc349401370d29004dc348c01370213004dc018c01370215004dc082c0137015d004dc056c013704bb004dc179401370867004dc04a401370bad004dc2eac014d009386928024e1a4e0093816d8024e0406009382818024e0d8e09d28041c349c01070d250041c0cb4010704130041c15cc010704150041c105c0107080f0041c17f4010701470041c0504010705770041c0564010703650041c01240107006d0041c27bc010709750041c019c010709150041c084c0335006d846a822ea00cf09ef0033c0fd400cf03c10033c06bc00cf006d061e401261a4e00498692801261a46004981968012605c20049817280126050a00498143801260b9a0049802482d4a00b30d27002cc349400b30001002cc179c00b30413002cc203c00b30573002cc105400b3051f002cc17cc00b30147002cc050400b30c39002cc105c00b305fd002cc15dc00b30785002cc267c00b305e9002cc000c00b30365002cc004c00b300590033c27bc00cf00250033c207c00cf03ad0033c208c00cf05bb0033c003c00cf03f50033c0f0400cf01af0033c30f400cf02190033c173400cf03a70033c01b400cf02870033c170400cf00150033c08dc00cd006d8692801b613de006d829a801b60a06006d85ff801b613a6006d80ff812ea00cf0d270033c349400cf0d290033c056400cf015d0033c055c00cf015b0033c0a0400cf09330033c171c00cf011f0033c04ac00cf012d0033c035400cf04410033c262400cf06fb0033c10c40a7500598693801661a4a005980ac8016606ca005981be801661192005982a880166038a005982e380166050200598366801660d56005981328016604c6005983f98274a00270a810009c0094103100018693800061a4a00018694800060006000180ac8000602ba000180ad8000606ca000182f180006150200018497800060002001384cf8004e029e001380a28004e02960013841c8004e081a001382f98004e07f6001380478004e19560013802c8004e1032001382a88004e13ea001384a58004e14ae001381428004e050e001385a38004e1112001382058004e149a001385578004e01aa001380768004e167e0013808f8004e01de001380728004e16760013859e8004e125200138009833e200b305e3002cc24bc00b300590033c019c00db0be30036c2b4400db05c10036c2ab4155d006786928019e1a4e0067802c8019e00da006782f18019e125e006782dd8019e0002006784cf8019e0b32006780a28019e0296006780a78019e081a006782f98019e011e0067841c8019e082e0067820a8019e1502006780018019e02b6006780338020e0b82008384fb8020e155a0083810e8020e0446008381c48020e0b3e008385578020e151a008382bf8020e06ae008382aa8020e0926008382058020e0252008380668020e19720083865982c8200cf0d270033c016400cf00010033c267c00cf014f0033c0fec00cf00030033c020c00cf055500334020e1a4e008386928020e1a52008381928020e0bc6008384978020e0b76008382cc8020e10720083820b8020e082a008380a78020e0bbe008382eb8020e146e008380ae8020e02b6008385c78020e0816008385ec8020e015a0083837f8020e0e02008381108020e021a008382bf8020e197e008383d98020e08de0083801e8317a00cf0d270033c349400cf00030033c000400cf099f0033c051400cf014b0033c053c00cf040d0033c17cc00cf008f0033c01b400cf05e30033c2a0400cf03890033c0c9400cf00590033c0b7c00cf02e30033c0b6c00cf08390033c32ac00cf00750033c105c00cf04150033c15cc00cf04130033c0fec00cf092f0033c057400cf015b0033c0d9400cf00b10033c02cc00cf0a310033c2f5c00cf027f0033c132c00cf05250033c327400cf02790033c12d400cf046b0033c11cc00cf09d70033c131400cf06c70033c1ff400cf07d30033c1f9c00cf07dd0033c241400cf0a690033c19b400cf09030033c097c00cf02a10033c02dc00cf040f0033c31d400cf0189009b401661a4a00598694801661a4e00598036801660bc600598497801660b760059800080166133e005982cc80166065a0059841c80166028a005980a580166029e00598206801660be6005980478016619560059803a80166082e0059820a801660ae6005982098016607f600598540801660006005980ae8016602b6005981b2801660106005984fb80166149a005985f18016601260059804d801660162005980338016606ea005980038016604ea00598059801661462005985eb8016604fe0059802c8032e057200cb82928032e151a00cb82658032e10c200cb825a8032e019600d784eb8035e18ea00d785938035e098a00d782618035e068a00d783ee81afa01670d250059c349c01670d290059c057401670b3f0059c349c016700b3006bc039401af047d006bc32fc01af046b006bc11c40e81006786928019e1a4e006780018019e0002006784cf8019e029e006781fd8019e00da006782f18019e1502006780418019e13ee006784978019e0b760067841c8019e082e0067820a8019e028a006780a58019e081a006782f98019e011e0067803a8019e0b32006785268019e17c6006780498019e0136006780588019e06b2006786558019e0ae6006782098019e0bbe006782eb8019e146e006780ae8019e1512006780678019e01ca006780338035e07e600d780598035e06aa00d7823e8035e0cda00d7865f8035e06a600d7823881d0201670d250059c349c01670d290059c0354016700ef0059c055c016700d70059c1c2c0167046b0059c120c197d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x93800a8024e050a009385c78024e02b6009380008024e0bce009382098024e101e009382b98024e082a0093828f8024e0be60093820b8024e0f0a009384cf8024e0106009381408024e10ce009380948024e0242009381b28024e065a009381438024e01c6009384f78024e05ca009382fe8024e028e009380a08024e0aee009381788024e02ba0093863a8024e014e009381a28024e170e009385d58024e0b8a009385d68024e174a009385d38161a002b0d25000ac349c002b0d29000ac000c002b0001000ac179c002b0413000ac203c002b0573000ac1054002b051f000ac17cc002b0417000ac1e14002b099f000ac0164002b0083000ac0cb4002b05fd000ac051c002b0141000ac15dc002b05e9000ac0564002b015d000ac0d94002b0093000ac019c002b0385000ac2a04002b08cd000ac2354002b0197000ac0dec002b00e3000ac03cc002b06f9000ac00e4002b001501bf4024e1a4e009386928024e1a52009382f38024e0106009381968024e0bd2009380ae8024e0426009381058024e042a009380498026e070a009b85408026e06fe009b81bd8026e1712009b800a8026e01e606f88049c349401270d270049c34a4012702df0049c179c012700830049c104c012705730049c1054012704170049c203c012705fd0049c051c012701410049c15dc012700750049c30e4012705e90049c055c0127015b0049c27bc012709750049c0d5c012705550049c245401270093004dc0d340137) (ReplayFast.packedGroup 0 0x9386948024e1a4a009386918024e1a4e0093802c8024e0006))))
def a15 : List (Nat × Nat) := [(0,0x32f03f819806f), (9,0xc440ee067833015e01e), (10,0x7f034019806f), (36,0x6ef068833c04201f), (44,0x7f03300de01e), (51,0x3b81c80d006782c015e084), (54,0x6782140d0021), (65,0x1a7419e0af03f81bc04201f), (73,0x7f033018006f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d801e800b60212002d8208800b60eee002d8545800b6081e002d8161800b60626002d82bf800b60436002d815b80b9a00130d270004c3494001300010004c09f4001301590004c0574001301570004c056c001303650004c053c001301410004c051c0013099f0004c00b400130a810004c24bc001309ef0004c307400130c0f0004c16ec001303570004c1554001300030004c13ac0013035b0004c30e4001304130004c179c00130a310004c00e4001302130004c06bc00130c3d0004c2ffc001304c90004c0d34001307e10004c275c001305b70004c0c6c001307430004c12bc00130a2f0004c01640013000d0004c0cf40013043b0004c10f4001300330004c009c00130bab0004c00240b81000d8692800361a52000d8693800361502000d84f7800360426000d83a180036145e000d861e80036066a000d80d78003604fa000d860e800360aaa000d81ab80036125e000d8006801960a320065851a80196004e006585d5801960b8200658432801960eea0065801780196007a0c628013c3494004f02130013c150c17e1000d8692800361a46000d80f3800360afe000d8257800360636000d8198800360426000d813e800361502000d860e800360aaa000d81ab800360bbe000d82eb80036146e000d84f780036125e000d85e180036004e000d809080036007a000d803280036010a000d8343800360642000d80df80036151a000d801780036062e000d849680036110a000d804a800361a12000d868280036001a07328017c34a4005f00350017c00bc01270cd30049c24a4012705cd0049c042c0dfd00858694802160b76008585d580216132605c08013c3494004f027d0013c2a04004f0c1d0013c0d5c004f092f0013c0214004f0bab0013c318c004f0c5f0013c00bc004f00270494402161a4a008586918021603ce008582bf80216095e0085818d8021604260085813e8021615020085860e8021606ae008584f7802161786008585b2802160d0e0085821780216125a008580df8021618ba0085844280216151a0085801380216012a00858684824a200b30d25002cc348c00b30a81002cc27bc00b30213002cc30f400b30335002cc06bc00b3027d002cc307400b30357002cc24bc00b305bb002cc2f0c00b300cd002cc034400b30029002cc170400b30b67002cc2fc400b30687002cc10bc00b30429002cc24b400b30543002cc06fc00b30c5d002cc0cf400b30885002cc2a3400b30027002cc1c5c00b300bb0494400e61a4a00398693800e61a5200398001800e606b60039861c800e6082600398518800e60bce00398275800e61502003984f7800e602b6003981b2800e606e6003981ba800e6155e00398031800e60942003980d7800e6187a003982fe800e617fe00398264800e612fa003984eb800e6082a0039864d800e603ce003980f5800e60afe00398517800e6010e0039867e800e6120600398094800e6045200398675800e60a320a348001c2a04000703650001c000c007300630033400b61a4a002d8693800b6029e002d84cf800b6065a002d8000800b604fa002d81b2800b60bc6002d82f3800b60826002d8016800e606ae003985d182962005b0d270016c3494005b0d290016c0004005b027d0016c053c005b099f0016c0504005b01470016c178c005b05e70016c104c005b0c390016c0d6c005b00030016c167c005b05730016c0cb4005b015d0016c056c005b03650016c00b400730121001cc00f4007300cd001cc2c7400730b17001cc173400730915001cc16ec00730a59001cc0e14007304d1001cc1334007308cd001cc0dec00730b89001cc00e400b30c2f002cc247406fd002d8692800b61a52002d8693800b606ea002d81b9800b60bc6002d813e800b6057e002d800a800b6005a005982e280166174a0059804380166010a005982e08016606f6005981ce801660b0e005982e88016600ce0059811480166146a00598108801660bc2005982ed801660bae0059867e80166146e0ba88016c3494005b027d0016c0054005b05e30016c179c005b04130016c0cb4005b02270016c08ac005b05e50016c169c005b05e10016c175c005b0a370016c005c005b03850016c2e2419c5001786938005e1a4a0017813e8005e00ce001786078005e05b6001781058005e0b5a001782328005e04e2001781398005e0c7e001784e98005e13ae001780f78075a002b0d25000ac0854002b08a300334000e1a4e000386928000e02b2000381b28000e04260003846a8019a00030d270000c349400030d290000c056c000303650000c000c0003034f0000c0004002b05e7000ac104c002b0573000ac203c002b0415000ac17f4002b0417000ac147c002b0785000ac17cc002b099f000ac0504002b0147000ac15dc002b0059000ac0cb4002b0083000ac0054002f02e1000bc0b94002f0285000bc0a04002f0287000bc2e3c002f00e3000bc171c002f0867000bc27bc002f02f1000bc047c002f0121000bc06bc002f0331000bc024c002f0023000bc2e1c002f001702e24008e1a4a002386938008e1a52002380ae8008e162a002382dd8008e165e05c0800bc3494002f0d27000bc34a4002f019d000bc04b4002f012b000bc049c002f0121000bc047c002f05e9000bc179c002f0413000bc051c002f0141000bc30e4002f00d5000bc0564002f015d000bc055c002f015b000bc026c002f0989000bc005c004708f90011c23f4004700230016c0d44005b017f0016c00b4015707f50055c314c01570c570055c3174015706ad0055c02ac01630897037d4008e1a4a002386938008e1a52002382f48008e02b2002380ab8008e10b6002383578008e0dea0023801181c1201370d29004dc349c01370d25004dc2eac0137019d004dc049c01370121004dc051c01370141004dc30e4013700d5004dc15cc013705cd004dc056401370157004dc056c01370a27004dc1eb401370113004dc2144013703a1004dc05fc0137002d004dc2c6401370c53004dc315c01370c5d004dc02ac0bc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d8692800b61a52002d8004800b6081a002d82f9800b60a3e002d820a800b60ae6002d8209800b60bce002d82f1800b6125e002d82dd800b60716002d8000800b604fa002d80ae800b602b6002d819e800b6155e002d801c800b60746002d85d5800b617b2002d837f800b60e02002d8080800b6197e002d80168016609020059829d8016618c60059800280166007a0708801cc3494007309f7001cc2ab40073054304c1400b61a4e002d8694800b61a4a002d801a800b6081a002d82f9800b60a3e002d820a800b60ae6002d8209800b60bce002d82f1800b6125e002d82dd800b60bbe002d8000800b602ba002d80ad800b606ca002d81d1800b61756002d85ec800b618c6002d837f800b60f1a) (ReplayFast.packedGroup 2 0xb0d250002c349c000b0d290002c1034000b05f30002c147c000b04150002c15cc000b04130002c179c000b05e30002c24bc000b05bb0002c0574000b015b0002c0e8c000b0bab0002c2f64000b0005002cc33ac00b306ff002cc1c2400b30a35002cc040400b3003d002cc146400b30b31065f400b61a4e))))
def a16 : List (Nat × Nat) := [(0,0x3f819806f), (1,0x622072034019e0af037817804001f), (2,0x3f812007e03781840bc04901a008003e007), (4,0x1fc0cf03f81bc04001f), (6,0x1978c44140077035c19e0cd06082bc10e0800340128092034018008003e00b), (10,0x3b81c80d006782bc12208e), (11,0x77039019e0cd05d02bc11c084), (17,0x8f044012006f02f008003e00e), (19,0x77034019a0c105a02bc122084), (22,0xfe06781bc0c205e02480d404001f), (23,0x31105801c00d70400178092034010007c03600b), (28,0x188819e0cd06082d0122084), (66,0x5a82bf044016a09002480c004001f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bb001ec269c007b015d001ec056c007b0543001ec167c007b0373001ec0dd4007b0aaf001ec2a7c007b04a1001ec021c007b0519001ec17f4007b0903001ec28d4007b0bf3001ec07d4007b01fd001ec07fc007b00e1001ec2a34007b09d7001ec3294007b01ef001ec04a4007b09d3001ec25cc007b0b95068a400261a4a000982f1800261502000981978002617c6000985268002605220005869280016042a0bf08001c349400070d270001c0004000701590001c0014000700030004c01b400130009001ec179c007b05e3001ec2f8c007b0ad1001ec2934007b033d001ec00e4155d0009869380026000a00098001800260826000982b980026101e0009820a80026082e0009828f800260f0a000982f9800260106099e8002c349c000b0d250002c0004000b027d0002c0564000b00050004c2a040013037d0004c2324001305e30004c233c0b8d000586928001600020005813e8001606ca0005800280026076a000982a88002613ea0a0c8002c349c000b03650002c053c000b01410002c051c000b099f0002c2f0c000b02a70002c2064000b05e30002c179c000b04130002c30e4000b035b0002c208c00cd000386938000e1a52000386928000e00020003813e8000e02ba000380ad8000e06ca000380048000e081a000382f98000e07160003828f8000e082a000382b98000e0826000382f38000e0bc6000384978000e0b76000380028000e14aa000386088000e17b6000386038000e06ae000382058000e0006003d84cf800f60b32003d8023800f600b2003d81d1800f617b2003d837f800f60e02003d81a9800f606aa003d8240800f619a6003d865f800f60fc6003d8237800f618be003d801e801a60df200698384801a606420069818e801a614fe0069813281b2200b30d25002cc295400b3027d002cc27dc00b301c1002cc2f7400b309d7002cc09cc00b301bb002cc14d400b3068d002cc139c0fd1004786938011e1a52004786928011e0012004782068011e0be60047828f8011e082a004782b98011e0826004782f38011e0bc6004784978011e0b76004780008011e04fa004781c58011e06ca004780028011e14aa004781ab8011e180e004780018011e133e004782cc8011e1822004782058011e17b6004780ad8011e18c6004780908011e0e02004781aa8011e008e005984eb8016604e60059802c801a613ee006980dd801a617ba068c802cc349c00b30d29002cc349400b30009002cc0e2c00b3040d002cc17cc00b3051f002cc105400b30573002cc104c00b305e7002cc178c00b3092f002cc16ec00b30001002cc09f400b30365002cc001400b30a55002cc0d5c00b30c07002cc000c00b3099f002cc166400b30c63002cc011c00b305b9002cc056c00b30c11002cc102c00b30121002cc1bfc00b30353002cc01dc00b3003d002cc2f6c00b3032d002cc057400b303a3002cc324400b30709002cc31b400b3031d002cc0cd400b30be103644011e1a4a004786938011e1a52004780ad8011e0012004780008011e04fa004781c58011e000a004786088011e0816004781b28011e14aa004781ab8011e02420047837f8011e06a60047801e8011e081a004782f98011e0a3e0047820a8011e0ae6004782098011e0bce004782f18011e125e004782dd8011e180e004780018011e133e004782cc8011e17b6004780ae8011e04ce004780e08011e0f2e004781d18011e063a07088002c349c000b0d250002c34a4000b00090002c1034000b05f30002c147c000b04150002c15cc000b04130002c179c000b05e30002c24bc000b05bb0002c0e2c000b00010002c09f4000b015d0002c0d94000b00050023c0d5c008f0b8f0023c2964008f0a0d0023c267c008f03230023c27dc008f01450023c052c008f03a30023c023c008f05ad0023c2fac008f09c50023c30c4008f04870023c120c008f05b70023c00d4008f0047002cc2a1407a900358034801aa005b0d270016c24bc005b05bb0016c0214005b0b630016c1464146900058692800161a4e000580048001607e600058206800160be60005828f80016082a000582b9800160826000582f3800160bc600058497800160b76000581c5800160292000580008001604fa000580ae8001606ca00058002800b60816002d82aa800b614b2002d8506800b6133e002d8191800b613ee002d80a2800b60296002d81d1800b6011e002d82d6800b617d6002d84e2800b61862002d82db800b6006a002d8631800b6007a002d8042800b616c6002d8187800b6146a002d855781462000b0d250002c349c000b0d290002c0024000b03f30002c1034000b05f30002c147c000b04150002c15cc000b04130002c179c000b05e30002c24bc000b05bb0002c0574000b015b0002c00b4000b0005002cc0e8c00b30bab002cc2f6400b306ff002cc019400b30101065f400161a4e00058692800161a460005800480016071600058206800160be60005828f80016082a000582b9800160826000582f3800160bc600058497800160b7600058002801660832005982dc8016607e6005980168016600020059813e8016602b2005980ae8016602b6005981b28016613ee005985068016600b2009384e28024e09ce0093801a8024e0a6a009381a68024e00ca009380908024e0252009386318024e18ba009382cc8024e133e0093810a8024e001a009380d78024e18fa009380f5828ba00cb0d290032c1bfc00cb07010032c042c00cb010f0494401661a4a005986948016604fa005983f180166193a005983f4801660a6a00598080801661846005981a48016604d60059837f80166037a005980df8016613e6005980958016609fe005981a3826fa000b0d250002c0024000b03f30002c00b4000b040d0002c17cc000b051f0002c1054000b05730002c104c000b05e70002c178c000b092f0002c16ec000b038b0002c0004000b027d0002c0d94000b05b70002c14ec000b02730002c001400b309f7002cc06ec00b306cd002cc14d400b30c23002cc139c0fd1) (ReplayFast.packedGroup 3 0xd30bef0034c030400d3003d0034c0cf400d30a250034c053400d3040d0034c17cc00d3051f0034c105400d3032d0034c2e5400d30bf70034c048400d300470034c038400d306ff0034c0d4c00d301430034c04c400d3008f0034c134c00d304cf0034c1a0400d30bc30034c334c00d30cbf0034c2a5c00d3040f0034c0c5400d30aa90034c0ad400d30af702bd4011e1a520047837f8011e00ca00478080832fa007b0d23001ec3494007b0d29001ec349c007b0003001ec0444007b05e7001ec0d94007b0001001ec1e24007b099f001ec178c007b0a81001ec0a44007b0005001ec2fbc007b00c1001ec2764007b0215001ec30f4007b01af001ec0024007b032d001ec24bc007b))
def a17 : List (Nat × Nat) := [(1,0x3f819e06f), (2,0x3b81a00cd0578280122084), (4,0xcbc0ee06682bc04201f), (22,0xc445a80880240092034018008003e011), (26,0xe103780bc05600b), (30,0xfe05a02440de01f), (35,0x6ee311058010006102f0124068020), (44,0x3b81d00cf0668324122084), (50,0x6220b002000c205e02d8124068020), (52,0xd6065e31106901fc0f1077034019c0cd057828412208404001c40de05e02d014004001f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1712 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1712 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1712 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1712 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1712 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1712 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1712 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1712 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1712 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1712 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1712 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1712 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1712 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1712 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1712 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1712 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1712 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1712 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1712 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1712 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1712 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1712 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1712 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1712 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1712 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1712 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1712 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1712 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1712 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1712 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1712 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1712 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1712 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1712 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1712 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1712 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1712 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1712 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1712 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1712 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1712 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1712 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1712 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1712 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1712 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1712 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1712 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 34, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1712 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3042) : outRef i%2≠0 → outRef i/2<1712 ∧ newAt (outRef i/2)=i := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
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
        · by_cases he9_10 : i<640
          · have h := routePg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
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
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
      · by_cases he30_33 : i<2112
        · by_cases he30_31 : i<1984
          · have h := routePg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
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
    · by_cases he36_42 : i<2688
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
        · by_cases he39_40 : i<2560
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
        · by_cases he45_46 : i<2944
          · have h := routePg45 ⟨i-2880,by omega⟩
            rw [show 2880+(i-2880)=i by omega] at h
            exact h
          · by_cases he46_47 : i<3008
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3042 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3042 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3042 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3042 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3042 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3042 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3042 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3042 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3042 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3042 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3042 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3042 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3042 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3042 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3042 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3042 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3042 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3042 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3042 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3042 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3042 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3042 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3042 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3042 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3042 → wantedMask (newAt (1536+i.val))=get4 s18 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<3042 → wantedMask (newAt (1600+i.val))=get4 s18 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 48, newAt (1664+i.val)<3042 → wantedMask (newAt (1664+i.val))=get4 s18 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1712) : newAt i<3042 → wantedMask (newAt i)=get4 s18 i := by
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
  · by_cases he13_20 : i<1280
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
