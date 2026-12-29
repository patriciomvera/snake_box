import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xc2857d0c405c60c585e915e05bf3c3cf033bd4ee3051450e050c50d050850c142cef0168010616741031670508141c52f14dc06d14c806b14c05063bbc2fd0dfc2cd0ef42d40df437c0b2c3b90ee02d23b802620d203a403fc0fe0e78065018c13704d80a804c813804d00e002b4040 else (if page < 2 then 0x10d84351f087c121a03910e347930e3c32c0ca87dc0c8c78c0c987b93d0cf1d3c50efb3ba47bc1e6c10f1e7810c1e7479c1e3c07701d876301cc75d1d70f1a3be0ee6118c4d4132c4cf13405cf172c6b90f045ca1930f193bdc3ab168858115fc6473c6035214ec63914e4ef118d431a else 0x21b86c321c08e93d5086225586961a608581a6485923448bd3d28f453cd8f2e3c7cf163bf4615201061a1858618185c62518a881220308dd202c62820348ed203c8f823708eb17dc5f6180c7f517fc60017485d71f145d422e85d61f10583162079722dc5871e548cb3d24f1e3bf04e5)) else (if page < 4 then 0x3360cd22b14ccf33eca761484ce11478bad2ec4c402bc8c0029c8c0129c0a6f2fdcbf629b4ab12ab8b2e2cb0b292ca0adf2b78add2af0aba2aecab72ad8a54294c7221ca0729247872a247c92025a8f593d60f563d4cf4d3d20f413ce4f313ca4f223c5cf0c3c00eee3d5cf2125b06c1 else (if page < 5 then 0x37707431ce873d1cfc741376cc933270c893248c96380cc6d3540c67352cdeb31a8d4c369cd373120d9b3134d363664c4c34d4d98309cd213088da53470c253478da13008d973014d043650c04364c6403634d7d2f60bcd3464bd03524bca2f44d612ce8ce22ce4af82b20cdb2b1ccd9 else 0x24f094324fc93624f49443a149402508d773b28d533560e723550ec13b44d2434a4e573498d273954e7e39fce9f3a00ea831d4c7039b8c2c30bcc2b394cc2e30a8e523a44e513a04bea2f8cbe23940be62f94e693934e4c2fa0be12f90e3c29f4e2c32ac73c1cdc7401ce07421ce473e))) else (if page < 9 then (if page < 7 then 0x216c81d1ff87c61e9879a1dac6d41b106a91a6865618b860b176c5a8163054113cc44d0f283b20e483590ccc290053c11102fc0793870e1d3880eb33878e213ad0eb63b64e223ad4df537dced53a88dd13748e963750e9a3b30daf36c0ec335e8913244893324dc93e24d093b2504935 else (if page < 8 then 0x1500493dc4f703db0f6b25b8961257c892224088e223083f1f447d01f3c7ce1f2c7c81eb87ad1ea47a71df877d1df07781dd06b41acc6b21ac06ac1aac6aa19e867419cc66d16cc5670ad02b30aac29f1460d8318c4ccd13fc98f261096d25648ff23c08ea237c8be229c88821e0863 else 0x2fe8bf92af4a3231a4c243060af52bb8aed2bb0ae62b8cae02b70a7329c4a6a2998a582954a51297063e16905a71e945a5239451d14703b11e887a10ebc8690d607672154638144863718d81410ef83bc04f83a00e2c0b40e0037e02c43440f0038e0e10378042410204000f401c4064)) else (if page < 10 then 0x19ec9ee00848171d1c90734505721d20cb5032457a212ccb633c4dfc3604689195cda801e0b51291cdb42db4dc536c4d3d34f0e623b50ed03430e443b18ceb33b8e3133b4cec38c0ec93b00c0b3a50c0933a0daa339cda63690d913394d8f3638c6e2cd8b353110c432cbcc282b0cac2 else (if page < 11 then 0x1f58e2b38b864e2e9810811606141c689d02c1826a0ba8baa2598c0d265419530c862137ec4222ba8a93248c12c395056f15d4dd802488c31a38f6d09fc8f215e491d2d649f501a8945284826f3dc8e0008e4ca40950a133568e75328cca232c495539d8eae27a89ed28089dc255025f else 0x356cc8d1f54d8a2b5ce8c391cc133048e352b60c7c28f8a4b2930d5d379cd6334b4824164052900cc3410cf00d803680d5252094a23148b023888af23248b50edc3773dccf6f2148f6e1ed4f6a3da4f6819145b93d9cf663b6091c226489a20b87d71e146830b10e193d8002f0344d84)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x33d4d59332c7101c48a97331cb1b3898aa72a98b1504b46322a18a4f2d60b740274e463444aa92c68b202c1ca871658d4404c0dd733dcd422dc4bed2d4cbf12a7cbf02a48cb732e0cbc32e4dd93768dfd32e8b0e3804ea61c18b9d2e78e9d3330c7834a87111c507132c4ccca3040297 else (if page < 14 then 0x1788a75032072f2f0cc4f024c07c2bc46c91a8069e1a84295183811e04806ca1b302231488121084c2451d64244092c6e30848395067c081065c6e41b9c4ab20044aa049c1130ce40912d58d432d5cb4a2a8ccb02a14a5e1c3cb7f0328e252aacb522c44e103160bee2fc8c3a2a30a89 else 0x19d432e181019e1b6441b10e095228007de137822625d096817740e60bcc17e088819d24a80dd0fc004608fc20408b80321db821c2d7805d05582ce08bc9a308940fb18f40a50684aad3154a4336705d511a458e1a4409c290831303e810b27a09aa36589df2844b0f27807082814a6b)) else (if page < 16 then 0x23b05d91b98554204c2780ed48fa35e097f109c2722efcbdb38688de1b94271256054f1998228086055911282193538814246cbb815d84d32da81d82ef0bc12f5cc9a322c37a2d8c1a41fecdb82d14b431fb44481aecebb087cbc2153055a07c055320604f024c48b10850209069c4d6 else (if page < 17 then 0x1ba06e90a3424e08f85e0229483713242523b1476110f432015402940a2c1b7152c7aa3af0d402c948801ae876f06e46f60a4c28209f0bb52ee4bc00b54b8a2d18c1c15445c21700552321025522cc6c82edc82d257480809e42022138b4f2f4c1d2153889810c421a2068b6717bc8c0 else 0x920cc9181445a2cb4bde18486dd32b816b089cca7094024f16eca8f0ff099b36d441f176058a1bd095330ec39d2198832311cd3e3824cb438209eb314caf4315087231ccc6f3a1ce6b39b0c523974e863a20c3c2b58c5e3994e5b2c00e593978c5c3a3c6db22d09871b884eb2614889))) else (if page < 21 then (if page < 19 then 0x934af0088438123e487e22044ed262875f1fbcb60137c8a3072c6652ee85c42298b5b1b7023232201b626309242494d2208cc1f437bc87536144511ef476d112c5fd19c04cd2eece2719884320890667198cb482d2cc8f186c535197c22d27e0613057060619208c21cc097b1084dab else (if page < 20 then 0x251c66f1f60dc106886882f7484f368cde93d681880b142ef14e05e7221c22a17a07e70fb80551c746232218a8d2c34be92cc4bae2f588852f50ede10dc1f610481c125e454d16f4ba317e8c9d0be82511798bbe00900720cd4bdc229081c1dc02962aa0a8a13c48b2320830d162c257 else 0x25009520bc16c32304b909189a627d028c22b89e20db06fe27589211c001f3273441d265833b1cb89ac26a4c5a24e42ff36b4b161a509fb083c9ec2838cac17e4cea223cd1711302b8187461c18ac70d3d883672a3817a08d4a9032800dc0e586e11ae024703304551be86f01c5c71c)) else (if page < 22 then 0x26449ad0b042c2276cdc626e09da27089c4272cbfb39c02bf222c6fb1bdcb0c271877f26602b93958eba35c8b0b0004990334ceb813a820e21906ef1c107fa11c82f50c0c9c72a449d51bf46fc020c0901bfc0db25f445e273c1ef00a884d2ec0b620450b47178c9e610a4caa3688997 else (if page < 23 then 0x10305421fd86711e406ed30e0cd43188d9f0f64d9d16e88911990b0a28f49f027bc4cc1968db30fa09a21edcc9905b48763834971145cc6013b87f93618d8827389c332542810b182a727f4bb326689a711189d8275c83a3d94f631ed87861a107d91dcc9d2274ce0527307cd2704d60 else 0x3dd8571100857031649b2)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x26c03823d6c90004606fb3d6cf5b3d6cf5b1db0f5b2cac24c11347870cf02bc1c30f5b22004d82248f5b17445ee0970bb017d48811a4421909542bb1be04fc13f49da3d6c9d9136c9fe1bb0cbc107c9d6055c4fa13708821bdc29910c0aef1374c7e2010f5b000050305b86fd084c4de else (if page < 2 then 0x3d6c1ec3d6cf5b13f89d73d6cf5b276c1f71c104071bf8f5b0becf5b274cf5b3d6c93811a07eb3d6c602225092f1bbc22310cc7653d6c22c3d6cf5b3d6c8fa150c1f91c501f33d6cf5b3d6cf5b2754d9534d8f5b0db06f32eb01ed3d6cf5b09684c718041ee3d6c6f11e8042d3d6ca1d else 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6c1ff3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b07ec22807f43933d6cf5b3d6cf5b17ac1fc3d6cf5b3d6cf5b3d6cf5b22547a93d6cf5b3d6c0483d6cf5b3d6c1de2504f5b)) else (if page < 4 then 0x3d6cf5b3d6cf5b3d6cf5b3d6c1773d6c9e612a4f5b3d6cf5b0888f5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6c77c065866f3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b27f0f5b3d6cf5b3d6cf5b3d6cf5b176cf523d6cf5b else (if page < 5 then 0x3d6cf5b102cbd53d6cf5b3d6c73b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d4cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else 0x3d6cf5b3d6cf5b3d6cf5b3d6c2f93d6cf5b3d5cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b19b8f5b1950f5b1118f5b))) else (if page < 9 then (if page < 7 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b1fe0f5b3d6c4613d6cf5b051cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else (if page < 8 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b)) else (if page < 10 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else (if page < 11 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else (if page < 14 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b)) else (if page < 16 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else (if page < 17 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b))) else (if page < 21 then (if page < 19 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else (if page < 20 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b)) else (if page < 22 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else (if page < 23 then 0x3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b3d6cf5b else 0x4023d6cf5b3d6cf5b3d6cf5b)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x7101880a4023c4082031014f101880b4023c4082031016f101880bc023c4082031017f101880bc053c406202f016cbc25b2f094cbc23f2f088ed016809401bb406202d012e202d0128037d01880b404b680ac04a00df405a02b012e202d01580965611bd603b01780afb01780ac017ac05e02d015de02d015802fb01780b4057a4062029012f20310148097101780a404f9c06e02f013ee02f013801f380dc052027bc052027003ee02f014809f280b405202590846f08104042011c2041010806708084032011c204101080770808403a011c202100f80660808403e0198403e019008e1010807c03b0404201f00ec201f00e80463e1118403e01b007c201f00d805ed80ec03e01bb601f00d802fb00f806c017d807c03a01bae03700b801eb807c02e007a202100880371010804401b0804401a0098402200f006cd016804401b6807402200db402200d005c9014804401348044012007,0xabf0a910a630a350a0709d909ab097d094f09390923090d08f708c9089b086e0841081407e707ba07a407760749071b06ee06c1069306660639060b05de05b0058305560528051204e404b60488045a042c03fe03d003a303750347031a030402d702aa027c024e022101f401c60198016a013d011000e300b50088005b002d0000) else (if page < 2 then (0x3f817c09e01fbe05b027807fe81840ba04dfa05d02d8137e81840ba05bf206102c806708164092019f206102c8127081640ae019e206102880478814409e011e2061028813e8813c092011e205102781268813c09a011e205102781369e14da784be9e12da7847e9e111e206d02881368813c09a04bb604f025802f5816c09e04b9e04d025802f5813c09a04bb604f026812f881a40a2049ce04f023801eb813c08e007ce057027811e7812408e007ce04f024811eb813c092047a084be8211fa084468008002080f8078038018008304102041010e08104062021c102080e40438204101e8087e810407a02dfa03d01d80b7e810407a03b8203d01d8076080f407602d8203d01d80d67612f9d847fd80ec06601bf603b01980afc81040720298203901b80a6080e406e0359b84bfb80dc066017ee037019809fb80e406e033e406e033013ccc2376603701a80cf88104062011,0xa9a0a6c0a3e0a1009e209b409860958092a08fc08ce08a008720844081607e807ba07a4078e07780762074c071e06f006c2069406660638060a05dc05ae05800552052404f604c804b2049c0486042203f303c4039503660338030a02dc02ae02800252023c022601f801ca019c016e0140012a00fc00ce00a00073005d002e0000) else (0x3f81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171f20770348166040fe07903bff03b815c06ffc0ee06701bff03b819c0affc0f207701bff03c81dc0affc0f2077033fd03c81d40cb710a7dc429b710a0dc427771097dc425b7108fdc010007103701b00d00500185c01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500187881c40a2031f104081c4063e20810388147c40e2069028f882040e20698103881a40a3e207103680c7c40e206d028f882040e206df103881bc0a3e208103881bfc40e206f034f881c40de06dfe06f02780bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0d602fe206d02680b7e81c40da02dfa0710368137881b40ca02dfa0710368197881b40d602de206d0358137881a4092029f207103480a7c81c40d2049f20710348197881a40ce029e20690338127c81c40d2067b0853ec212fb0847f081740b2021,0xbca0b9c0b6e0b400b120afc0ace0a9f0a710a430a1509e709b9098b095d09470931091b090508ef08d908c3085f07fb0797073306cf066b063c060d05de05af05800551052204f304c4049504660437040803da03ac037e0350032202f402c60298026a023c020e01e001b201840156012800fa00cc009e0070005a0044002e0000))) else (if page < 4 then (0x2e41620a9052f482a414e0a5a90538294113620a905382979c16e0a9053d782a414e087e505a829404bca0b50568296b41520a5012e0828413a091c1050827c1237609f04e826e7c13a09b045df82dc13e097d705b825c10fae0b704f825f5c13e097043db827c12e087d704f826412f6e09f04c825e7c132097043e8824411a089910478234113a20cd04882373415a091046e6827412208dad04e824411b9a091046822eb412208d045ce824411a08bd10648244113620a9048822724152091044e48264122089a904c824411392091044821ea4122089043c081c40c20418103c81c40830207d0388106040fa079038c081fc0e20418103f81e40e30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2e37f0b0dfc29f7f0a6dfc2937f0a0dfc2777f09bdfc25f7f096dfc2537f08fdfc2237d0bcdf425f0207f03e81eff81ec0b603b,0xa1609e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301bd01a70191017b0165014f01390123010d00f700e100cb00b5009f00890073005d002e0000) else (if page < 5 then (0x80830417a0b980830417e041c105f8284083820bf05881070417e0b9020e082fc17a041c105f82f4173fe0bf05b827ffc1820bf04fe082fc15e09fc105f82dc13f820bf05d827e020fd06082f7f41820bd04efe830417a0adc105e82b413b820bd05a82b7f41820bd05de082f417609dc105e82ec15b820bd05d82d7ec1760b3055dd82cc15609bfb05f82ec1677e0bb059826efc1760b3055fd82f41760b3bd05d82cc1377a0bb05982aefc17a0bb059fc8304172099f906082e4153820b90548267e41820b905ae082e416a0a9c105c82dc133820b905b82a7041720b705adb82cc14e097f705f82dc1677e0b7059825efc16e0b3053fb82e416e0b3b905b82cc12f7e0b905b82cedc16a0b3019dd82dc16a0b38083c41820b1f106082c4123e20b10548247c41820b1054f882c415a091f106082c415b620ad0548247c41620af048f883041620afed056829411bda0bd0568296f415a0a5046d782b415608be90548294113d20b90548296e41520a5044f482c41520a5,0xbc40b940b640b350b060ad70aa80a790a4a0a1b09ec09bd098e095e092f090008d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf107683440e30107883b40e3e20ed07481c7c41de0b1038f883bc1a20718083c41de0718083c41de0d1f107783a40e3e20ef07681c7fc1e20ef057ff83c41de0e7f1076833415bfa0f107682b7f41e20ed066f883b41ca0adfd07883b41cbfa0f107683afc41d20c9054fc83c41d20a9f907883a4193e20e907282a7c41d20e7054f883a41ce0c98083841b20d18083841ba0d18083841ba0d98083841be0d18083f41c20ddfd070837413bc20dd0668277f41c20dd066fc8364192099f90708364133c20d90648267e41c20d9064fc83641ae099d906b8324133f20d906b8327e41c20d906bf083641ae0c98083c41c20d1f10708344123e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066f8834419a0c9e10688334193e20d106782474419e0c9048e8833c19a091ef067832c18f9e0c9063821f9419a0c9062c001820be05e02e01600a0808304142041c105882840830106082e4083820b90508106020c105e81070417a0a1020e082f4172041,0xbf40bc50b950b660b370b080ad80aa80a790a4a0a1b09ec09bd098e095f0930090108d208a308740845081607e707b807880758072806f806c80699066a063b060c05dd05ae057f0550052104f204c3049404640435040603d703a80379034a031b02ec02bd028e025f0230020101d201a3014c011c00ed00bd008e005e002f0000)))) else (if page < 9 then (if page < 7 then (0x35c0afa2051cf027e681372c09792049c7023de80f6ec07772039b701bda80d6c40635e02fad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f8d006c5802e240130e0078083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20e18083f41f20f18083fc1e20c18083fc1e20e1fd07d83ac177fe0fd07d82effc1fa0fb075fc83d41d20d9ff07b835c16ff20f707382dfe41ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839ff41ea0e505afe83e41ea0b5fd07c83d41cb0007883b81d80e806802c2000f107703a01a00b00384001e20ec0740340160070f106882c40e30107882c40e30107883440e3e20e905881c7c41d20d1038c041e20e9038f883b4162071,0x93a0925091008fb08e608d108bc08a70892087d08680853083e0829081407ff07ea07d507c007ab07960781076c07570742072d0718070306ee06d906c4069406640634060405d405a405740544051404e404b404850456042703f803c9039a036b033c030d02de02af0280025101fa01a3014c011d00ed00bd008e005f002f0000) else (if page < 8 then (0x4e00f003d801f8b1c0f811bbf621ac7581a77f81f807e03e7f03e00fc078fc07c01f00f1fc0e003f0183f01c007c0307c03800f0060e00398183800c0055fe06701f809df80ce03e013be019c0780276701cc09dc00ce030013b380aa04efe06601f8099f80cc03e01338019806002667033009c04cfe06401f8091f80c803e0123e01900780247003200c0048ce0640138091fc0ba03f00ebf017407c01d7c02e80f003ae005d01800759c0ba02700eb3017404c01d6402e809003ae005b018006d9c0b602700db3016c04c01b5d02d8074036f805601e0059f00a803c00a3f812007e0087e02400f80109002a8042b012002c00878830414a0710208097660b2d980cb4a0a4d2809202081ff03ffd81efdc0efde06fed036f581afa40d3ca065e1030ef817f740bbb2059,0x95b093b092a091208fa08e208ca089b086c083d080e07df07b0078e076c073d070e06df06bd068e066c063d060e05df05b005810552052304f404c5049604670438040903da03ab037c034d031e02ef02c0029102620233020401e201b3016a0154013e0128011200fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xd904c825ee41320979904b8226d410b6a09db504cce8266ac13608bcb047822eac11e08b9b047822f2c11a08bab046822e6c11a08b8f046822f1c12e087a704b821f1c11e08797047821e9c11208797044821e3c1120878b043f3019eb02580afd81ac057ec0d604bda06b015fb03681afa819404bb40ca025f605b00dfb02d812ef816c097740b601bf605d02df702b805fb815c08fdc0b2057ea035019ea033012fa035019f2035019dd00e8036e808403be808403b0807401b0807403764072019b2019004d9010806790108066100c8026100c805f500ed500cea019e8066580ac0172c03600bac03600bd803c0171c04e0079c02e007,0x7c407a20780075e07490734071f070a06e806c606a406820660063e061c05fa05d805b6059405720550052e050c04f704e304c204a10480045f043e041d03fc03db03ba0399037803570336031502f402d302b30293027302520231021101f101d101b0018f016e014e012e010e00fb00e700d400c200a100800060004100200000))) else (if page < 10 then (0x69416c06a03300db841680a104f8212aa002800dc00ce06601c40a3b307883040830007883b81a00b005682340e1a505682a7101680a74a0c1020c001c20dc06b83401411a02d00e803801b0055c010007103701940a004d01800a6bf8156000f7070835c1a00a0f107282e016a0b0054829a000fd07a03b01b80bcdf06b82f81700b70596cc076037d280d7660bb05ad380dc05e028013c094007be050027c1340960476b02d81300970435a82bf82d6f81600af055029811db305d82df4a0b5fb07582afbc1d60abef075832fec1de0ebef07683afdc1ce0a7ef073831fbc1d20e7e50628297d41ca0a5f50728317b41ca0a5e90728297a41ca0c5eb073f58397dc1ae097f706f835f641ae097f505a8297d417a0b5bd05a8297d41720b5bd05c82d7d416a0b3b50598296f416a0b3b905a82cf7417a09ddd04e8236f413a08ddd04e826ef413a09b9d04d823764172099d904c8226e4132089,0xad30a960a5a0a3509f909c909650942092208ff08b5086b07fa07e20798074206f806af068c0676065305fc05b305770552050904e604d004ae048c046a04480426040403e203c0039e037c035a0338031602f402df02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 11 then (0x57f067013b901900c5e40660316cc076035f006002c415c090ba05600bc05600bb4c140060020007c03701800b40417007803901920c60440210100071037014409a048018600102d014209f0488213401520a5050024411c08caa802f00f803ed3008403e011d805b82a414009904b0247660f805d02d80f1a504e0263601a00cc06483181100848f017807c01f00d005801d7c0bc05d82c815409aac05401c4082031fd07d03d01d80dc05e5a6030808403fdc0c105d82c015e08e045fc83841700a004c8258111fc0e006002040e3a00cc05802b014009c048822010800ce907283271102a0051a501680a6000f907b03a01b00b89401940700300148098011d08e2e0e5035019afc07f038815c09e04101beee358d5402780bc01ffc0fa07803b01d60ce06502b815406eb802000e206e0360134092030014fa83c40ea071ff060828013e09a0474001c20d006082f816809f0425380e206e02f013c09201f003e941e2071e106e836419a0b4042554027807c01fd00e070007e83e81e80ec05e5380e206102f013c08c02f0077f837c13f4e06603200dc05e02d814009e00efd07083741b20b40426cc1be0cf06002fc15dc20df067f0837c13fbe0cf04fc001c20de0668324141f80f507202d00e9fe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488213e01ea0e405a01d2aa00bc02200f,0x101f0ffa0fd80fb60f940f580f1c0ea90df70de20da60d500d1e0cec0c960c590c360be00b890b400b040abb0a890a3309dd09a10924090208dd08ba0870081907da0783076b073906bc064b061c05d3056f050b04e8049f046d0455040b03a70385031402cb0281025f023d021b01d1019501730151012200e600aa006e00320000) else (0x1fc0ef072833815d820bf05a02cc13f9c0ba05b02cc09dfe0c105f82d0167d40ba05702ac115fc0f807b83981adf00e006c8358191f00d906b0320131c00d906b0320131cc0d6067032018fd40ce066032c115fc0e006f833813d900a804c022410dac0ce064031c10dcc0d6064031c10dfc0f0077833815dfc0fc07d83a8175820bf05a02cc15f960ba05602ae6607202d01580a92f07501e80dc06c03581280557107301d80dc068033811804dac08603b01780b0057023009802c00e004001efe0d603b01780b0057023005a3e0d603b01780b0057023005a9e08a02500a803400e006002efe08a02500a803400e006002e5e08a02500a803400e006002fb41cfc0e5d0c0e5d08e2e0ea07301a80cdd08e060ea07201a80c9d00e2e0ea03574238183981c806603274038b83980cdc58dda0e40325a604e0072d30260031cf8e2fc50ddbbb8d8a0d602b6ec362e5f06601334e197f2f188f1117ef1117e4168034ba60ac0165fa2e9df82e8e901e1a403870237683800c1bbc1c0060d620d602b01534e833809d97c190048c460b601b57e0480043641a406057e2aad54043021000d5501140840055d02d81680b3,0xd7d0d410d050cc90c8d0c510c150bd90b9d0b610b250ae90aad0a710a3509f909bd09810945091608d908750811077a071606b2064e05ea05860561054904fd04b1047f0433040103cf03aa0385036d03550323030b02e602ce02b6029e026c0247022f0217020101eb01b901940162013d011800f300ce00ab00930061002f0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xf605f02e016e0b20537f030017e0ba05b02bbd01780b805a82c81497c0bc05c02c01400408002f81700b00500102e01600a90530290111d00b805802a414c0a4ec06803341940c40467603701a00cd0650313a01b00c90630310111d00d00648318188088ec05e02c015a0aa04656027012008d04500326407201d00d8068033b0050024411c08c04463029812c08e044021f7817c0a004f826811ddc0be05802bc15408ea804c02401120860047803801a20ce0660323e01d20e60720320151d00d80680324188088dc06803341940c40467603701a00cd0650233401600a00488238119a00a00488238118088ba05702b015608a0157e03c01da0e406602b33015809c04682280190007c83d01d00d805c7b03b81d00e7063029bf01da0ea0720330159dc0be05802bc14c08ede05f028013e09a04b6f02f813e09a04b023bd817c0b805b829812dd00b805802a414c088f605f02dc1640a604b6c02e014009904b0223841bc0dc06c03401410007083701b00d00504001c20de06e03601410007083781b00d00504001f20f607a03601710007c83d81e80e805c4001fa0fa07603701790007083781b80d00506e02f014009d04d0232000fd07d03d01d80bc8003f41f40f40760372000be05c02c013a040e0050827813809804870030014209c04c0242000f907b03d01d00d8f407603a01ca0c40527f02fc1740b6057027be817c0bc05d82c81550005e02e01600a002040017c0bc05c02800810005f02f01600a00207602f01600ad0520233b01780b005682a8149f00b905b02d0150098e0047818003c010,0x124411fb11b21169112010d6108d10440ffb0fb20f690f200ed70e8e0e440dfb0db20d690d200cd70c8e0c450bfc0bb30b6a0b210ad80a8f0a4609fd09b3096a092108d8088f084607fd07b4076b072206d9068f064505fb05b10567051d04d3048a044003f603ac0363031a02d00287023e01f501ab0161011700ce0085003c0000) else (if page < 14 then (0xee06082ec15e0ad04700bbb817c0b705802bc13e087f605602a00e803801b0057883041740b405981c4083fa0f1070835c19a0a0048c001fe0ee06f02f816e09b9401a007003001480980111002800c002200e00600234019a0b0050027c12208bbe02000fa07403601700797804001e40ec07402c00e2f008003c81d80d005801c5e010007903b01d00d003890018008002100e006002140060020007c03c01c00c25803c01800b40540240064b00d803c01800b404800cbe02000fa07a03601700797c04001f40f407403600f25c06e01f00c005e02a0074b80dc03e01800bc0540269601b007803001680a80192e03700f806002f013003a9c06e02f014009e0460075380dc05e028013c094046a701b80bc04f025011801d4e03701780a004f025003afc07f03d01d80dc05e01f4b80dc03e01780a804c00e9d01e807c03c01d80a80351e02f00f804001f00d003a20050018008002200e0044780bc03e010007c02c00ebf02000fe076037017807d7e04001fc0f406e02f00fac008003081780b805001058010006102f01700b0050b002000c205e02c01400414c03601700a004d025003220050018008002200e0064d80ec03e01c00dc04c0169401a00700300148090011bc0d904f826813208ef007783b41c80cc0566f02dc14009f04d023bc41920a9050024411dde0e705c02c0152088ff07083701a00c10506802c01400910458223401600a0048823010f0005e02dc1600a00206f034019e0ca063023a3405a01d007003600ae806c03401920c60627403601a00c906302237814009f04d025811dd80b005682a814808c8003fc1f40ee06f02fbf017a0ba05a02b01397c0b805b82c814c096f605f02e016e0b204b7d02f81780bb059026b401600a00488238111a00b00500244118088,0x1488143213dc1387133112db1284122d11d61180112910d2107b10240fcd0f760f1f0ec80e710e1a0dc30d6c0d150cbe0c670c100bb90b620b0b0ab40a5d0a0609af0958090108aa085307fc07a5074e06f706a00649060005b7056e052504dc0493044a040103b7036e032402db02920249020001b6016d012400db009200490000) else (0x38019c0b6038814406dc00ce0388144023fc0ce03881bc05f0007f03b01b80bc03e010007c03400ed6217e04001fc0ec06e02a013c07d6a0120041010807f771b140be04f00fe940e70007e83841bc0d005a02801090007083781680a004201c40a204fba01a504f010404355025c07103380f806002f016803ba083f00f9d041f0078ff07703781820be05d02bc14209b047010405d5c06e02800f806002f016806402200e005e7024010007f038818409e03e017808002355023e090037014007c030017808002200eae04001fc0f406e02f010405e02d015003a780e206e02f010405e02a010007c03400ef106402ec1680b3057827c122084038ee02f014009e03e01800bc01c00d005df02e41560a7050027c11c086042007b380dc05e028013c07c030017802400f2f04001fc0dc05e02d814009e03e0074001fc0dc06102d814009e03e010003a2208003f81b80bc03b01980c005e00edc04601f00c005e02600b00380100078003841bc0d005a028010804c02455409701b807c03b01800bc05200e8003e41d00b7059829c14009f0476e028011c07c0300178080022007aa811002800c005a02000c804401d550220090030813c06002d00c8046aa04b80dc04b01f00dc06002f0077203401680b0052828012208e04255409701b80ce03e01800bc05a00ea781b80bc03e01800bc03e016005f883901680b30540294108071019d5409701b807c030017803801a009ee06e02b814009e03e00f806801d0007083701a00cd06482801180898003f01c20d8068033014009cde06b028013e09a04c023810db30d283f41f40ec06e02f0169d08e060b405282100d4066016ecc2800c005a80f80740300104b80e206701f00dc06002f0155e010007903b01a00b004101bd200f206802b814009e0490045f02d814009f04d026011c086b803c0100071037013405a011a601b00b8050026803c0174e03701780a004f023002f8417c0b404f826812c084e105b82d013e09a0470212000f907a03a017e0b7059f202d01620af0528244109f20e106f03401820b40427e83341820a004e8268119e20e405a02c414a09104240017c0bc0548294140040f107203041680b10528213401600a9050027c122087,0x1972192918ed18b1183417c117821743172d16c91658161915a61581155c14c5143b13b11324129a121011931117109a101d0f9f0f220ea40e280db70d440cd30c640bf10b7e0b0b0a9b0a2809b7094708d4086507f40790072d06c9066305ff059b053704d30470040c03b5035e030802b2025b020501af0159010300ac00560000))) else (if page < 16 then (0x1980ac03e81c40dbc0c1e00ea07201b405bb30d285f810007f03e81e40dc05e01f62207802b8062028ce06402400e2051ce057007c01fac01e00ce04882340a201cf007203380fe06fd283f41c80e106082f8161e00e406082f81600a004081fff81e00ef072038419c0c105f01f806201fd283f019c07c00f803f4a0e406802c015e0a0048e941c80e10678304123a507e83841bc0d0060fc0320150071034df816c08003f81f40f206e02f00fb4a0e0067018003e00ffc07c02d80fe07c03bdc01f80f8078033010006e02800c005a028d983f00f803a01b740376869425c0e403700f806002f016803b819888aa812e07802b80dc03e01800a001d97834a0ba02080f4051a507f03380be01fd600f0067033019008003701780a0030014003a000fd07d038419a0bc056e70330120071028f801c34a0de05f027c123d00e2e1a5097039017404f01f00c005e029b4c0610208087b81c80be05802bc1520a50476ee362969823c05e01f008003e00eee05f02c015e0a90528280123a5072038419e0b005002474a0e406082c4123a5067830417c09fd283841820af04feee362955023c05e02780f804001f00ce941c20b3057827c11dbb8d8a55408f017807c02000f807401dd00e2e07f037813ff81ee0c705b7f03c01c80c105782a413e09104769417c0b7054827c1320910476ee36281fc0be04fddc6c503f817c03fd00e2e6c50bf02000fe06e02f00f8077b30d283e01ea0e4d9869425c0e403700f806002f014803b4a10007083781920a0048e220d280b0051a7034a0e8060824409804801455409701b806e03001780b403e00eb803e01e008003e81c40dc05001800a34e838019c071028dd00d28278120021f006002b811e071e8470307201fc0e206f0325540a7019c0a004f01780ac04e00ed6212f04001b80c2054028013c04000eaa806e02f014009e03e015809c04001f0075d00d2823c082021,0x15e515a9155d14df14a01464143513dc13a0134912e6125c121211bb1171112710eb107a10300fe70f5c0f1f0e920e050db90d7c0ce20c8b0c4f0c3a0bfd0b700b3e0adb0a680a0509ae0971093408f70877082d07ad076e073f06cf066b062c05ed056d053004b2045b042903c3035002d202930254021801bf014c00cc003f0000) else (if page < 17 then (0x38b9b14cbc1b30d285f81f80f804001fc0dc05e01f7410d986942fc0fc07c02000fe06e02f00fb11069415c04f007f42358955029c0e403701b40c805e02a014009e00ed285f829c08003f81b80c805e02a014009e03e0075381fc0f0072033813c09103f01b80c002eba00f004f01874e83380fe05f02a780083a11ac4aa814e07281b80bc054028013c01d88834a0e5ddc6c52aa01ac09e04b023eb1030817c0a801fc440f001880465c12c078034019c0ba050024411c04e02080dc06002f0146b00d2833813c00fafc090027803f58955023c05e02a00f807602000f803afc0694058028f806603200e20690266cc34a0fc07a8393c01da0e4066032c159bc0d7067831c14a0a004f823811ba507f033813c07f02ff423819bb8d8a17e07202000fe06e032017807c03bd381a5072034019e09f048813009155023c0b602f00f807602000f803ba086942000e407082f01600a003e01e0081a506702b813c00fce05d027807400fce064012005e00ffe07803841a00cd064830015209f048e941c80d0067833419209f048e941c80d005782801232c03600ec06002d0150074023e00c0048823f4a0d006783341920a904f824411dfc0f007083781a00c906203001520a004cf030a783c010007f03701780a003e01800a3a01c5c2e00f004001e40dc05001800b74e05c01e00d104882000dc06002800c005bc0c2fc17007802000fe06e02f014007c0300145f82d01660af04ff4038b9b14aa814e03701b40bc050027803bc01c80ae03f81bc0c97c04001fc0fa06c030816c079a506782f813e091d6205a02b0153a0840418207c03c6702400e2061028eb00d2833803e00fd6208003f81b80c2054028013c07c0200076ee36281680ada507203401820910476941c80cf05f02bc123ac425e08003f81b80a803e010007c01dc5c2e01010780304122080037014006002d0146941c00ac0540182fc08003f81f40dc05b01f007fc01c00d1057024410006e03000f805000ed600f006702400a3a507082f813e08ec440f005700c405f88834a065,0x178a16e316561617157014cb1440140e13cf13ba132d130812af1270123e117f1140110e108e105c10130fd60f8d0f1d0ed30e2c0db90d460cb90c7c0c400c040b870b230ad90a750a4609d5094b08be083e07b1071706db064e060505a10564053204f304b7047803eb03b9036f032502a5020b01ce016a00e000a1006400250000) else (0x1ac4aa814e03701780a8050027812401d0007c83d01e20e807003201820a905274238b83940e206f017d0018008003880f807602d01066830017a0ba05a024411bf60ec06e034019c0cd0620247a11c0c2fc17007202000fe07903881b80bc050026812407c030d6217e04001fc0fa07903701780a803e8003fc1e20ee07083401820be05055409702400dc05001f00c005e02d014808002200ee847032aa04b81680a504201b807c03001780b401da508003e41e80e106082fc1700b305802b4141ac4aa814e03701ac0bc054028013c01dac4aa814e037019c0bc054028013c01dd08d6255407202d014a08404001fc0dc06402f01500a004f01f00c005e02dfe07803901820b705782a411c088c4409e00f68030417a0b005682a412208c0425a605ada6020808403ff80cc03881b405be00e404882000dc029e6040d62073fa07083781ac0cd065026afe0d703d01780b805b025006b771b141ae05ad620d702d0152000e106b034014009bfc07d03781ac0ca05e82e81680ac8003fc1ec0ee06b02fa000fb07083581a00a08003fc1e20eb06f035817d0007083781ac0d006082d0130084df06b026f5813e09b045fd8358137ac05be106e835813bba0d60668277f41c20dd06b7083741ac0cdfd06e835819bba0d604dee8358197be0dd06b7d83741adf40de06e035819409ad705d027013608afc07003741ae09cfc07003741ae0cceb06b0334197ac0cd065822f5819e0cd065ef8358197f80dd06b8330139fe0fd07d835ba11a742e20e406702000fe06e03201500a003ee060fe07803900de064f006082a0101d08e0617e07202000fe07903701b40c805e01f5a60480184043e00e406082a0122080fe078039018209103f01bc0c8060,0x13e1136112e31297123311dd117a10ac102c0fbb0f140e6d0dd50d550cd50be00b700b4b0adb0ac30a910a550a0c09f809e0098a092608f408c20878080807be0774071d06ac068a065b0639062405f505c6059705680539051704f504d304b10468042c03f003b4038503560327030502c9029a020001b4018500eb00b900700000)))) else (if page < 21 then (if page < 19 then (0xd2853819c0cc06401b80bc05602a014009e00ed283841b80bc04e826812208b9701c40dc03e01780b405400ebc02000f20760340084033c5c1fc0f007203380e406fd8a0fe07003380e405fd8a0e006701fc0bfa507f038018007e010ff03e01e00e004f0207771b14aa804f026812c08fc0c1fc0e403901bc0c804fef06f831c17c0a004f823b4a0ce05f02bc12004e010dd00d283c01c80be05782440c3ac423c05e02e81640a803e010007c01db307c01e0074036d283c41c80cd04f82478185c02020f006081b80a0030016da60d283901820b1030fc02f817a0b905a02cc1500a004f827411da50bf039010007f03e81b80bc05101f703311155034a12e07201b80c803e01800bc01da5078839017c0af04feb12d4050410006102f014007c03b010007c01db30d283c41820be0580207b483f81f80f804081c7a083f01f0081038e942000fd07c83841820bd054f40362955034a0f006082000dc05e028013c06002f007742358955029c06e03201500a004f00f803a000fd07d03d01b80c105dec507c03801ae0cc03c0176fc17a0b605a02cf11050018008001f00ec0600290107003200e2051026f883841bc0d006082d014008402601236286941fc0e002f807f8183f81c8072037819005fa507803901c00cf05d82440a204101b69419c0bb0470138082036010e941e20e4068027c123fa0f1070834019a0ca0626cc0a203a01b4cc0e405f02a013c03f55026612e037019007c03301800bc05a00ed983f80fc03a01b6cc1c006001d00db4a0f1072034013e0910476941e20e4068028012208ed2833c1820b304fecc17407101d00d8063888aa80ec07402f01740b8058029005e02b013ecc19c04e01d00da000fe06e02f00f807a03b01980c005e00e8003e41c20d005a027c1097003f81c40d8068028013c0820308801c409202900e804401dc5c1fc07103780bef008003c81d80d006501c00d7a01c541ca06a0337883041740b605981c4083b307f02e816c07eb5009c04c018404201fd203f417a0b5,0x172c1694163015cc1575151c14d01491144713fe13a5134c12f6129f123911b9117c113210bf10730fe90f6b0ed10e870ded0d960d4a0d0b0ca70bf30b660b0f0ab60a7a0a0709cb094e090208a9082b07c7077d072706f706ad062005e305a6054f04f804bb047103d7039a031002b9024801f101b2014e010f00b9007c00300000) else (if page < 20 then (0x16a41fc07e03965e0d980e806dac019c04e8003fc1dc0de06082f81760b7c4411e060828412205e01f006801dbb8d8a17e04001fc0dc05e01f00ec06fe20e106e035c182091d8a0fc078834412206002e815a000f907403941b00b805ac001fa0ec07583701780bbd906971115502200ec074030416a0b002800c00400110076220480043111744aa812e074030416a0b004801b80a003e01b80c005e020008e222aa03a01820b004c821006e02f013e882440be05401800bf6283f81c00ce02fcb80e206e02080ec05e02d00755406882440be05401800bf5883800be054027e940fc01ee847030b882d014a07f038812407c03701800bc05a00f003e941c80e006703301900ae030017809e041c441a50570104063a5070034419c05fd2830017e0b005702b015609104702234a10007e03841a00cc06402c01500910466942000f1072033c123980ac04d82374a10007203841a00c806082f41600a904e82474a0f107203841a00cd06082c0123a5067030412205fd283b81c80c105782474a0ffd8a0e002f813c03fd08d8a5540a703901c00d104881b80c8060027807c01dac42c008003081700a002000fd5409781b80bc05002780f804001f00769413e07ed285c02000f007083781a00a004882000dc04f01800b4051d00e2e5540d284b819c03001780b71106941e00e106883381900ae04f824311069425c0e006702400c002fd2830417e09fe806220d9869415c06e0280080023ac429c07b03b81b80bc054028013c01da5072038019c0cc06402b80dc06403001780a804f01800bf4a0f107203341920a9050024758955029c0f106882440dc05e02a013c01c006d2853819c0cc06401b80bc054028013c05e007b4c55408f03380dc05e02d813c09a04901f00dc05e02100f805b4a0f1072033c182091ba01a507803901a0091030eb00d283c01c80e106082b4122051d381a508003841a00c105802a412204c02465e0d285002580c005d02000d806002a00c005e0280108078021d00e106b83401920c40446941fc0f007403841ac0d006483101800a9050027c11c08d0445d00d283901c20cf0548244043c0c1fc0e406702b80e406f0327883901a00cf052827eaa069425c0f004001b80a003001780b4023e00e405702000dc029d381a50a7033019006e02f015009e00e,0x1a691a371a0519e0197c19091889184017da1783172c1716166f164a156f14ef14a61467140313aa136b1348128711fc11bd118011021077102d0ffe0f660ef50eb80e6e0e580e190d650cff0c7f0c5c0b9d0b2a0aaa0a440a1409a10921086207fe076406cc05fe05b4055b04e8045b038d0337026b0205019f015600c900800000) else (0x25007903881040600290130023a084a01820b905a81c406002901300235896a016a07903081740b2054aa811002800c005a029010004401d820bf05a02c413f97c2c010007f83dc1c80df05e02e016806f03081780a8020d625540a701c40dc05e02a013c09a04b023803bc419a0b4058028012208e04267830417c0b404f8212bf03401680b0056828009e00fe8470303501980c9e20cf06082d01520910425a805a80700310006e836417c0b405802801080408003841a00c105f027c122084d283f81c209f04081fc0e30007f03f41f20e106802fc1680b00570210081ac42000e106b834014009d04001fc0e206e02a013c09a03e00f803a000e106f83401980c90500264122084b500b5020808403f0007083401740a004f827011c08a0448213580fe07102f01600ae04f024810406e016c105b02d0166071020e082f41720b705a02cc14009f0470213c41920c105a024411c0848003f41e80ec070033017809cf807a83c41c80b4038da804e0260082021008c001fa0f907b03a01820b5f107282f016a0b005682335883841b207f03b815006fe20e4068033c13e084d3a1110700338100071037015004000eee068033c14009f0426942000fd07c83c41c80e106082c0109a508003f41f20f1072030417e0b00507030d285f82020f107203040fe06402f00bf3018a0a5d8a1a508003f41f00f1070030417e0b805802a414c09103d81834a10007c83c41c80d005f82f41600a9c441a508003c41c00c105701f803fa00c105e02e41600ad05482801300910420043c41c20c105f82f015c0a003881000630007883401820bf05e02b814009804201c4080031ae05602a00e20318003041780b405802bc140040c4457fc4403400e0063c41c20c1058024411c088b50554088027013005001800b404001100765e09703041780b805a82a80dc03e01d80bc01db00c105482801320960447f83d81e20ee060827e9807d03881700a004f02680300173a03d00f807803b01780b40357e04001fc0f406e02b80fb2f02e80754e06701c80dc05e02a013c09a0490074a80d403a01600ac0154006002000e203e01b80a4041a00b405802a412208e0420103f81c00ce03f817c081e00cf057810364040,0x196218fe187e181817a5176916a8160e15ab156214fc14bd1467143513c41360130912711196111810d9104e0fc40f7b0efe0ea80e440dfb0daf0d580d020ca90c600be00b970b190a9b0a0e09ec091e08a0082d079607190674063805d405bc058a053404a7040d03b7036e02fd02990242021d019f015500f1008e004500160000))) else (if page < 22 then (0x6803201600ab054024411c0860426f02f816e0b4050027c11c084d005a02c015a0a00488238021a00c905a02c01400910470043401680af05682801220848003fc1dc0e406f02f816fa5078839017c0b40578238109e20d006483101600a905002441093e09104782133c12208f0426f02f814009f04b02441093e09d04d825fc41da0e6066e802c014009f0488230021fa0f807883901c20d006082e41320840380182000f907602fc1780b405982c015a0910420102000fd07c83b017e0b405982c015a0a004201f0081a00c1057828012208caf04f823c109d00d006483101600a00488220108048cd05a028012208d0448213a019a0c906082d01600a90488210021e20ea0748327fc1e20ef0727883bc1c80afd005802bc14009104657824411e0848a0430213901680ac0540297a81cc0e4b5009e0480184043bb8d8a5a808882d410006e03081780a004f010003bf81ae07e02d74108003c41600a004f824410007f03881b80bc0500204001dc0be05802bc14008e02074238b83940fe06f027da60d9850018008003e814407c0300105701b80c205e02a8140060020008cf0184042011de06082f81760b705a827c11e084d806082dc14009904b02230417c0bb05b827c1220848002f81680b005682801080408002f81680b00548280108040e846b12aa02000e206e03401900bc054028013c070030014809001c0088003881b80ca05001c00c005a0290120022000f905f02d01600a004201025803c01800bc05a024006002fa083f80fd40060020006a0330180083781a00be05b02c014009f0488213a11ac4c440d00580280122080038814009e03c01c00c005e02d014809003e00ec4412c06802c014009101e00c005e02d012001b110157401820be05a02c014009f048ff82f81780bb05c02dc16a0a104f823b4e838019c08003881b80a8030010004401c00c8003fc1dc0c105f027c12208eae0177f83c419e0c105f0244109ac42fc08003f81f40dc05e02a00f806e01ffd078830417c0b805a82c0141be0c105f02ec16e0b5de05f028013e0910470234112084,0x17eb177b171816b5165215fc15a5154114d114a21473141d13ee13bf136912d2123a1195114c111d10a0104a0fcd0f9e0f6f0f400ef70ec80ea60e6a0e480e090d620d330c7f0c1b0bcf0b4f0adf0ab00a4009ea0994093008cc07e4075a06f60692066d061605a604a4040a03f2038f03120278021401ff01a9011c00b900700000) else (if page < 23 then (0x358955010006e03081500a004f010007ed3838019c0a104882100e204101b00b0051d08e2e0c105b82c012208403881bc09fc00ce060028412207102080db8019c0710288127fff06b02f81780bb059026b661a405a02b01500a58003f41e80e106f83401820bb0500276000ff07c83b817c0b805b82d7801820b705a02bc10806001d007b480fc07c03d416988815802c8083c418207e03069010206101d00db401600a004f824411988810b97c3480c105d82dc16a0aa04f8213b817c0b005782a813e084c4409002080d0043978366035cbc1b305ae5e0d204001fe0ee070027c12206000f65e0d204001fe0ee04f824411c084d380cc0264001fe0f107202ec13fa701900b603881a008203001780a40400110077e03801ae0cc03e0177fc1fa0f1072037817dfa0f906e03641ac0c105e02e41680b303e4001f20f507883901820bf05c82d01660a5042010004b0007e03e41e80f1070837c1b00d005802b41540a004edd00d283901a00cf04f0210043fc0ae05401f80de04f8003fc1dc0e406f02f81680b3ff07883901c20be05a02cef81780b7050027c13a09a0488213c41a00cd06202c015a0a0048823c1090007f83c41c80b704fe7024005e00fc440900084001c20d006683241820b4058028012208402400434a100072030417c0b00500213401680b0054827c123d80dc06803341600a00488230109a00cd06482c01400910470213380fe05f00ff7038419e09f04882134a0e105f027c122084d88054ba45a9ba05a7d380cc02669c06401232f02d806dac019c04ecc0640130091a00b405802a413e09104268032017c0b405802bc13e0910424001fe0e406f034019e0bed005f02d81600a004f825c122084f1070833c16809104201c409dc20d006482c015a099048823c109a507203041620af,0x14b2143213a5132512c212861280122a11e0116210fe108e1051102c0fef0fb20f690f510ede0e880e490e240dff0d7f0d0c0ce70c9d0c030bba0b710ae70a350983091d08d40870081a07aa072d06e306b4068f05ea0586053d04cd046a043b03f203a8039003780360033b031602f102cc029d024701d70180011000ad003d0000) else (0x2aa04001c00ce06082f81780b805802bc15a0a104882100e205402080d804001fc460e00670284122084038810406c02c014eb106702b810006e03081780a004f018008003f97cb5010007003381820be05e02e016e0b0050824410808003880c00580298003f41d80e507003301780b504e77030416e0b005782b411c084,0x3f202f0026301c900d400630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1478 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3958 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000001000040025101a0020002001000020000001000020040000180000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3959 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3959 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3959 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3959 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3959 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3959 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3959 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3959 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3959 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3959 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3959 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3959 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3959 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3959 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3959 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3959 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3959 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3959 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3959 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3959 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3959 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3959 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3959 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 6, refAt (1472+i.val)<3959 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1478) : refAt i<3959 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3959, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1478) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3959, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1478
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f502d440c9616ea0325854580c9616620325840e80c9610de0325829680c96070e0325806b80c960b4e032582c680c960b52032581fa80c960a7a032581fc80c960a4e0325818f80c960ebe0325855a80c96151e0325817880c96153e032581a580c960b0e0325859980c9609a20325852280c960b420b1a818fc2dd4063f05a9018fc0fd4063f08d1018fc2a2c063f0479018fc21bc063f03a5018fc162c063f03a7018fc1344063f0819018fc1e14063f09ff018fc1b64063f0b33018fc0d84063f0b5d005140bc6151602f1806b80bc60b4e02f182d480bc6166202f1840e80bc6070e02f1855a80bc6147e01f0806bc2dd401af0b31006bc207401af0a23006bc2cbc01af0587006bc07c401af0069006bc035c05e306d90178c148c05e306cb0178c1d0405e3040b027d407c616ea01f18360807c60d6201f183a8807c60eaa04fa8051c12ac014702e30051c2914014701f10051c18140147046702fb4005e030a0017846d8005e08f20017823a8005e08ee001781438005e051a001781418005e04f6001781ad8005e06b20017800b8028e014606188175c16c4044705ad00c2c0fdc030b0b1d00c2c0fd4030b0a9500c2c16a40b4d001785ba8005e002e018583fa806161516018584378061603620185803c806160efe018580c28088e07220223809b8088e025a022383bd8088e16da022381ee8088e0afe022381ec8088e0b22022384fd8088e07be022382e28088e0b0e022382d48088e0a7a022384338088e0b4e022381fc8088e0b4a022381fd8088e0b3e0223847d8088e16360223857a8088e1506022385078088e10ba022380818088e0d720223853d81ad2030b0b7500c2c1fd4030b0a8b00c2c01e4030b00e900c2c15fc030b03d900c2c1644030b09fb00c2c161c030b05a900c2c219c030b01850111c25ec044707590111c01ac044708110111c0d540447085d0111c1afc044703e30111c283c044703510111c088c05d70b730175c0c940d0d018585ba8061613f60185829e8061607f2018581fd806160b22018582d4806160afe018582c38061607ba018582e2806160fea018585458061610de018581b08061600a60185802780616141e0185811180616150601858178806160ab6018583078061607c6018581aa806160dea01858261806160d8601858175806160b860185803581cda01d30b750074c1fd401d30a8b0074c26ec01d300e900c2c2e1c030b03f500c2c16a4030b05a700c2c288c030b058700c2c26d4030b06d900c2c1e0c0da5001783fa8005e1516001784378005e03620017803c8005e07ce001782ca8005e07ca001781db8005e07b6001782e28005e0a7a0017858e8005e1376001780968005e07ea001782d68005e0b52001782cb8005e002e01858507806160446018585418061605e2018581f680616030a09f88178c2a2c05e301b30178c0d5405e306850178c156c05e303950178c0d840eb501b385ba806ce0d8601b383bc806ce00d601b381c9806ce0da601b381ae819fa030b0b7500c2c21bc030b02ef00c2c14f4030b03f500c2c16a4030b05a700c2c288c030b058700c2c149c030b007900c2c2b44030b038900c2c06cc030b076700c2c02a4030b01850178c1b0c05e307590178c01ac05e300530178c1cdc14d5018585ba806160242018581aa8061616e601858342806160ab60185846580616072a018581b0806160876018584bd80616030a06dc800bc2dd4002f053d000bc0fd4002f05a9000bc169c002f05a5000bc167c002f0b1b000bc288c002f0587000bc04b4002f004f000bc2774002f0759000bc01ac002f00170178c1ec414cd01b3829e806ce07ea01b382d4806ce063201b3830f806ce111e01b38195806ce119601b38507806ce003a01b3802781d62036301b500d8c06b4036301b300d8c06c405e303b70178c0fb405e303e90178c0fac05e30b6d0178c0c7c05e302f105234028e16f200a382828028e050e00a380f58028e051a00a3813d8028e06b600a384378028e16fa00a3803e8028e171200a385118028e152a00a385b38028e11be00a382c38028e163a00a385c58028e151600a383fa8028e0efe00a380518125e036a049780d68125e0366049780d88125e07da049781f48125e07d6049785b68125e063e049781788291a01470b750051c16940147059f0051c2c6c01470a950051c2c7401470a230051c161c014701eb0051c237c01470b670051c01f4014705050051c0a1c0147028d0051c0a0c0147027b0051c0a2c0147035b0051c2e14014700a3024bc1654092f03db024bc26ec092f012d024bc078c092f006b024bc1eb4092f07b105334028e16ea00a382d28028e0b3e00a3858d8028e144600a382c38028e03d600a3846f8028e152a00a3803e8028e0a0a00a381438028e051a00a381418028e04f600a381458028e06b600a384378028e01460497809b8125e09f2049780748125e03c6049781748125e039e049784fd8125e00d6049784088125e148a049783038125e10ce049784fb8125e10ba049781f18125e15a20497824b822de06aa08b78507822de15ea08b7826f82dca01470b750051c2c740147007d0051c028c116f0b11045bc26ec116f012d045bc26d403c500a385ba8028e00fa00a3829e8028e11a200a384338028e07f200a382e28028e07f600a382938028e020a00a380f18028e072200a3847d8028e121a00a385b68028e15ea00a383b28028e150600a3804a8028e141e00a384a88028e10ba00a380598028e020600a38051822de0d6a08b7807a8299a03c70b7500f1c1d1403c706d900f1c1b4c03c70a0f00f1c0d8403c7035d00f1c010403c7022300f1c156c03c7058500f1c1a2403c7060f00f1c078c116d010585ba8041610ce010580828258e00d60963835a8258e12c609b685c6c04b416fd077f854581dfe1626077f81da81dfe076e077f83bf82e360b520b8d84dd82e36025a0b8d80da82e36170e03f485c5c2de41717028705c5c0a341717028305c5c09ec1717028b05c5c0d6c1715) (ReplayFast.packedGroup 3 0x133817182d9a026303810098c1644026300f50098c03cc026303df0098c2c54026302d903224049e13f60127829e8049e07f2012782938049e07f6012782c88049e0b52012781ee8049e0b8a012784de8049e0b32012781c88049e0262012780998049e024e016580928059611f60165850b805960d1a01658535805960b86016585a680596168e016581ca80596063601658507805960ece016581ef8059602ca018780528061e0e3e018780c381b6a050701850141c0e1c050709bb0141c219c13f50271813880a0e06b60283843780a0e08ee0283823a80a0e0c2e0283814580a0e05060287814680a1e050e0359859980d6601460359855882a42065704e70195c288c065709d90195c169c0657))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18785458061e05da0187813d8061e15b6018782908061e142e018783b18061e0952063a80b2c0dac02cb0b2f00b2c020402cb086f00b2c04cc02cb038b00b2c152c02cb02d700b2c2d2c0a91013385ba804ce11b60133858c804ce165e013382d2804ce0b3e0133858d804ce1446013382c3804ce10de013384f2804ce00d20133850e804ce13d2) (ReplayFast.packedGroup 0 0x18781ad8061e10de))))
def a0 : List (Nat × Nat) := [(11,0x1c00ce06082d415c0a1038810406c01f), (81,0x7883941780ba05a82c015c0ad), (107,0x188819c09003881b80c205e02780c005e020), (116,0x362838019c0ae04001c40dc06102780c004001f), (130,0x6b109782000c2054028008003e00e), (147,0x10007f83c41d40de067030417c09f04001d80de058027010406e02f), (152,0x10007a03c419c0b8030816409c019), (153,0x31103a01ca0c105a82c013809804801b80a003701800bc04000e), (178,0x69c31103941820b5058027013009003881b80a004101b80bc04000e), (194,0x6c4), (195,0xff06b83041740a104f821008202e), (216,0x4001e20e006082f81700b504081c4082036), (217,0x17c0b805b82c810007f037017806002f010007c03400e), (241,0xcbc55409702f81780b805b82d410806e01800bc05200e), (248,0x2aa044019c06e02f014009e030017808002200e), (273,0x6ec), (312,0x7f83801bc0b705a82b815a0a104f8240108041), (321,0xce030817c0a801f), (373,0x714), (376,0x55406702b812008003881b80c205e02780c0040011), (399,0x65f0d204001820bc05b82d41600ae04f824010006e030814009e030016008002000e), (402,0x40019c0c105e02d41600ae04f824010007103701840bc04f01b00c0058020), (405,0x2bf83800be04f), (1478,0x1ac4aa808003881840a805002780bc04001f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef810f803be068600ef850f803be055a00ef8315803be090600ef8572803be0c4600ef82478142a006f0223001bc0d6c006f03f9001bc14f4006f03f5001bc16a4006f05a7001bc1694006f059f001bc2c6c006f0477001bc11d4006f0369001bc2d54006f0a01001bc2d64006f0a59001bc2924006f08df001bc2bbc006f0033001bc165c006f02ad001bc287c006f0ae5001bc0d0c016d00338019800de006e0a20805bc2bbc016f0a63005bc145c016f0269005bc18ac016f0a57005bc114c016f0465005bc1ca4016f04a50348400e60446003981fc800e60a7a003981fa800e60b52003982d3800e6165e0039801c802de140200b785ab802de0b4600b782ce802de163200b782b3802de110a00b7846f802de0b2e00b7853b814c200730223001cc0fe40073053d001cc0fd4007305a9001cc169c00730b2f001cc16940073059f001cc2c6c00730279001cc1dd400730039005bc237c016f053102cb402ce073a00b38265802ce09b600b38435802ce0e0e00b38381802ce16b2056e8040c141c010304ed0460401f6030a007d85ba801f601e6007d8077801f601ea007d820f801f60996007d82cc801f608f2007d8437801f6070e007d81c1801f60102007d83b2801f60796007d8293801f607f2007d829e801f6102e007d82d7801f607ea007d807b801f60872007d84a0801f60b52007d81f7801f6053e007d8172801f60b4e007d85aa801f61202007d82c4801f60672007d8270801f60c4a007d8251801f60632007d8520801f607be007d805b801f603d6007d8189801f605ba007d8569801f6075a007d8196801f60652007d8264801f600fa00b38507802ce07e200b38302802ce025200b3835d802ce075e00b380cb802ce014200b280f5c21bc03d7036700f5c084403d7021f00f5c2a2c03d7012d006b402de16ea00b783b2802de0a4e00b781fc802de0a7a00b781fa802de0b5200b782d3802de144600b782c3802de10de00b781c8802de159e00b78568802de151600b781f8802de0a76074c8040c03bc010304cb0040c10440103086f0040c029401030081005bc0ccc016f033f005bc1624016f0b55005bc16a4016f03f5005bc14f4016f0821005bc0fe4016f00f7005bc1d9c0a4d00a5826580296047a00a5824980296074205888040c0e0c010303810040c132c010305990040c21bc010300810052c24040205008185ba8020601e60081807780206083a008181c0802060996008182cc8020608f2008182088020610de008181c380206036a0081816c802060c8a008184f7802060a8a0081824c802060742008182c480206010200a581b380296061a00a5810880296043e00a5852080296151600a5805b80296166200a580968029601ae00a582d3802960b5200a581fa80296147e00a582c980296103200a5836080296063a03aa8040c132c010303810040c21bc010304110040c03bc010300f30040c06d4010302d90040c1914010304990040c0e84010305890040c1284010305450040c27bc010304790040c0204014b02ab0052c2bbc014b01eb0052c0a3c014b0b250052c09bc014b026b0052c15ec014b07a9034a40206070200818437802060822008180778020601e6008180da8020605b200818322802060942008184f7802060996008182cc8020608f2008180408029605fe00a5852080296014a00b680dac2c54036b03cd00dac0fd4036b00f7041040206030a00818265802060b320081823c8020610de008181c38020613de008180da802060752008183b380206079a0081804080a1e0a4e028781fc80a1e0a7a028782d780a1e07ea028785a480a1e0b520287814f80a1e0b4e0287818980a1e14820287851180a1e07220287856780a1e1622028782c380bc2036b04cb00dac1664036b047900dac21bc036b00f700dac03ec036b082100dac0fd4036b05a900dac2c54036b0b4f00dac169c036b029f00dac288c036b0b2f00dac0c4c036b0a4100dac161c036b008100dac0e44036b0acf00dac0bc4162100a585ba8029606f600a5843780296070200a581c180296020600a5807780296083e00a5820880296070e00a5817d802960a8a00a580da8029601ee00a5807d80296104200a581fa802960b5200a585a7802960b4e00a5817480296144600a5859780296014a028785b380a1e0b0e0287804080a1e01660287805a81cf2036b018500dac1d9c036b052700dac0fe4036b05af00dac2d24036b032105734040e062e010383228040e05f604e08052c0e0c014b00f30052c03bc014b041d0052c0e04014b0b2f0052c03b4014b00810052c06d4014b05a50052c167c014b0b1b0052c2a54014b0a230052c21bc014b00b70052c217c014b06c10052c0624014b00a50081c040c050f03170143c1914050f02fb027040296030a00a585ba80296152a00a5807b80296014a0287807d80a1e01520287840b80a1e1042028785b380a1e07f2028781fa80a1e0a4e028782d480a1e162a028785a780a1e141e0287816c80a1e05d20287814f80a1e13de028782a280a1e0626028785a680a1e0726028781c880a1e0d7a0a9e8081c06140207086f0081c1d9c020703cd0081c149c020702d90081c0fe4020705450081c2b04020705af0081c0c740207012901f9402de01de00b784fd802de026200b78410802de062e00b7807b80f82013f035b004fc21bc013f052d004fc1694013f059f004fc2c6c013f0b5f004fc2884013f0a67004fc15b4013f0509004fc2cbc013f0589004fc0204013f0a9d01cf4024610de0091816d802460a8a0091853a80246063a0091818d80246117e0ac48011c2dd40047036b0011c288c004705870011c212c004701030011c008c012300b70048c1ae4012306b50048c1b04012306b10048c1074012304290048c288401230091004fc027c0165027b8511809ee0b0e027b854a809ee141e027b81de809ee0b52027b85bf80fd203db035b00f6c21bc03db02e100f6c07b404f70505013dc0c6404f70b83013dc19ec04f702a5013dc12c40625) (ReplayFast.packedGroup 3 0xe385aa8038e09fa00e383b28038e0a4e00e381fc8038e050e00e382d18038e0b3a00e3858c8038e10de00e381ce8038e10d600e384008038e130e00e382dc8038e07be00e383d58038e0f4600e384d38038e01c600e780738065e0e8e019781cc8065e066e0197843f8065e07de019780cb82ada050f04db0143c2d5c0b110279810f809e60b360279843581eda01ef00b3007bc0c2c0b3100f58577803d6069e00f58341803d615ca00f5857c803d6165200f5857d803d615ae00f584e3803d60d2200f5822b803d608f605e68079c145c01e70aef0079c0d3c01e706830079c2b9401e706230079c18ac01e704830079c123c0a1500ef828b803be15de00ef81a7803be13d600ef82c4803be0b36))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5870073c2cbc01cf0a8b0073c140401cf0b190073c1d9401cf05270073c0fe401cf053d0073c0d9c01cf059b0073c1f1c01cf086f0073c15dc01cf09bd0073c21ac01cf095b0073c1e3401cf0a770073c1ed401cf03f10073c1dec01cf05970073c298401cf03df0073c201c01cf07a304a34038e044600e380c28038e16ea00e3828b8038e16be) (ReplayFast.packedGroup 0 0x73c088c01cf01850073c288c01cf))))
def a1 : List (Nat × Nat) := [(17,0x62204001840bc05002080ec06e030010007c02200e), (25,0x6220308104068021), (27,0x1c081e20c105a82c0108021), (28,0x70208003401820b40588240108021), (62,0x2d413e08003081780ba0590280104040019), (64,0x8003ec1c20dc0680304168084), (72,0x65f0b004001fe0f9072036017c0bc05c02d015206f03081780a8020), (79,0x6220a0028413e0800388104038018), (82,0x3e41720b5), (89,0xc441a507882c4108021), (91,0x8003841a00c1050027c1380980488234112084), (113,0x1978c441b30d283e01c20d006002b813e07f03c00c0040011), (115,0x6222e803e01e00b405882b8120078), (119,0x6c81c20b4050027c122084), (121,0x10007083401680b0050027c122084), (122,0x6f03401680b0050027c122084), (123,0xc4410107882c4108021), (129,0x2000fd07c83c41b80d805e02e016a071), (218,0x3f019006102e81580a8048), (245,0x6220670304162071030817809e020), (246,0x10007e83b81ca0e006082f01700b20580284122084), (316,0x3110304162091), (317,0xc440ce05d02000dc06102800e804001f), (323,0x1978180035)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x585ba800161446000582c38001616be000580028002e0b06000b80048002e0022000b80058019e0696006785008019e0742006784698019e0ade006781ad8019e00f6006781a78019e152a006780538019e0b36006781cd8019e137a006784358019e10020067848e8019e1352006784d98019e00ce028d83f880a360fda028d80a680a3602b6028d80b180a360342028d84c280a361516028d83d980a3612ce028d84ba821da014f0b750053c2804014f04dd0053c0dbc014f03a10053c15bc014f0b5f0053c0a2c014f050b0053c17f4014f05810053c079c014f0a6f0053c0a34014f03db0053c0f4c014f07090053c0fac014f01210053c029c05bb029f016ec0e6405bb0309016ec2d9405bb0331016ec0bf405bb0129016ec281405bb017d016ec1aec05bb01a5016ec067405bb06dd016ec1b2c05bb0383016ec0ddc0ca1029f811180a7e16ea029f82cb80a7e0a4e029f81fd80a7e06de029f850080a7e0742029f82c080a7e0ade029f82fe80a7e1446029f82c380a7e16be029f855480a7e0c36029f855180a7e0c12029f82a480a7e0452029f81f480a7e1296029f84ac80a7e0226029f831e80a7e15b6029f829080a7e1516029f848680a7e0e8a029f80ad80552051b0a010146c0e84051b056f0146c17f4051b03430146c1c4c051b0229030d40a2e1402028b81d080a2e073e028b82b780a2e092a028b811280a2e0926028b81db80a2e0686060c802fc237c00bf0a23002fc161c00bf0005002fc13ec00bf0b5f002fc160c00bf0009002fc0d2c00bf0a01002fc0e8400bf056f002fc01ec00bf034f002fc017c0517028b0146c0a34053f04d9014fc1254053f0493014fc0efc053f0343030640a3608a6028d850080a360742028d82b780a3616be028d828580a360bfa028d80f380a3614de028d814680a7e0686029f838980a7e1552029f830d80a7e1546029f81148180a051b01850146c2dd4051b0a010146c15bc051b0a230146c161c051b0b5f0146c0f6c051b05950146c248c051b03d30146c0efc051b036b0146c096c051b071b0146c1824051b06210146c2b6c051b03990146c2d94051b03310146c22c4051b0a8b0146c04ac051b0a050146c232c051b074f009a40a2e11be028b851180a2e0b0e028b85af80a2e000a028b82c180a2e08a6028b850080a2e0742028b82b780a2e00f6028b82cd80a2e0736028b826580a2e10d6028b848e80a2e1352028b84d980a2e0ac2028b803380a2e0fe2028b83f680a2e03ce028b80a680a2e02b6028b84c280a2e1516028b83d980a2e15b6028b85b581c6a00bf0b75002fc0d2c00bf0a01002fc0e8400bf056f002fc0d8c00bf028b002fc166c00bf039b002fc0e7400bf04cb002fc26f400bf086b002fc247400bf09a9002fc26cc00bf005f0146c019c051b0b010146c2b1c051b07f10146c2a2c051b06d90146c056c051b014d0146c0e64051b0a610146c06a4051b07050146c0efc051b025d01f540a2e16ea028b822980a2e1402028b82b780a2e16be028b810880a2e060e028b817c80a2e0616028b818680a2e0436028b854580a2e147a028b82a480a2e0cb6028b802080a2e0516028d85aa80a3609b2028d82d580a36077e028d81de80a360a2e028d809680a360a26028d83a480a36017e058e8145c2dd405170a010145c15bc0517050b0145c29dc051701970145c079c051703db0145c1654051709230145c0f4c051703bf0145c04b40517053d0145c0dac0517025b0145c1d24051703f50145c182c051706210145c0dcc051700bf0145c2c54051706030145c22c4051702b5034940886030a022181a78088600ee02218511808860b0e022182808088600d2022180038088616b2022182b7808860436022182a48088606b602218186808860616022181808088605f2022181b18088600de022185af8088606ae0221821280886004a02218211808860062022182108088611be0221837880886147a02218000808860b0a0221827d8088608a602218028808860b9202218333808860daa022181bb80886024602218090808860442028b80cb80a2e07b6028b82ca80a2e07a6028b81f580a2e01a2028b832880a2e119608aa8110c2d54044304d90110c16ac044303c30110c0efc044302c303284001e1446000782c38001e0e7e000783588001e000e0a20809bc2dd4026f086f009bc0e84026f039f009bc288c026f0587009bc0514026f01370110c04940443092b0110c04d4044300830110c02e4044307230110c15cc044305a30110c16741631013585ba804d612f601358369804d600a201358022813ea024b0b750092c21bc024b01370092c0514024b056f0092c23e4024b00b904ee402d616ea00b58437802d6144600b582c3802d600d200b5805a8049601da012584fe80496127a0125809a81d1201db0b750076c02d401db00690076c21bc01db0a090076c00fc01db013503694039e16ea00e781758039e0eca00e782938039e07f200e7829e8039e07ea00e782d48039e16aa00e785ab8039e0b4600e782ce8039e01ce00ed8511803b60b0e00ed8597803b6151600ed8280803b6074200ed81b3803b616be00ed810b803b6043600ed8110803b6075e00ed81d6803b60a8e00ed82cc803b6061a00ed801c803b6051600ed81f4803b601da0125853c8049600d201258476804960ed2012580968049602560125809280a3607be028d81f880a361212028d828780a360bf20b088145c2d7c051707650145c149c051703f90145c14f4051703f50145c16a405170b550145c2d5c051705a30145c1674051700e70145c0884051702170145c0ebc0517021b0145c0eb4051705470145c16640517030d0145c00e4051702f90145c2a2c05170b190145c0e8405170b2f0145c0d9c05170a230145c161c051705070145c065c051708df0145c0a2c051b03f10146c17e411dd028b80c280a2e16ea028b82a380a2e0b32028b828080a2e0256028b83d080a2e0f7a028b803580a2e0eba028b83a280a2e0f26092a80cbc29dc0a61) (ReplayFast.packedGroup 3 0x84d0053c0f4c014f03eb0053c0dd4014f08ab0053c15f40cdd006785ba8019e030a006782cd8019e0ee2006782e28019e0f8e006783c48019e105a006780a68019e0296006784b98019e02460067808c8019e109a00678085829aa001702230005c06140017059b0005c1dc4001705c50005c26f4001703ed0005c2004001707c70005c21ac001705970005c1e24001705950005c132c001705a30005c1674001709eb0005c0e8400170a230005c161c00170b2f0005c2d640017078d0005c15bc0017091d0005c2c040017077d0005c0f6c001709750005c2a2c0017087b0005c26ac001700dd0005c1b2c001706d10005c21a400170a6b0005c0314001700c10005c13ec001700d1040b40016030a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc181f6803060b2e00c183c48030613d600c181d08030614d600c182e080306098200c18262803060d3200c1842980306014e00c184c88030602a200c1826680306049e00c1806380306021200c1834880306079200c181f48030608c200c1826980306106e00c1816080306146a06548053c1654014f053d0053c0fd4014f00d50053c0484014f) (ReplayFast.packedGroup 1 0xc18111803060b3600c1841180306073a00c181ad803060ad600c184de803060f8e00c182a780306069e00c182ca803060a7a00c181fa803060b5200c183b8803060b8a))))
def a2 : List (Nat × Nat) := [(2,0x31102c013e098038818008003b016808402200d), (3,0x6220880140068030016808002200e), (5,0x31103c01c00b10480180068021), (47,0x188814009803881800a004001d00b403c016008803801a008), (51,0x70334e05f82e00f007203801a009f04882000fe06402800c005a028), (83,0x6941d80e407003581a00cf065027c12207103681800a202d), (90,0x1978c441b308883000e203001780a404000e), (96,0xb805002580f007783a01c80e006f034019e0c0054827c12208e04401a80c806002a014406002f01680a004201e), (115,0x31106cc1f00c105882b8120078), (118,0x11106001c406e03001780a404000e), (146,0x6001c40a203b01780b404000e), (154,0x55409701c40dc03701800bc05a00e), (155,0xc441b306001c40a203001780b404000e), (203,0x8003841a00c105a02c413e084), (272,0x6220d984bc1e20b1038814007403401780b403a011), (325,0x3c416a0b00500180080036), (335,0xc4410007e03801680b0050027c13a09a03881b00c005002000ec06000e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48f0060c17ac114100a785ba8029e06fa00a782cd8029e0ee200a782e28029e13d600a784de8029e099600a781ce8029e0f8e00a785118029e0b0e00a785af8029e009e00a780288029e125600a782c18029e09f600a780e28029e039200a784ea8029e0ac200a7851a8029e106a0b148044c2dd40113059d0044c166c011309eb0044c0e840113086b0044c26f4011307c70044c0d9c01130a230044c161c011302790044c2c0401130b2f0044c1e3401130a8b0044c26cc01130a610044c2474011305010044c1dec011309830044c216c011300890053c056c014f09850053c04d4014f06d90053c03ac014f004f048b4022616ea008982cd80226137a008983e38022613d6008981d080226123a0089843580226160200898545802260ef600898511802260b0e0089813c80226165e0089828080226136600898530802260a2e008984008022606ce0089854a802260e32008980448029e06fa00a784d68029e130a00a7814e8029e01ba00a780c88029e169e00a781e88029e10e208768044c088c011301850044c2dd40113059b0044c21ac01130b010044c26f4011307c70044c2a2c0113077b0044c260c01130a230044c161c011302790044c2cbc011305010044c2004011305b90044c1dc4011305c50044c27ac011304cb0044c0d9c01130a950044c2d7c0113070b0044c1f8c011300e70044c0224014f08070053c03ac014f053d0053c1644014f03e10053c0fe4014f05a90053c0484014f07d30053c0544014f01910053c0424014f087f0053c29ac014f038d0053c014c014f01790053c2844014f05d70053c10f41041008983e3802260f22008983b3820c200cf07c10033c256c0add000b81118002e0b36000b82658002e0b46000b82ce8002e1632000b83b88002e0b8a000b84008002e10d6000b84f58002e137a000b81ce8002e0f8e000b81b38002e16be000b82cb8002e0b2a000b81f68002e0f12000b829e8002e07ea000b80058019e04f2006783868019e0ade006783c58019e0a9e006785458019e0ed60067846c8019e1306006782a48019e10b60067810a8019e0402006780e08019e03f2006780338022610f6008984fd8022610460089828d80226014e0089804480306105e00c180a680306029600c1809180306023200c184268030602160a6a8044c088c011301850044c2dd40113059b0044c26f4011307c70044c153c011307710044c1714011303ed0044c20040113086b0044c165c011307890044c1654011309eb0044c0e7c0113039b0044c288c011305870044c2a540113015b0044c057c011301a10044c0304011309db0044c213c011306bd0044c248c01130089006ac022c01ab06e3006ac01740dad00c182cd80306104600c182a480306069e00c1843580306073a00c181ad8030616be00c182b580306147a00c1806080356097a00d5842980356052a00d5856280356098200d5806a80a360392028d841f80a361592028d82be80a3608c2028d833780a3611520690806ac28d401ab09c7006ac1a4401ab0461006ac178c01ab0729006ac11fc0ca900c1811180306069600c185af8030606b600c1851e8030602b200c180af803060b3600c184de803060f8e00c182a7803060ade00c182ca803060a7a00c181fa803060b5200c182cb8030613d600c181d0803060ee200c182e280306100200c1843580306099600c1854a803060d3200c182628030608d200c182e0803060ffa00c185648030600a600c184c8803060cc200c180ef803060daa00c181228030604a200c1845380306112a00c18054803060d5200c1839380faa014f05490053c166c014f09bd0053c1f1c014f054f0053c2004014f086b0053c0e74014f035b0053c2a54014f0b5f0053c0df4014f056b0053c28f4014f00c10053c029c01ab0699006ac11a401ab0ac9006ac198401ab01df006ac225401ab03d3006ac28d401ab066b049d4029e044600a780c28029e02b200a780af8029e06fa00a782cd8029e137a00a783e38029e0a9e00a782b78029e069e00a782ca8029e0a7a00a781fa8029e0b5200a783b88029e0b8a00a781f68029e0b2e00a783c48029e073a00a781ad8029e06e600a7825e8029e10a600a7814a8029e01aa00a782de8029e158a00a782d78029e109a00a782608029e02da00a780638029e014e028d82ea80a361322028d8023824ca018302230060c0df401830a3d0060c16540183053d0060c0fd40183059b0060c1dc4018305c50060c26f4018303ed0060c1f1c018305970060c1e240183039d0060c0304051b05c10146c1304051b04c50146c1a64051b08530146c0354051b00a70146c2134051b00c700a8403560b3600d581ce8035610a600d581be803560f8e00d581bc80356127600d5851a80356138e00d58149803560caa00d583488035608fe07288060c0df4018305950060c14f4018303f50060c1f1c0183059b0060c0e34018301190060c2b14018301510060c12f4018300c70060c0f240183057104264019e0446006780c28019e16ea006782cd8019e10d6006783b88019e0b8a006784de8019e07da006784008019e0f8e006782cb8019e0f12006782a78019e1306006782a48019e0f16006782ca8019e0a7a006781fa8019e13d6006781cf8019e073a006781ad8019e1446006782c38019e0fa6006784048019e0172006780ad8019e0322006782b58019e00ce00c180608035612ea00d583f980356109e00d5835e80356084a00d5849580356011206e28060c2dd4018302230060c166c0183086b0060c2004018305970060c26f4018303ed0060c16540183053d0060c0fd4018307c70060c153c018307710060c1714018307890060c260c018308090060c288c018305870060c1f4c0183015b0060c0644018300670060c02e40183006f0060c152401830a8b0060c1e2c018309eb0060c0d6c01830a950060c2d7c018308230060c146c01830a3d0060c030401ab038d006ac046401ab0ac5006ac054401ab04bd006ac031c01ab03c9006ac15c41099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa785118029e0b0e00a7854a8029e16be00a782c88029e13f600a782d48029e0a7a00a781fc8029e0fa600a78053803060dae00c181ff803060b0a00c1827d8030608a600c1820280306010e00c1848b80306126200c181da80306014200c1850980306132200c18325803060d4e00c181ca80306071e00c183fe80306090e00c1844f80306138e00c1844c814e2010f0b750043c114c010f09fb0043c14f4010f03f90043c0564010f015f0043c056c010f056f0043c166c010f09eb0043c0e84010f039f0043c1dc4010f05c50043c1f1c010f035b0043c218c010f00870060c1c840183024f0060c0944018306e30060c29ac018306910060c10940183038d0060c077c018305b70060c07340183) (ReplayFast.packedGroup 2 0xa785ba8029e0b3600a781ce8029e10d600a784008029e136600a784138029e0f8e00a784de8029e14c200a784c18029e0a9200a781ad8029e06fa00a782b58029e02ba00a780ac8029e02be00a780ad8029e151600a7828b8029e100a00a781a78029e0ade00a7846c8029e13d6))))
def a3 : List (Nat × Nat) := [(5,0x18881e00e00588180068021), (51,0xb4c1a507202c40c2021), (67,0x16982e20f006f034019c0c005f827c12208e046821c10006402700dc06002f01500a004e021), (68,0x1888bf00f00708304162021), (83,0xc445a60b883c01c20ce06002b815809f04882380c005102700c005a021)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9851e802e6074200b98511802e60b0e00b9810f802e6165e00b98108802e6151600b98280802e6043600b982a4802e6042e00b985b3802e6060200b981b3802e60b2a00b983be802e607b600b9829e802e6025a00b981fa802e60b5200b985aa802e60a1600b9804a802e600d200b98037802e6044200b98487802e60de200b981b7802e6009e00b9841d802e6079200b981a3802e6000200b982c0802e6024600b98090802e60b0a00b9827d802e603b200b981e9802e607d600b98229802e6155e00b98333802e60b9200b9815b802e606ee00b9845581942012b0b75004ac1d14012b013504914024e16ea009380c28024e01ba009380c88024e0e9e009383688024e0d7a0093821a8205a005b02230016c0614005b0b750016c002c005b0b5f0016c02cc005b05990016c0c34005b02f90016c0c1c005b00f70016c0d9c005b035b0016c288c005b05870016c15bc005b05890016c2d64005b00330016c0e7c005b03a10016c0864005b021d0016c084c005b04510016c2d9c005b05490016c2a2c005b05c50016c009c005b08df0016c2bbc005b0a3d0016c029c005b03db0016c165c005b05950016c14ec005b012d0016c14f4005b03f50016c16a4005b0b550016c0304005b0b510016c168c005b006f0016c02e4005b01910016c25d4005b03ed0016c153c005b059d0016c1aec005b06bd0016c2c64005b03930016c00b401270a210049c16d4012704250049c108c012706e30049c0db401270093004ac0254018f09230063c0edc018f03e90063c013c018f017d0063c1d0c018f01d90063c18e4018f070f0063c1b54018f03eb0063c0c54018f011d0427400b6030a002d85ba800b60322002d805c800b600da002d8096800b60b2a002d81cf800b60ade002d820c800b6082e002d8371800b6122a002d8491800b60a7e002d801f800b6102e002d8379800b60286074e8013c00b4004f002705104029e074200a785778029e0a2e00a783118029e0c5600a780448029e0c9a00a782418029e014e00c782f38031e056200c7846381ca2014f05170053c188c014f0aef0053c114c014f04570053c2bac014f06910053c093c014f048b052b402260a2e0089857780226091e0089803380226039200898456802260a56008985648022603be0089826c80226113e06908033c0d2c00cf09c70033c191c00cf06910033c1aac00cf04530033c12940e51000b85ba8002e06ce000b81ad8002e1446000b82c38002e152a000b85af8002e0b36000b83e38002e073a000b82658002e0ee2000b84de8002e10d6000b84008002e0b46000b82e28002e0b3a000b858c8002e00ce000b800580226011200a782b78029e16b200a783c08029e0ed600a783868029e136600a785308029e151600a784138029e130600a782a48029e10b600a784c58029e042a00a781008029e038200a780fc8029e03fe00a780438029e014e00c7843d8031e018e014b81be8052e0546014b81548052e13b6014b847181f32018f0b750063c1524018f07c70063c166c018f09bd0063c26cc018f0a610063c145c018f086b0063c0e74018f035b0063c288c018f05870063c2d7c018f056b0063c26c4018f034b0063c031c0297084100a5c0724029701cd00a5c15f402970ac900a5c160c0297056100a5c16dc0297005100a5c075c0297042500a5c10840297097b00a5c17240297063300a5c01bc0297037700a5c0b34029706d500a5c0e3c0cdd00c783e38031e0b3600c784de8031e136600c785308031e0a2e00c784028031e13d600c781d08031e099600c781ce8031e146a00c784e38031e0d4e00c782c08031e127e00c781288031e018e014b806a8052e029a014b81c78052e11ae014b816481c9a01ab00e5006ac0384161d00c782cd8031e137a00c784c782632014f07c70053c166c014f09bd0053c26cc014f0a610053c0e74014f00a70063c0534018f01510063c0df4018f00c7006ac15ac01ab03c7006ac210401ab0a35006ac263c131900a784fd8029e0a7a00a781fc8029e0a4e00a7828b8029e0b3600a784028029e13d600a781d08029e137a00a782658029e073a00a783e38029e071e00a780918029e024200a781e88029e0ece00a781518029e108200a783b78029e058600a7819a8029e0ad600a782be8029e0f3a00a7847a8029e0aae00a78122823da010f0b750043c166c010f086b0043c2004010f09b30043c209c010f07c70043c26f4010f0a610043c260c010f05490043c2a2c010f05170043c2014010f056f0043c2364010f07710043c1714010f09eb0043c132c010f039d0043c0e6c010f035b0043c288c010f05870043c2a54010f015b0043c057c010f01590043c0574010f01a10043c029c010f088d0043c16a4010f00c10043c21ec010f09fb0043c14f4010f03f90043c0354010f008700a5c014c0297005100a5c017402970a6b00a5c13ec029706e300a5c05bc029709d500a5c1064029706bd00a5c210c029705b500a5c27840297084100a5c28d41069008785ba8021e0342008780ad8021e0a92008782cd8021e1366008784f58021e073e008784008021e073a008781ad8021e1446008782c38021e152a008785af8021e0dae008781ff8021e0116008782c28021e0d7a008784f08021e010e056a806ac2dd401ab09fb006ac14f401ab03f9006ac288c01ab0587006ac1f1c01ab059b006ac27ac01ab056f006ac030401ab0549006ac26f401ab09b3006ac298401ab0517006ac201401ab034f006ac21ac01ab035b006ac2a5401ab0b5f006ac245c01ab0931006ac0ed401ab00a1006ac013c01ab0991006ac1a9c01ab01e5006ac1b5c01ab0123006ac1ff401ab0355006ac0ffc01ab03d1006ac12b401ab0a13006ac161401ab02a3006ac210401ab0181006ac198401ab08c902f64030613ba00c1809a827f2014f015b0053c166c014f086b0053c2004014f09b30053c209c014f0a8b0053c15bc014f09eb0053c1f1c014f0a230053c161c014f00a70060c21ec018309dd0060c04d41255) (ReplayFast.packedGroup 3 0xb98186802e606b600b9851e802e6005a00b9810f802e616b200b98500802e6074200b981cf802e611a600b982e2802e6144600b982c3802e6165e00b98108802e6151600b98280802e6043600b982a4802e6042e00b985b3802e601ee00b981b3802e6152a00b98211802e6006200b98210802e6017200c780cb8031e16aa00c7826c8031e092a00c781128031e092600c782d48031e0bf600c783058031e07ea00c780968031e04de00c784828031e10e200c780638050e0e8a0143809a80ec2018f012d0063c03ac018f0a230063c161c018f05010063c0d9c018f0a950063c01bc018f00dd0063c0884018f086d0063c013c018f083b0063c047410f100b981ab802e605f200b985af802e6061a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc780208031e0e9200c7832d8031e0da600c781b98031e017e00c780618031e00da00c783798031e022600c780738031e018e014381fa8050e0b520143858a8050e16aa014383498050e12260143815a8050e0b2a05ae8063c14f4018f05930063c1654018f05170063c0acc0c5500b985ba802e6001600b985af802e6016600b982cc802e605f2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc780c28031e06a600c785118031e0b0e00c785978031e151600c782808031e0a9200c781b38031e152a00c785af8031e01d600c783b08031e0b0600c7827d8031e08a6) (ReplayFast.packedGroup 0 0x31e16ea))))))
def a4 : List (Nat × Nat) := [(5,0x62207802c4068021), (19,0x62202080d004201f), (22,0x62206002c4068021), (51,0xde06c83301580a004f827011c08d), (67,0xc445a60b883c01c20ce06002b81580a604f824411c08803000c005a021), (68,0x3660e106e83641580a004f824411a084), (73,0x6ee09782000fe06e02f014009e00e), (74,0x2aa06cc25c0e003881b80c003001780b405200e), (83,0x36610007083401580a8050027c122084), (92,0xc440b104f80d004201d), (96,0x1978aa81b309701c40dc04101800bc05a00e), (99,0x6220d984001d00d006082c415c0a8050027c120071037018009e038016806402c008), (106,0xcc06401c40a204f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x580c28001600220005800780016069e00058511800160ade000581a18001616be0005846f800161402000582ca800160a7a000581fa800160b52000585aa800160742000582fe8001614de000581ed8001610be000581988001611a6000584ba8001616ca000581cc8001606b6000582c380016012600058034800160b320005817a8001600fe000585458001615b60005802f80016077e000582c080016000a00b985c082d9a00bf08df002fc2d7c00bf0a8b002fc2b6c00bf056f002fc0dbc00bf06ff002fc017c16cd007f85ba801fe0b2a007f8049801fe073e007f83aa801fe0db2007f8369801fe09f6007f8022801fe0806007f8491801fe0da2007f804b801fe033a06ba8034c21ac00d309ab0034c254c1515003181cc800c6000200318510800c6006a0031820a800c6082e003181a9800c6004a0031846f800c6069e003185ac800c61402003181d0800c611a6003182e2800c60ade00318005800c606b600318511800c60b0e003182cd800c60f8e00318432800c6111200318265800c610d6003184eb800c6123a003184d4800c60ac2003181af800c60b46003183f8800c610b60031803f800c60a2e003183d9800c6100a003183f7800c6068200318545800c6069a00318034800c6006200b980028017a00d30b750034c166c00d3086b0034c1fc400d304cb0034c0e7400d308650034c1f1c00d3034f0034c288c00d305870034c2a5400d30b5f0034c0df400d308070034c03ac00d307c90034c1fdc00d3053d0034c0f8400d303df0034c0b1400d303f90034c048400d306310034c1f4c00d302b10034c056c00d301910034c164c00d301510034c284400d301090034c05e40e49003182cd800c6130a0031803481bc2000300250000c237c0003034f0000c2d6400030a010000c0e84000308d30000c15bc0003000b0000c0d6c00030a230000c161c00030b5f0000c0d5c000304250000c108c000300310000c00040173059b005cc1f1c01730865005cc0e6c0173039d005cc132c0173086b005cc275c0173091d005cc26a401730561005cc168c017307f1005cc1fb401730b2b005cc22240173035f005cc07bc0173023f005cc216c01730679005cc099c0173068b005cc092c01730249005cc01fc01730517005cc1ecc01730713005cc201401730341005cc2a2c0173045b005cc076c01730ac9005cc11bc017308cf005cc1f24017307d9005cc056c1309007f8111801fe030a007f85ba801fe1112007f81af801fe0b36007f8435801fe0fe2007f8400801fe137a007f8432801fe0f8e007f81a7801fe152a007f8511801fe0b2e007f83be801fe07b6007f84ba801fe12ba007f842f801fe1066007f80d0821da000302230000c061400030b750000c237c00030a010000c0e84000308d30000c15bc0003034f0000c2d7c00030001003fc166400ff09bd003fc21ac00ff0801003fc275c00ff091d003fc26a400ff0953003fc2cac00ff094f003fc2a2c00ff0343003fc0cfc00ff0339003fc165c00ff03e9003fc0fac00ff0975003fc26ac00ff0989003fc06440ff50001846f800060ade000185af800060002007f8015801fe0612007f81a1801fe05ea007f851e80f6a00570a010015c0e840057056f0015c02cc005705fd0015c142c00570a6f0015c19dc005706090015c0f6c005702390015c11f4005707130015c09240b010001846f800061402000181d0800060ade000181a7800061446000182c38000616be0001842f8000601d60001801580006016600018000801fe0bfa007f8285801fe1552007f817b801fe1556007f833b801fe0c12007f82a4801fe16ce007f811c801fe08fa007f803f802e60b0200b9812e802e6048e00b98124802e616b600b9831e802e60e2600b98545802e6070a00b98290802e60b2a00b981db802e607d600b98096802e607da00b9809a802e6035200928015c0dec005708df0015c2804005703a10015c15bc00570a230015c161c00570b5f0015c0e64005703430015c0ce400570b650015c0cc4005702f50015c0c0c005705950015c28140057053d0015c0fd4005705a90015c2d54005705fd0015c142c0057002b005cc2a2c01730adb005cc2d6c017300b90063c1614018f06fd0063c075c018f05810063c094c09a900b985af802e6140200b981d0802e611be00b982b7802e60bfa00b985ad802e615b600b9831f802e6144600b982c3802e607fa00b981a2802e60b0600b983a9802e6041200b982a9802e60d1606788015c2dd40057034f0015c288c0057085f0015c03ac005705950015c04a4005700930015c0dec0057039f0015c161c00570b5f0015c01dc005706d90015c1b4c005709e30015c248c005700550015c1d2c005704fb0015c1d440de100018500800060742000182b78000616be00018059800060bfa0001828580006005a0001833b800060c120001811c8000608fa000182c08000604ba000181248000607d60001826a800061556000185b38000615b60001854580006025a0001803b800061402000181d0800060ade00018059800060bfa000185af800061552000182a48000601d6000181a78000614460001842f800060b0e000180158000600d200018037800060de200018000802e609f600b98028802e6024206d48059c2804016703a10059c1254016704930306400b60bfa05308015c2dd400570a010015c0e840057056f0015c288c005705870015c2d7c005701350015c1b640057028b0015c013c005705fd0015c14c412450025801580096004a0a208005c002c005b002d0059c087c01670b2f0059c02cc017308df005cc00ac017300250510402ce001600b38016802ce043e00b385ac802ce140200b38108802ce151600b3810b802ce16ce00b38597802ce043600b385af802ce016600b982cc802e6061a00b9817c802e6060e00b9807b802e606b600b9851e802e6017200c785108031e083200c7820b8031e082a00c7801a8031e01ce00c780968031a01cf05910073c0f6c01cf05a90073c2d54032d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5819f800160672000585b2800160662000582cb800160b2a000581f58001607d2000581fd800160a7a000581fa800160b52000585aa800160bfa000585378001607b6000584ba80016001e00058002801a600fe00698545801a600d20077835d801de0d7a007780bd801de02d208168034c0d3c00d30a230034c0f6c00d3085f0034c062400d301910034c01a400ef0599003bc1df400ef00770378401fe0732007f85af801fe15b6007f8008801fe0b32007f817a801fe0c7e007f85ad801fe06ba007f802f801fe0dfa007f8119801fe1592007f82388135200bf0b75002fc2c4c00bf07df002fc05ac00bf019303574004610d609528007c04a4001f012f0007c2ae4001f05990007c254c1515) (ReplayFast.packedGroup 2 0x160446000585ba80016030a000580008001614420005801a80016082a0005820b800160832000581a980016004a0005846f80016069e000585ac800161402000581d08001611a6000582e2800160ade000580058001606b6000585af80016073200058018800160686))))
def a5 : List (Nat × Nat) := [(0,0x62201a008403a011), (2,0x62208080d0042011), (5,0x31102c4068021), (7,0x3a11c5c1e20be04f81fc0de04f), (8,0xc441a507882f815e09f), (18,0x62201a008403e011), (21,0x100058028013e09c042018009c040), (22,0x8003841a00c105a02cc13e084), (47,0x197816c08003f81f40f206e02f00e004c016), (89,0x10005a82c0140040)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ae8034c088c00d301850034c2dd400d303e70034c171400d303a10034c27ac00d3059b0034c165c00d303fb0034c003c00d303c90034c0f4c00d305950034c14f400d303f50034c16a400d305990034c2d7c00d308cb0034c032400d3007f0034c2c4c00d300430034c01a4017306bb005cc27d40173017b005cc0efc0173025d01f5401fe09be0afc803bc088c00ef03e7003bc171400ef03a1003bc27ac00ef059b003bc165c00ef03fb003bc003c00ef0599003bc002c00ef0001003bc279c00ef035b003bc2a4c00ef02f7003bc2d7c00ef0aef003bc293c00ef0a71003bc280400ef0281003bc01dc00ff0239003fc2bf400ff050b003fc2cdc00ff0ae9003fc22ec00ff0487003fc079c00ff04a7003fc198c00ff0ac9003fc11640c69007780c2801de0b46007782ce801de1632007781e4801de0b2a0077829e801de07ea007782d4801de015e00778058801de0002007784f3801de16be00778577801de0016007781ad801de16260077803b801fe06a2007f823e801fe0b6a007f8285801fe0836007f8574801fe0e36007f80ef801fe14aa05ae803bc088c00ef0185003bc2dd400ef03c9003bc0f4c00ef0a93003bc0df400ef03e7003bc171400ef0595003bc165c00ef0b5f003bc2bbc00ef0aeb003bc135400ef08bb003bc232c00ef00c9003bc010c00ef0069003bc1af400ef09f5003bc05ac00ef03bf003bc0fa400ef01e9003bc090c0a1500698064801a61446006982c3801a616be006980d0801a6033a0069828f801a609ae0069829d801a60b0a00698545801a60c7e006980fa801a60a920069829b801a609d20069808b829aa00870b750021c05bc008700bd0021c1af40087019d0367400d60446003580c2800d616ea003581ed800d60b2a0035829e800d607ea003582d4800d607ce003582e2800d60b2e00358293800d607f6003581ad800d6001600358000800d613ce003585af800d6004a003581d0800d6140200358057800d6016200358056800d613d6003582cc800d60b3600358577800d61446003582c3800d608ee0035801a8010e093a0043811e8010e04760043824d8010e046a004381f48010e0a92004385898010e0226004380348010e16c2004383418010e1536004385838010e068e004381c28010e0a420043826a8010e07da004381aa8010e1176004382328010e001e004380b58010e1196004385648010e0b060043835e8010e0372004380688010e0346004380d08010e031a004381e48010e0dce004384bc8010e14fa004383568010e16ee004385108010e008600778222801de122200778213801de14d6007782238233200d302230034c061400d30b750034c0f6c00d303e70034c171400d305970034c0fec00d3037d0034c0a9400d302ff0034c0bdc00d303d30034c293400d30a8d0034c0fac00d303ed0034c25d400d3011f0034c003c00d307df0034c0684122100358111800d6030a003585ba800d608ea0035823b800d607b6003582ca800d60a7a003581fa800d60b52003581f3800d60b8a003582cb800d607f6003581ad800d6001600358000800d613ce003585af800d6004a003581d0800d6140200358057800d6016200358055800d613d6003582cc800d60b3600358577800d6150a00358147800d607d60035812f800d6093e00358250800d604ae003585b3800d6077e00358090800d6006200358589800d6006a00698583801a606fa00698152801a605560069817b801a6060a006981e9801a6079200698546801a607da006984ba801a6001e006984fa801a60342006980aa801a60a6e00698088801a60a920069847e80fa2006b0223001ac2dd4006b0185001ac0efc006b03eb001ac0f9c006b05c5001ac165c006b03fb001ac1654006b0aef001ac2bac006b04d5001ac0e14006b0521001ac22ec006b03ed001ac0dfc006b089f001ac003c006b017d001ac1194006b09f5001ac2b94006b01a5001ac27c40db9003181ad800c6001600318000800c613ce003185af800c6004a00318577800c6006200358575800d609aa0035826f822ea006302230018c061400630b750018c0d6c0063000b0018c0004006309e70018c2d7c006300250018c00c4006b0597001ac0fec006b03a1001ac27ac006b0599001ac0f9c006b05c5001ac2dec006b0595001ac2804006b00b1001ac02ac006b059b001ac2bbc006b0a23001ac161c006b0351001ac0784006b01dd001ac16bc006b0ac9001ac1614006b08b9001ac030c006b065f001ac14cc006b0385001ac0fb4006b017d001ac1aec006b01a5001ac1b74006b0427001ac2884006b041b001ac1744006b0393001ac189c006b0629001ac0b640bdd00318111800c6030a003185ba800c60b2e003181fd800c60742003184f5800c60b3200318005800c616be003181f3800c60b8a00318000800c613ce003185bd800c60b2a00318500800c6016200318055800c615de003181ad800c61446003182c3800c607d200318018800d606a2003580f0800d603ba003582d7800d61592003582c2800d6117200358061800d60cbe00358299800d6070a003581f6800d602fa003580b4800d60d76003582e8800d6034a0035820d800d60dba003582138288200630aeb0018c1a1c006306890018c1484006304df0018c12fc0be900258012800c6092a0031824980a3a004b0aef0012c0014004b04ef0012c166c004b05990012c294c004b0aad037c400160cee00058304800161546000585548001614a2000582c0800160c06000581248001608fa04d48000c002c0003035b0000c2d7c0003034f0000c2d640003056f0000c2804000303a10000c0094000308df0000c0004000b0a210002c0d4c000b00350002c0014006300b30018c17f40063050b0018c29bc00630aab0018c19dc006306090018c2aa400630aa30018c2d9c006302650018c12240063025b0018c1524006309590018c180c006304f10018c151c0063034d0018c08a4006305990018c1c4c0063077d0018c0fac006303bf0018c0484053d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x35b000ac002c002b0001000ac279c002b0b5f000ac0094002b03a1000ac2804002b00af000ac02c4002b00ab000ac02b4002b09eb000ac1664002b059b000ac2bbc002b03db000ac00d4002b0a93000ac29c4002b0a4f000ac0df4002b02f7000ac0f4c002b03c9000ac2a34002b03ed000ac25d4002b000f000ac01dc002b028f000ac01a4002b05af000ac0054006303b70018c2ab400630afd0018c0efc006308bb0018c1354006301d90018c142c006302650018c0fac0063011f0018c05f400630031005cc1aec01730535005cc06940db5001585ba80056017600158511800560b0e0015854a800560a7e001580b8800560326001580ce80056141a0015838a8005609f60015800a802e607fe) (ReplayFast.packedGroup 2 0x2b0001000ac279c002b000b000ac0d6c002b0b5f000ac0094002b03a1000ac27ac002b0a01000ac166c002b0031000ac00cc002b0015001ac0ab414c500318577800c605360031828a800c616c20031854081a0a002b0223000ac0614002b0b75000ac0f9c002b05c5000ac165c002b03fb000ac1654002b))))
def a6 : List (Nat × Nat) := [(0,0x31100d0042011), (2,0x4001820be05a02cc1600a004f8238108040), (10,0x18882000c105f027c068021), (18,0x10006082f81660b0050027c122084), (24,0x78833c17c0b0050027c122084), (33,0x10007f037019c0bc0500278128092037), (63,0x1ae0be05c02dc1680b2050027c11c084)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd183698034616ce00d1801f803460a9200d1811f828b2019f02230067c2dd4019f01850067c168c019f059d0067c2c64019f05550067c1654019f07a10067c0db4019f0a230067c161c019f05690067c165c019f00270067c2804019f039f0067c234c019f05c50067c0004019f09e70067c002c019f035b0067c2d7c019f006d0067c023c019f00dd0067c0234019f01ab0067c0fa4019f02430067c0904019f00b10067c16d4019f05490067c0f24019f04170067c1054019f003f0067c2be4019f06f30067c150c019f06af0067c2bb4019f013f0067c0434019f0a6b0067c05c4019f03db0067c205c019f00cf036540236030a008d85ba802360322008d8035802360f42008d835d802360d7a008d80b880236011a00d1840b803460882055c8063c2dd4018f01850063c1e84018f01a90063c202c018f06bd0063c05c4102d00b98034802e6002a00b9846f802e6144600b982c3802e6151600b982b4802e606b600b98005802e6004e00b98059802e60b4600b982ce802e6163200b982aa802e6076e00b98500802e6074200b982c0802e6000200b984f3802e616be00b981b8802e6048a00b9812c802e604ba00b9812d802e60cee00b985b3802e607d600b982db802e60a1600b9809a802e6024200b98211802e6090200b98037802e60d3e00b9836a802e600a205828034c005400d308df0034c288c00d305870034c2a2c00d305690034c0d6c00d3000b0034c009c00d300b30034c168c00d3059d0034c2c6400d305550034c0edc00d30a010034c0e8400d305810034c2d7c00d3037d0034c01a401730609005cc2a8c01730aab005cc2aa40173025d005cc0fa401730b67005cc15240173080d005cc0fac017304f1005cc1664017301af005cc048401730135005cc044c0173015b00aa401a60446006980c2801a616ea006981be801a6002a0069846f801a61446006982c3801a61516006982b4801a606b600698005801a6004e00698059801a60b46006982ce801a61632006982aa801a6076e006982ca801a60b2e00698500801a6074200698469801a60b8a00698000801a613ce006982fc801a6127e006981f6801a60c1a006983d0801a600d200b9814d802e6053200b9814b802e60b3600b983e3802e6100600b981e4802e607a600b98435802e6100200b984aa802e600da00b980ad802e6032200b98058802e607d200b984b7823ca0163036d0058c090c016302410058c16d4016305490058c105c0163003f0058c04540de500698111801a6030a006985ba801a6002a0069846f801a606b600698005801a6004e00698059801a60b46006982ce801a61632006982aa801a60b2a00698500801a60742006982fc801a607da006983d0801a60b0200698128801a6127e006981be801a61446006982c3801a61516006982b4801a6076e006982cb801a6073e00698469801a60b8a00698000801a613ce0069854a801a607b60069805c801a6054a00698155801a60162006981e9801a60792006982cc801a6141a006981cd801a610d600698400801a601be0069806c801a6033a006984d1801a600d200c7835e8031e0d9200c780c18031e07d600c7851c8031e0f3a00c7830f8031e128600c781c78031e05ce00c7816f8031e070600c785b38031e0b8200c780318031e089606b2805cc088c01730b75005cc061401730a23005cc161c01730a8b005cc15a401730597005cc166c01730803005cc21ac01730801005cc2554017300dd04dc402c6030a00b185ba802c606b600b18005802c6004e00b18059802c60b4600b182ce802c6163200b182aa802c607b600b182ca802c60f4200b18511802c60b0e00b182b4802c6140200b181d0802c6073e00b18469802c6000200b184f3802c6152a00b185af802c6054a00b18155802c605fe00b181e9802c6079200b18506802c601b200b1806e802c6033a00b18034802c60d7a00b180a3802c6035600b183c9802c607d200b1857082d9a00d301850034c2dd400d307a10034c05c400d3008d0034c266c102d001580008005613ce001580058005606b6001585af80056002a00698136801a6135200698137801a604d600698134801a61516006982cd801a60b320069801a801a600d200b1814d802c6054a00b18155802c60ef600b18058802e6140200b98059802e60bfa03a08058c061401630b750058c277c01630a230058c161c01630a950058c00cc016300b1005cc1654017303e7005cc0fb4017303b7005cc0efc017303d3005cc0f24017303db005cc27d40173053b005cc06741419006980c2801a616ea006985af801a606b600698005801a60002006984f3801a6002a006984d4801a60b360069801a801a60b3200698136801a6151600698134801a604d600698137801a615de00698034802e60bfa00b9807a802e6165200b9857d802e6074200b981c2802e60a2a00b982a4802e616ce00b98513802e6140200b983bd802e6006600b98058802e60b2a00b981f6802e6076e00b981df802e6007e00b984fa802e6009e00b980c881b5a00d30b750034c0d6c00d3000b0034c000400d309e70034c2d8400d3034b0034c2d7c00d300150034c26a400d3059b0034c00d400d305990034c09b400d30a8b0034c09a400d3026b0034c09bc00d30a230034c161c00d300370034c02cc00d303fb0034c149c00d300330034c02ac00d300b10034c02bc00d302770034c09d400d309070034c243400d30a9f0034c0edc00d303bf0034c01a401730a41005cc028c01730b67005cc013c017300b7005cc1b5c0173006f005cc1b54017306e1005cc0484017301f3005cc0fac01730319033d402de06ba00b7801f802de09c60548803bc2dd400ef0191003bc063c00ef0721003bc1b5400ef01190535401a6030a006985ba801a60b2a0069829e801a607ea006982d4801a607ce006981ed801a612ea0069829d801a613ea006980c8801a60db2006981b08286a006b0aef001ac145c006b0a1f001ac0ab4006b00f5001ac2d84006b0477001ac11d4016d) (ReplayFast.packedGroup 3 0xcf811f8033e0d3e00cf83408033e101a00cf85648033e041e00cf80e78033e09ea00cf822e8033e061e00cf82af8033e09760656805cc01a401730a8b005cc0d6c0173000b005cc0054017308df005cc009c017300b3005cc2804017303a1005cc160401730b5f005cc02e4019f08030067c01cc019f00710067c1524019f0b670067c2aa4019f02590067c28a4019f023f0306402e616ea00b98034802e6002a00b9846f802e6144600b982c3802e6151600b982b4802e606b600b98005802e6004e00b98059802e60b4600b982ce802e6163200b982aa802e6076e00b98500802e6074200b98000802e613ce00b985af802e6017200cf83048033e0c1a00cf82fc8033e07da00cf8067803460f26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86b0068c2cac01a3093f0068c183401a305810068c093c01a303b70068c165401a30a230068c161c01a305490068c180c01a3080d0068c00fc01a30ae10068c28e401a301cb0068c0ba401a3069d0068c188401a305850068c226c01a305af0068c05c401a300c302e94033e0f8e00cf82cc8033e123e00cf81ce8033e090200cf82428033e0486) (ReplayFast.packedGroup 0 0x1a301850068c02cc01a30b5f0068c142c01a30a010068c0e8401a3))))
def a7 : List (Nat × Nat) := [(10,0xc44100060827c068021), (26,0x10007883841820b0050027c122084), (52,0xc4410007003441820b605701b8068021), (59,0x3a11c0c2fe07103200f006e03001780b405400c), (70,0x6ee09782000fe06e01b80cc03e00e), (88,0x31116982500f906082e40e204901b80c005e021), (91,0x62207883941700b505800dc05e027), (92,0xc44100070030416c0ae03881b8068021), (99,0x37705f80fe07d03881b806e01f), (103,0x10007203801a00c105c82c014009904882100e0060), (104,0x188834a10007883801a00c105b02c01500a004c02440fe06002f016009e040017805801c008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb16806fc088c01bf0185006fc2dd401bf035b006fc002c01bf0001006fc279c01bf0015006fc237c01bf0027006fc02cc01bf05a3006fc167401bf0b19006fc155401bf0597006fc165401bf053d006fc036401bf0069006fc1a6c01bf0371006fc280401bf036b006fc248c01bf03a1006fc288c01bf0587006fc2d7c01bf00df0073c2a2c01cf05690073c039c01d70aab0075c098c01d702610075c17e401d703eb0075c16dc01d703ed0075c06a401d7017d0075c108401d704270075c1e8401d706bb0075c062c01d701910075c069401d701950075c157401d706dd0075c1b1401d700550075c13ec01d704010075c1b4c01d7013d04014039e044600e780c28039e16ea00e78073803ae002a00eb846f803ae144600eb82c3803ae16be00eb81ad803ae001600eb8000803ae13ce00eb8013803ae016600eb82d1803ae0b3a00eb858c803ae0aaa00eb8034803ae01be00eb8545803ae0ad200eb82cb803ae0b2a00eb829e803ae01b200eb8500803ae06d600eb8491803ae074200eb85b3803ae009e00eb84bd803ae00d600eb807580436137a010d82fc804360b36010d833b804361512010d811c804360456010d81ed804360b6a010d8461804361376010d820a804361196010d800e8157201d702230075c061401d70b750075c0d6c01d7000b0075c000401d709e70075c005401d708df0075c009c01d700b30075c168c01d7059d0075c2c6401d705550075c165c01d705950075c14f401d700d90075c2d7c01d700690075c037c01d70a8b0075c2d9c01d70a230075c161c01d705690075c280401d7036b0075c248c01d7004f0075c25ec01d701910075c027401d7006f0075c01ac01d700710075c1a6c01d703710075c133401d703f50075c0e8401d708d30075c171401d703ed0075c1e8401d700eb0086c16dc021b050b0086c1a2c021b04230086c1084021b02390086c1b54021b06e10086c0424021b055d0086c284c021b06770086c0e3c021b04430086c048c021b059b0086c0d44021b03950086c0604021b022d0086c2c5c021b086b0086c2034021b08cb0086c213c021b05650086c06ec021b08ab0086c25bc021b06370086c0c9c0c3900e781118039e030a00e785ba8039e002a00e7846f8039e144600e782c38039e16be00e781ad8039e001600e780008039e13ce00e780138039e016600e782d18039e0b3a00e7858c8039e0aaa00e780348039e01be00e785458039e0ad200e782cb8039e0b2a00e7829e8039e01b200e7834d8039e06e200e785008039e06d600e784918039e074200e784698039e0b8a00e78073804360bf2010d81f6804360f42010d8075804360b6e010d8211804360842010d821380436021a011582cd804560bc2011584018045610d60115840080456167e0115814b8045612aa011581e98045600de011580c880456109e011580d48045607d6011581318045616ce0115802780456024606d48086c088c021b01850086c2dd4021b05950086c1e84021b0a230086c161c021b05690086c0dc4021b05970086c279c021b0b5f0086c0bdc021b01090086c2d9c021b0afb0086c098c021b0aed0086c0fac021b03db0086c06a4021b017d0086c1aec021b01910086c0694021b01950086c0674021b06dd0086c1b14021b013d0086c04ec021b011b0086c1124021b06d30086c1e1c14d5010985ba80426030a010983d080426009e010980388042612f6010980358042600de0109804e804260322010982ae804260daa01098509804260272010980c0804260d7a0109821b8205a01d70b750075c099401d702610075c0fac01d70b670075c06a401d7017d0075c013c01d706bb0075c064412f500e781118039e002a00e7846f8039e144600e782c38039e16be00e781ad8039e001600e780008039e13ce00e780138039e016600e782d18039e0b3a00e7858c8039e0aaa00e780348039e01be00e785458039e0ad200e782cb8039e0b2a00e7829e8039e01b200e7834d8039e140200e7833b8039e154600e785558039e155200e781b68039e047200e781f48039e16ce00e782a48039e101a00e785138039e0b6a00e782858039e022600e7804a8039e0b3600e7820b8039e091a00e780368039e05ee00e7834e8039e0de600e780208161201bf069b006fc280401bf03a1006fc02cc01bf0acb006fc177401bf0677006fc2aac01bf0aa9006fc2aec01bf0239006fc203401bf050b006fc166c01bf048d006fc0bdc0c9d00d981fd80366140200d981d08036611a600d982e280366016600d985af80366072200d9805c8036601a200d9854580366159600d982ee82aea01730391005cc1664017307c7005cc26f40173086b005cc200401730999005cc26fc131100698111801a6002a0069846f801a606b600698005801a6004e00698059801a60b46006982ce801a61632006982aa801a60b2a0069829e801a60b2e006981fd801a61402006981d0801a611a6006982e2801a60002006984f3801a616be0069805c801a61516006980348036601a200d982cc803660f8e00d984de8036610d600d9840080366133209888068c0e4401a3090d0068c23ec01a3012d0068c17e401a30b3b0068c143c13f500b98500802e6074200b98059802e6159600b982ee802e60cee00b98551802e6155600b98554802e6157600b98301802e6101a00b98240802e60b3600b982cc802e605ee06828034c0d6c00d3000b0034c005400d308df0034c009c00d300b30034c280400d303a10034c160400d305a30034c167400d30b190034c155400d300010034c279c00d30a230034c161c00d30b5f0034c2a2c00d305690034c01a4017300b90068c166401a307c70068c0e7401a3086b0068c2cfc01a309c10068c28bc01a30b2b0068c0f6c01a3093f0068c094401a3060d0068c033c01a305b50068c142c01a304170068c106c01a304150068c034401b304f3006cc080c01b30205006cc090401b30681006cc0c3c01b30311006cc1e7401b3048f006cc073401b304c1006cc250c0c81) (ReplayFast.packedGroup 3 0x8010009c0e74002705970009c03640027069b0009c0dc40027036b0009c248c002708d30009c171400270a230009c161c002702630009c09840027020d0009c082c002703eb0009c215c002705b70009c142c0027017d0009c1084002704270009c032400270013002bc1b1400af009b002bc065400af055d002bc10dc0d91001385ba8004e00aa0013802b8004e09f6001385358004e02da001380098039e0d9200e780c581572019301850064c2dd4019303eb0064c1654019305af0064c205c0193089d0064c032401cf080b0073c069c01cf03e90073c0ae40c5100c980c2803260b2a00c9829e8032607ea00c98511803260b0e00c985af80326033a00c9846680326137200c980648039e164e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8df0009c009c00270a010009c0e840027035b0009c002c002700b30009c037c002705990009c2d7c0027086b0009c2cac002705dd0009c2a2c002700690009c089c002702310009c168c0027059d0009c2c64002705550009c16540027053d0009c1f1c002700010009c279c002709990009c2184002703db0009c26f4002703ed0009c24dc0027) (ReplayFast.packedGroup 0 0x2702230009c061400270b750009c00540027))))
def a8 : List (Nat × Nat) := [(9,0x18882000e006082b4068021), (52,0x18882000e006082d8068021), (92,0x1c0cc440c104881c80e006f), (104,0xe8471735804001820b405981c40de02f), (108,0xe066b031104001820b005002440de040), (111,0x18882000e006081c4068021), (132,0x6ee07881fc0e206e01e00ec05e02d00f806801c00c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf82c08037e0d3600df82d18037e0b3a00df858c8037e16be00df806f8039e16ce00e78073804360a92010d85548043614d2010d811b804360bba010d8118804360fea010d8545804360256010d80278043612f6010d803780436013a010d8075804360d16010d823980436091a010d8248804360d02010d84f9804360c5e010d80df804360be2010d816d804360c4e010d829a8144201d70a010075c0e8401d7035b0075c02cc01d70aa90075c177401d70a8b0075c01c401d7036f0075c160401d7022f0075c0ab401d7069b0075c099401d70a5f0075c16dc01d70a4b00344039e16ea00e7806f8039e16ce00e780008039e13ce00e780098039e019200e782cd8039e055a00e782cc8039e072e00e781ad8039e001600e7800a8039e11be00e780138039e016600e785008039e074200e781b78039e0b0200e7834d8039e06e200e782d18039e0b3a00e7858c8039e11a600e782e28039e144600e782c38039e16be00e782788039e013200e782db8039e0a1600e783458039e084600e782108039e047200e783b78039e0cee00e781c28039e0a3200e782ee8039e14be00e783fa8039e151600e780958039e009e00e783a28039e021200e780378039e032200e781fc8039e0daa00e783708039e0a4e00e7809c8039e088600e7844381d9201330b75004cc0004013309e7004cc004c013300c9004cc166c013302ad004cc16640133035b004cc002c01330015004cc237c01330027004cc02cc01330a01004cc0e840133036f004cc16040133069b004cc168c0133059d004cc2c640133039f004cc288c01330587004cc2d7c01330473004cc123401330491004cc16d401330acd004cc193c0133069d004cc188c01330419004cc105c01330415004cc2a2c0133034d004cc161401330385004cc04ac01330041004cc1d140133006b004cc01b401330191004cc1574013306f3004cc026401cf0141035d4037e16ea00df80008037e13ce00df80098037e019200df82cd8037e055a00df82cc8037e06b600df80058037e002a00df846f8037e004e00df80598037e140200df81d08037e06de00df82c08037e0d3600df81b88037e0b4600df82ce8037e163200df84698037e144600df82c38037e152a00df85af8037e15ee00df85558037e04c600df81308037e15f600df85458037e045a00df81138037e0b6e00df82858037e069a00df85768037e025600df82108037e160600df85918037e0afa00df859a8037e0e5600df82418037e0d0200df834f8037e041600df82c18037e0cea00df802a8037e0a9200df80398037e0e8a00df804e8037e01ba00df83628037e02fa00df81e68037e07c200df850680f52019302230064c0e5c0193035b0064c002c019300150064c237c019300270064c02cc01930a010064c0e840193036f0064c16040193069b0064c004c019308d30064c0004019309e70064c2d7c0193039d0064c21ac019308010064c16e401930b2b0064c16cc019302270064c171c019300c9006fc098c01bf0261006fc13cc01bf020b006fc215c01bf050b006fc23a401bf00d9006fc1f1c01bf02ad006fc270c01bf091f006fc2c0c139500d9829680366129a08828064c2dd40193086b0064c0004019309e70064c002c019300130064c0d6c019307b90064c0054019308df0064c009c01930a010064c0e84019300b30064c2d7c01930b2b0064c1774019308470064c2a2c019308010064c0e740193036f0064c16040193069b0064c168c0193059d0064c2c6401930b670064c2b1c0193004f0064c007c019307c70064c200c019308270064c25ec0193015b0064c032401b30949006cc1a2c01b30857006cc026c01b3070f006cc0df401b302a3006cc0e2c01b308d700a740326044600c985ba80326002a00c9846f80326004e00c9850080326074200c981ad80326001600c980598032616be00c9843580326165600c982ee80326151600c985b380326009e00c9840080326000200c984f3803260b4600c982ce80326163200c980098032606de00c982c0803260d3600c9800f80326104e00c983dc80326108e00c983e38032612f600c980c880326013a00c980378032600d600c9840180326073a00c985638032611a600c982dc803260b6600c982e380326045e00c981cb8032610a200c981cf803260f3a00c9803480326144200c982db80326082a00c98132803260aba00c984a680326013206ba804dc1234013709c5004dc06fc0d01006985ba801a6009e006981b8801a606de006981ad801a606ae00698211801a6084200698285801a60d160069836a801a61426006982b2801a6071e006981ca801a60a3a061c800fc0e74003f0ac7000fc0d6c003f02ad000fc270c003f057b000fc2bc4003f09c5000fc16dc003f050b000fc108c003f01bb02a64004e0446001385ba8004e030a0013800a8004e11be001381ad8004e0016001380138004e0166001382d18004e0b3a0013858c8004e0aaa001385008004e0742001384698004e0b8a001380008004e13ce001385118004e0b0e001385af8004e0b2e001382ca8004e0a7a001380348004e06d60013834d8004e1246001381b88004e01b20013806f8004e0b32001383e38004e137a001384358004e10020013849b8004e1332001381f68004e1656001381ed8004e10c2001382ee8004e045a001381138004e1516001380098007e16ce001f84068007e00ae001f80ca8007e033a001f84dc8007e1462001f81f48007e0136001f85098007e003e00c9821080326003a00c9800c80326144200c9846580326102e00c9827d80326083600c980b480326018605d0804dc0614013709bd004dc0fb40137017d004dc28cc07d5005781118015e030a005785ba8015e0742005781138015e045a005784de8015e07da005781b58015e1246005782ca8015e0b2e005784278015e00ae009b81f58026e10ae009b80d38026e07d2009b816d81c3a00af0185002bc2dd400af09bd002bc0fb400af0a39002bc0fa400af0a33002bc05cc0d91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x998511802660b0e009985b38026609e20099804c804260b6e01098285804260d16010982118042608420109811c804260ede0109833b80426070a0109828c804260bba0109852f804260fea0109854580426025601098027804260e8a010980848043600de010d80c88043607f2010d836a804360a4e010d809c804360232010d83b2804360d7a010d80b3829aa01cf0a010073c0e8401cf00b30073c2aa401cf0a690073c08dc01cf02d70073c177401cf022d0073c17fc01cf06730073c12cc062500df85ba8037e000200df84f38037e002600df80648037e0b3600df81568037e0b3200df81cb8037e06b600df80058037e002a00df846f8037e004e00df80598037e140200df81d08037e06de) (ReplayFast.packedGroup 2 0x26616ea009985af8026606b600998005802660002009984f380266002a0099846f80266004e00998059802661402009981d08026606de009982c080266072e00998064802660b360099800980266055a0099806f8026601ce009982a4802660712009982cc802660d36009981b8802660b46009982ce80266163200998469802660b8a))))
def a9 : List (Nat × Nat) := [(9,0xc441000700304068021), (15,0xb4c1a508003c41c80e106082f41680b00560244108021), (43,0x1d083661a50bf04001e20e4070030417e0b705802a414009103701900c005e), (52,0x4e825810007a038417a0b705a02b0152096048821007603001780b404201d), (76,0x31104001820ac03f80ec068021), (77,0xd284001c80e1068030417a0b0054828013a091), (100,0x31106942000c103f80ec068021), (108,0xed21a507f03f01f00e406082a0122071), (111,0x31104001c80c103f80ec068021), (115,0x10007f03c41ca0d006082dc1600a90500244108040), (117,0x2d304e825810007f03f41e20e407083041600ac054824410807102000ec05a021)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cb0058c1a040163069d0058c2534016304810058c179c016300b1059640316030a00c580668031612da00c580658031609f600c581fc80316018a0a6a808ac288c022b0587008ac2d7c022b0203008ac08fc022b0681008ac1a7c022b050b008ac0734022b0583008ac0334169d009d81fa802760b36009d81ce802760f8e009d84ca8027601ca009d80708027613260ac6804cc088c01330191004cc0374013300b3004cc2804013303a1004cc1a6c01330581004cc18340133059b004cc21ac013307e5004cc1f3c013308d3004cc2004013305b9004cc25dc013307c7004cc171401330a23004cc161c01330a95004cc2d7c0133053d004cc2514013303f9004cc0df40133076d004cc038401330527004cc2a7c01330099004ec220c013b01a9004ec06ac1091009985ba802660a7a009981fc802660a4e0099843580266073a0099854a8026616be0099810180266047e00998120802660d0200998285802660f3a009983b280266039a009985b78026603560099847880f5200d302230034c2dd400d3086b0034c200400d305b90034c16cc00d305c70034c0e8400d30b5f0034c2cac00d305dd0034c2a2c00d307e50034c0e7c00d305c50034c288c00d305870034c2a5400d302450034c24fc00d302730034c283c00d303bd0034c0dac00d300d90034c16a400d3092b0034c199400d30b670034c0fd400d309270034c037412890019800980066002a0019846f8006606b60019800580066004e00198059800660b46001982ce800661632001982aa800661402001981d0800660002001984f3800661446001982c380066152a001985af8006606de001982c0800660d360019804c800660032006982cd801a60f8e006984de801a610d600698400801a6153e00698595801a60fca00698440801a60a4e006982ee801a6045e00698113801a60f9e00698423801a607c6006981fc801a6151600698401801a60a7a006981fa801a6013a0069806e801a602120069840a801a6021a00698034804560d3a05848084c0a8c021302a904c040366137a00d981d08036604c600d982798036610ae00d9847480362013b0223004ec2dd4013b086b004ec2004013b05b9004ec288c013b0587004ec26bc013b07c303cb401a616ea00698435801a6073a006981d0801a606de006982c0801a606b600698511801a60b0e006985af801a608c600698105801a6091a006980e9801a60b06006985b3801a6158e006982db801a60a16006982a8801a60aea006984bd801a60f3a00698037801a6013a0068800cc0d6c0033000b000cc0054003308df000cc009c003300b3000cc2804003303a1000cc0dbc00330581000cc1a6c00330013000cc0004003309e7000cc2d7c003302ad000cc00f4003300eb000cc0064021305dd0084c2b74021306770084c1234021302390285403ae140200eb81d0803ae016600eb82fc803ae0a1a00eb8350803ae14ca062a801ec1464007b0aed001ec188c007b076f001ec193c007b0afb001ec123c0d15001985ba80066002a0019846f800661446001982c3800661516001982b4800660002001984f380066002600198156800660132001981ad8006600160019801380066016600198500800660742001981b7800660b020019834d800660b46001982ce800661632001985af8006607c6001980848006616ce00198027800660032003d8073800f6003e003d82cc800f60ef6003d84bd800f600de003d804e800f601ba003d8075800f6021a003d8345800f60b0a003d824681a7200330b75000cc061400330223000cc2a2c00330b67000cc013c00330a9f000cc149c003303f9000cc1dcc00330a23000cc161c00330569000cc279c003302ad000cc0dc40033036f000cc2d7c00330549000cc2cf400330547000cc13c400330599000cc1d140033006f000cc0274003300dd000cc043400330585000cc13ec00330a97000cc114c0033069d000cc0064007b003d008ac0d2c022b048d008ac284c022b06d5008ac1724022b068b008ac191c022b0395008ac0e3c022b013b008ac20a4022b0377008ac0b0c022b092d008ac16e4022b04b5030e40436030a010d854f804360a4e010d81fc804360ee6010d829e8043607ea010d84f3804361446010d82c38043616be010d829780436162a010d85968043607ae010d80708043609ae010d84b681b42021301850084c0054021308df0084c026402130a9f0084c149c021303f90084c0f8c021307730084c288c021305870084c2a2c021305690084c0004021309e70084c004c021302ad0084c0d6c0213000b0084c009c021300b30084c2804021303a10084c0dbc021305810084c1a6c021305a30084c167402130b190084c234c02130b5f0084c2aac021302630084c098402130afb0084c08b4021302270084c16dc0213050b0084c2c0c021304230084c1084021303cf0084c037c02130b3d0084c0424021b06810086c1a74021b04830086c2b24021b072b0086c11b4021b02e90086c2cd4021b068f0086c12e40af9010981f1804261446010982c380426152a010985af8042608c6010980e7804260b06010981eb8042600aa0109850680426019a05cc806fc237401bf01bb006fc082c0ce900c985ba8032600e60744804cc2dd40133035b004cc002c01330015004cc237c01330027004cc02cc01330a01004cc0e840133036f004cc16040133069b004cc0dc401330013004cc168c0133059d004cc2c64013308d3004cc0004013309e7004cc288c01330587004cc2a5401330b5f004cc0e5c013300c9004cc166c01330599004cc0ab4013300df004cc039c01330549004cc026402130af70084c098c021302610084c2bec021302e30084c2a2c021305b70084c142c0213034d0084c2bb402130b030084c04ac021300730084c1084021305ff0084c2c8c021307450084c0c4c0213009d0084c0374021304af0084c2cd40213072b0084c120c0213069f0084c160c021300550084c1b140213017d0084c0f34021303e10084c283407a9) (ReplayFast.packedGroup 3 0x9570058c05ac1091009d80d48027603560848804cc088c013300dd004cc01b40133000b004cc166c0133035b004cc2d7c0133086b004cc2cac01330015004cc237c01330027004cc2804013303a1004cc02cc01330001004cc279c013308d3004cc004c01330019004cc1f1c01330801004cc16e4013307e5004cc25dc013305dd004cc211c01330a8b004cc200c01330069004cc1a6c01330581004cc09440133060d004cc16cc013305c7004cc1f3c0133039d004cc168c0133059d004cc2c64013305c5004cc288c01330587004cc2a5401330099004ec0fd4013b05a9004ec0424013b09fd004ec0274016306d10058c1b2c016301150058c220c01630ac70058c031401630b170058c073c0163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13004cc00640133059b004cc1f1c0133086b004cc2004013305b9004cc1f9401330977004cc0e8401330b5f004cc2cac013305dd004cc211c01330a8b004cc200c01330069004cc1a6c013307cf004cc056c01330191004cc0264016309fb0058c0ed4016303e30058c14f4016303f90058c149c0163009d0058c2354016306bd0058c20b40163) (ReplayFast.packedGroup 1 0x1330223004cc2dd40133035b004cc002c01330015004cc237c01330027004cc0004013309e7004cc234c01330a01004cc02cc0133))))
def a10 : List (Nat × Nat) := [(12,0xc4410006080ec068021), (30,0x8003841a00cf05e82e81680b00500244108010), (52,0x18883661a508003841820bd05a02c014009103901c40dc03a01a00c003e00e), (76,0x31104bc2000fe0780304068021), (78,0x3a086942000e407082f01600a004081fc0e2040), (98,0x1d08aa80640278134096047), (100,0x2aa04b80e206e01d80bc05200e), (108,0x1da43661a508003901c20c105f82f41700b00568280122071), (111,0x3401820bd05c02c015a0a90530264122084), (117,0x10007f83841a00c10580280108040), (134,0xc4414e08003f81c20d006082d01600a003f01c40dc04f00f804001c007), (138,0x69c31103401820b905a02c01520a5050024409e04b)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b70066c142c019b04230066c1204019b04850066c090c019b054d0066c1cac019b02e70066c187c019b06050066c12dc1495006b85af801ae0002006b84f3801ae06b6006b8005801ae002a006b846f801ae004e006b8059801ae0026006b8156801ae01d6006b800f801ae0b32006b801e801ae144a006b8545801ae011e006b8500801ae0742006b8304801ae0d36006b82c0801ae049e006b8515801ae0c1a006b800c801ae0b46006b82ce801ae1632006b8239801ae0b6a006b820b801ae082a006a8047c1dec011f012d0582401ae16ea006b81ab801ae08e6006b8511801ae0b0e006b82b4801ae13ce006b8156801ae0742006b854a801ae16be006b80358023e160a008f81f18023e122e008f84fd8023e1646008f829e8023e07f2008f82938023e010a008f84f98023e0c5e008f83108023e1486008f80e58023e16ce008f83c98023e0322008f835e8023e0352008f80d58023e0ece008f85a280f7a010b0b750042c2c8c010b09fb0042c288c010b05870042c15a4010b0a950042c2d7c010b048f0042c0b1c010b069d0042c0f84010b05850042c06a4010b00450042c2a1c010b01910369401ae16be006b8285801ae13ce006b8156801ae06f6006b803580216070a008585918021601fa0085855f822f200d70b750035c288c00d705870035c15a400d709e70035c0ab400d7006b0042c2494010b03d70042c0384010b00850047c13ec011f07350047c03340d95008585ba802161446008582c3802160ad20085802280216021a0085806e81b4a00d70b750035c288c00d705870035c15a400d7036d0035c0ab400d70a950035c2d7c00d700850035c03fc00d7069d0035c188400d70ac90035c161400d708b30035c0b1c00d703490035c011400d7037f0035c1b4c00d7006b0047c01b4011f008f0084c06440213055d0084c1abc021306fb0084c05ac021306bb0084c0504021301a90084c1bcc021303ef0084c09040a9100ff85ba803fe144600ff82c3803fe0ad200ff8156803fe152a00ff85af803fe039600ff8247803fe038a00ff85b3803fe0c5e00ff82c1803fe0f2600ff839a803fe00d600ff80c8803fe0aba00ff8204803fe0d9600ff80a2803fe01c200ff835e803fe162e00ff852180fd2010b0b750042c288c010b05870042c15a4010b0a950042c2d7c010b0b130042c0ecc010b092b0042c16a4010b03f50042c021401ff0621007fc071401ff0583007fc033401ff073503654021616ea0085845980216058e0085852e80216035207d6801ec2dd4007b0069001ec007c007b0599001ec0004007b09e7001ec004c007b02ad001ec0064007b035b001ec002c007b0015001ec237c007b0027001ec02cc007b05a3001ec1674007b0b19001ec2804007b03a1001ec0e7c007b08d3001ec288c007b0587001ec2a54007b0b5f001ec03fc007b05b5001ec142c007b040d001ec106c007b0415001ec1234007b0491001ec096c007b0acd001ec1a74007b09f3001ec188c007b0581001ec0f14007b003d0042c2a2c010b07f50042c2b24010b05850042c22d4010b03850042c0dac010b012b0042c0ef4010b03490042c24ac010b06650042c0214021305d90084c13ac0213072f0084c030c021305cf02ae403fe00d200ff800f803fe0b3200ff8000803fe13ce00ff8009803fe055a00ff800c803fe06b600ff8005803fe002a00ff846f803fe004e00ff8059803fe0b4600ff82ce803fe163200ff8500803fe074200ff8469803fe152a00ff85af803fe08e600ff82db803fe084600ff8213803fe01fe010983b78042604ba0109813180426070a0109828c8042614b6010982c080426077a010981e280426108a010981dd804260772010985b3804260a9a010981b580426047201098094804260246010985068042603760109848d804260cee010980b1804260a92010982ee8042614be0109829b80426035603c0807fc2dd401ff0473007fc0ab401ff0a23007fc161c01ff0a95007fc2d7c01ff072b007fc120c01ff02bd007fc0afc01ff0a1f007fc1a7c01ff054d007fc2bb401ff0acb007fc160c01ff0259007fc2a2c01ff0a0f007fc0ef401ff03c5007fc0eec01ff03c3007fc0f0401ff077b007fc16a401ff00ff0084c0354021301a90084c2854021303f50084c066c11e1001f80008007e13ce001f80098007e055a001f800a8007e11be001f81ad8007e0016001f80138007e0166001f82d18007e0b3a001f858c8007e0aaa001f85af8007e073a001f84358007e1386001f80658007e003e010981318042604c201098105804260e560109828580426090606808065c2cac019702ad0065c270c0197052d0065c0e7401970a010065c0e84019700b30065c1a6c0197060d0065c1604019702510065c032c021301170084c142c02130109008cc13cc02330203008cc081402330241008cc1a040233030f008cc0c440233079d008cc123c023304c1008cc250c0c81011782398045e090a011781218045e15c6072a8084c0e7402130ac70084c0ab4021309c30084c142c021306030084c072c02130a3b04e54032e165600cb85008032e074200cb80598032e0d3600cb82c08032e049a00cb83068032e055a00cb84e18032e0af600cb81ce8032e073600cb83cc8032e15e200cb852d8032e158e00cb82858032e0c0600cb851d8032e168600cb815d82d0201630a230058c161c01630a950058c1b44016306cb0058c2514016300c50058c0fd4162d009985ba802660f360099836c8026610b600998029802660f260099839b813fa00d302230034c2dd400d300190034c004c00d3035b0034c002c00d300150034c237c00d300270034c02cc00d305a30034c280400d303a10034c234c00d300010034c279c00d30a230034c161c00d30b5f0034c166c00d307c70034c21ac00d308010034c2cac00d307e50034c16e400d305dd0034c25dc00d308470034c2a2c00d308030034c01a40133069b004cc02640163079b0058c1b640163085b0058c014c016307930058c1da409fd) (ReplayFast.packedGroup 3 0x6b834d801ae055a006b8075801ae1516006b8047801ae069a006b82d1801ae0b3a006b858c801ae1446006b82c3801ae0b6e006b8285801ae084a006b8211801ae0902006b8242801ae0486006b8340801ae0d3e006b8315801ae0c5e006b80e7801ae0b06006b81c2801ae0586006b85b3801ae00a2006b836c801ae00de006b80c8801ae0daa006b809c801ae0242006b81f9801ae0fb606bc801ec007c007b0599001ec2d7c007b035b001ec002c007b0015001ec237c007b0027001ec004c007b0001001ec279c007b02ad001ec03ac007b00b3001ec168c007b059d001ec2c64007b0a01001ec0e84007b003d0035c1a6c00d706090035c183400d705810035c093400d702510035c01ac019b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a10035c0d6c00d7000b0035c02cc00d700010035c279c00d7069b0035c182400d705810035c093c00d7006b0066c0734019b02c50310401ae16ea006b85af801ae0002006b84f3801ae0016006b81ad801ae002a006b846f801ae004e006b8059801ae007a006b8538801ae1596006b800f801ae0b32006b8009801ae0c12006b8515801ae0c1a) (ReplayFast.packedGroup 0 0xd7003d0035c004c00d700150035c237c00d700270035c280400d7))))
def a11 : List (Nat × Nat) := [(15,0x188834a1000788304068021), (30,0x18882000f10660304068021), (52,0x18882000fe0780304068021), (53,0x18882000f106082f0068021), (66,0x62207083741a00ce058028013a09103f81c40dc04e01b80c005e01f), (71,0xfe078838416809104201c40de02f), (76,0x2fc15503661a5097039016c06e01800bc03e00e), (88,0x1d08c4414e06601b80c805e028013c03e00e), (101,0x1a508003c41c80e106082f01600a004882100c0040), (139,0x10007883901c20d006603041720a004c82100e0060)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f3000cc01e40033082f000cc058400330159000cc068400330019001ec16dc007b050b001ec1094007b0423001ec109c007b01bb001ec198c007b01d1001ec191c007b0467001ec0f4c007b0123001ec1acc007b06d5001ec113c007b0725001ec00f400bb0a8b002ec276c00bb004f002ec1af400bb016f0491400f60b36003d81ce800f60376003d8331800f603a2003d851a800f609e6003d84e3800f613d6003d81d0800f60996003d8415800f61026003d83df800f6099e003d83e2800f609aa003d832c800f603fa003d84b4800f608fe066c800cc088c00330b75000cc166c00330771000cc171400330801000cc21ac003307c7000cc004c0033056f000cc009c003309d7000cc00cc00330015000cc165c00330789000cc16540033053d000cc0fd4003301ad000cc0d6c00330001000cc279c003304cb000cc0e7400330b5f000cc237c00330aef000cc002c00330739000cc0df4003305a3000cc23540033085b000cc01e40033082f000cc06840033015f000cc056c00330549000cc13cc003305a9000cc167400330b19000cc27ac003303a1000cc0e7c0033039b000cc11cc003305b5000cc1064003306e3000cc0dc4003307d1000cc0284003300a9000cc0174003304cd000cc07a400330923000cc0fac00330019001ec198c007b01d1001ec123c007b01c5001ec2b24007b001f001ec2a2c007b082b001ec1efc007b01f5001ec133c007b06a9001ec09540c49001f85ba8007e1446001f82c38007e152a001f84ed8007e0dae001f804581af200330223000cc2dd40033059b000cc1dc4003305c5000cc20040033086b000cc1f1c00330597000cc1e2400330595000cc14f4003303f5000cc0df40033082f000cc235400330549000cc27ac003303a1000cc132c0033039d000cc2d7c00330aef000cc288c00330587000cc070c003301b7000cc0f2400330585000cc1c6c0033082b000cc2a2c003309d50404400560446001585ba8005606b6001580008005613ce001582cd800560996001581ce8005616be00158009800560ade001580138005611be0015857780056001600158435800560e72001581be800560f8e001584eb80056035a00158400800560b72001584f5800560742001582d180056137a001583b8800561446001582c380056152a0015828b80056163e001583dc800560f5e001581518005612ee001585458005610060015846a8005613b6001582a48005610b60015800a8006608e60019800c8007e03aa001f80db8007e0406001f81038007e1592001f80f38007e0e22001f83488007e0e52001f849f8007e0952001f82528007e0c42001f82a28007e058e001f83ec8007e02b6001f80d08007e10fa09ae800cc088c00330015000cc166c00330013000cc15bc003307c7000cc009c003309d7000cc06b40033086b000cc0004003309e7000cc1dc400330801000cc16e4003309bd000cc002c0033035b000cc1ee400330977000cc235400330549000cc13cc003304cb000cc168c0033085b000cc2d7c003308df000cc2bbc003309eb000cc0e84003307af000cc2a2c00330803000cc0e7400330739000cc0a8c00330b1f000cc145c0033059d000cc2c640033037d000cc00cc00330663000cc1234003309c7000cc123c003301c5000cc1c4400330691000cc18b400330ac9000cc19f40033045f000cc129400330251000cc021c003308a1000cc0534003305eb000cc2154003309ed046b400560446001585ba800560b3600158009800560ade001583e380056004e001584eb80056035a00158435800560002001584f3800560ee200158400800560b72001584de800560016001581ad800560f72001584bb8005611aa001582a48005609e600158265800560b460015842d80056073a001585af8005611be00158577800560e72001584f5800560742001583d780056151600158511800560b0e0015854a800561006001584ed8005605460015858f800560a2e001582ce800561632001581be800560066001582db800560a16001582118005603760015833180056139a001584e3800560c8e001582348005600ce00158348800560c5a0015823e8005603b60015845180056115e0015842b800560c920015846b800560a72001580a680056158a001580ad8005603420015804380056097e001584d7800560c52087c8009c004c002b059b000ac26f400d1001385ba8004e0032001380098005606b60015800580056002a001f846f8007e004e001f80598007e0b46001f82ce8007e1632001f85008007e0742001f80008007e13ce001f85118007e0b0e001f85af8007e055a001f800f800f601d6003d82cc800f6007a006b8538801ae069a006b8565801ae1516006b8047801ae00d600ff81b8803fe019a00ff82db803fe0a1600ff8211803fe01fe010982c080426127e0109812c8042604ba0109833b804261546010985548042616ce0109824080426090a01098513804260d3e01098315804260b06010981c28042600a20109836c8042600de010980c8804260daa0109809c804260242010981f9804260fb606bc807fc02cc01ff0b5f007fc280401ff03a1007fc033401ff050b007fc0ab401ff00eb007fc29c401ff0acb007fc2a2c01ff008f007fc2bb401ff034d007fc0e7c01ff08d3007fc2a5401ff036b007fc133401ff0239007fc245c01ff091b007fc199401ff0677007fc24a401ff022f007fc03f401ff01cf007fc2b5c01ff068b007fc154401ff076f007fc0b0c01ff02e5007fc1bdc01ff0081007fc187401ff0893007fc292c01ff04b50496403f616ea00fd8511803f60b0e00fd85af803f60d0200fd834e803f6037600fd80de803f60b0a00fd82a4803f6077200fd8020803f60a5e00fd806e81b4a019b0a710066c2bb4019b02ad0066c11cc019b048d0066c1244019b025b0066c1a04019b069d0066c27cc019b062f0066c2c9c019b072d0066c1604019b02ef0066c0bec019b0ae70066c179c019b05e50066c17c4019b01f70066c0c8c0c85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x53b001ec024c007b0a0d001ec1b64007b06d3001ec0674007b06bd001ec1aec007b008b001ec025c1245001985458006616be00198577800661446001982c380066152a001984908006613a2001984e4800660556001984ed8006613a603da800ac088c002b0b75000ac0004002b09e7000ac2d7c002b0013000ac15bc002b0027000ac237c002b0aef000ac00cc002b000b000ac0d6c002b0a23000ac161c002b0a95000ac166c002b07c7000ac0e74002b04cb000ac1dc4002b09eb000ac21ac002b0801000ac275c002b05a3000ac1714002b0739000ac06b4002b059d000ac0df4002b0b19000ac005400330597000cc165400330789000cc14f4003308d5000cc0fd400330549000cc216c0033) (ReplayFast.packedGroup 2 0x7b0b75001ec1624007b039f001ec15bc007b0599001ec01d4007b0595001ec14f4007b03f5001ec16a4007b03e7001ec237c007b0a23001ec161c007b0a95001ec0df4007b02f7001ec0aac007b029b001ec276c007b0b53001ec0f24007b03db001ec1dec007b03ed001ec153c007b))))
def a12 : List (Nat × Nat) := [(9,0x6220800304068021), (10,0x62208003c0068021), (12,0x31106942000f107203801980ae04f82440c0041), (15,0x6220bf04b81a209104001fc0dc03701980c005e02a), (30,0x31106902000f10700344180091030013405e01e), (102,0x2000f107083341820bd05a02cc1600a004e8244108071), (126,0x62206802e81600a004c8244118071037017809e03a01800bc03e00e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d846b800760552001d81658007606fa001d81a08007611be001d83e7800760a92001d82798007613d6001d81d0800760736001d81c3800761446001d82c380076152a001d81a48007609f6001d80e2800760cc6001d80fd800760406001d804580076029a001d83fc8007600b6001d8030800760bba001d83dd800760cf2001d8267800760fd6001d812d80076098e001d82ed800760b02001d82ef8007606d6001d8462800761236001d804b800760316001d80ca80076033a001d800e80086004200a183f48028602fa06c4800ec2dd4003b037f000ec26f4003b07cf000ec1574003b097f000ec0074014308c904fd4025e030a009785ba8025e13d60097843e81e7a011702230045c2dd40117059b0045c26f4011708df0045c1f3c011707710045c21ac011708010045c16e4011709770045c27ac011707c70045c288c011705870045c2a540117015b0045c058c011701a10045c01d40117099d0045c15a4011700710045c0f8c0117087d03ea402260446008985ba8022600d2008983e3802260b3600898265802260b460089800980226073200898435802260002008984f3802260ee200898400802260b72008984de802260016008981ad802260f72008984bb8022611aa0089842d802260b3a00898035802260ed6008982b7802260676008981518022611ae008981548022605a2008981be8022606820089846f802260f9e008982a4802261632008985af802260b6e008982858022608420089811f802260376008983198022606a2008980448022e1516008b84018022e108e008b84078022e02ae055c8044c088c01130b750044c06140113059b0044c21ac011307710044c2004011305b90044c26f4011307b90044c25dc011308d50044c1524011301bb0044c08fc011308df0044c1f3c011309eb0044c0e84011305c50044c132c0113039d0044c1f1c011303870044c288c011305870044c2a54011303650044c1774011307bb0044c1a8c011300750044c0534011301530044c1fac011300870044c0f1c0113058f0044c14a4011300b10044c067410fd008780888021e0216008783b2816ea00eb0223003ac061400eb0b75003ac166c00eb0771003ac16e400eb09bd003ac25dc00eb05c5003ac27ac00eb0163003ac068400eb0875003ac21fc00eb088d02d4401ae0446006b8034801ae0b36006b8009801ae0732006b8435801ae0002006b84f3801ae0ee2006b8400801ae0b72006b84de801ae0016006b81ad801ae0f72006b84bb801ae11aa006b82a4801ae09e6006b84f5801ae0742006b8265801ae16be006b8577801ae0a2e006b858f801ae0f5e006b8586801ae1352006b8167801ae0546006b8035801d600ea008782858021e0376008783318021e138e008782348021e0e22008783488021e0cfa008780ed8021e04a208a0803ac2c7c00eb0aef003ac27ac00eb03a1003ac132c00eb01e7003ac25f400eb0711049f401ae0446006b8000801ae13ce006b85af801ae00d2006b82cd801ae0996006b8005801ae0026006b81cc801ae10d6006b83b8801ae1002006b82dc801ae137a006b81ad801ae0f72006b84bb801ae11aa006b82a4801ae161a006b8151801ae059e006b81be801ae15de006b84f5801ae0742006b83d7801ae1516006b8401801ae163e006b84d4801ae0a2e006b8279801ae0b46006b842d801ae0b3a006b858c801ae0f8e006b81c3801ae1592006b80db801ae0cc6006b81a5801ae138e006b8323801ae0e22006b8348801ae091a006b833e801ae08be006b80ef801ae04a2006b8043801ae1142006b80a6801ae10aa006b83938235a00d30b750034c004c00d303990034c000400d309e70034c002c00d3035b0034c2a5400d30b5f0034c0d0c00d303370034c0cf400d302af0034c0cbc00d3056f0034c009c00d308df0034c2bbc00d305170034c1a0c00d300f50034c0d1c00d304770034c132c00d304750034c166400d305890034c0bd400d3039f0034c0e8400d30b550034c136400d30b210034c089400d305a90034c241400d305fb0034c158c00d303f50034c21c400d301290034c14f400d303f90034c149c00d307670034c1f7c00d301990034c005400d30ac90034c1c0400d304570034c06e400d307e10034c1a4400d3058f0034c227c00d300e50034c1c740b25001585b0800560a2e00158229800560dde001580e38005608ca001583948005600ce00158448818c2002700010009c279c0027000b0009c0d6c00270b5f0009c004c002b056f000ac00cc002b0027000ac237c002b0aef000ac005400d300190034c145c00d302ad0034c188c00d3062b0034c2d8400d300f30034c1a0c00d3048f0034c132c00d305890034c136400d300890034c071c14ad001982ca800660a7a001981fa800660b520019800c801a60996006985aa81622003308df000cc279c00330b5f000cc006400d3005d0034c27ac00d300110034c20ac0741005d8577801760b32005d82c4801760742005d841580176007a005d817b801760556005d831f8017616b6005d83ab801760b02005d837e801760466005d85648017608e204d4801ec2bbc007b0af90585400660446001985af8006613ce0019846f8006615de001985388006607a6001982ca800660a7a001981fa800660b52001981f3800660b8a001982cb8006607f6001982b7800661446001982c38006615160019800c800f610d6003d82cc800f60b12003d801e8017600ea005d847d8017601ea005d857c8017615f6005d81c2801760a42005d828a801761276005d85b38017607da005d82a78017607b6005d829d80176012600c0800cc2a2c00330b5f000cc279c003308df000cc2bbc00330a71000cc0f4c00330595000cc14f4003303f5000cc16a40033056f000cc288c00330587000cc006400bb0599002ec162400bb0075002ec00f400bb00f5002ec2be400bb0afb002ec290400bb0385002ec148400bb093b002ec2d9c00bb03db002ec1dec00bb03ed002ec153c00bb053b002ec024c0181) (ReplayFast.packedGroup 3 0x4c7000dc0954003705eb000dc22840037001b0010c1af4004306bb0010c21f4004307db0010c05e40b7d001b81bf8006e0336001b800d800861036002183f4800860e2e0021807c8208200370b75000dc06740037018b000dc0dfc003709bd000dc1f3c0037055d000dc25fc0037001b0010c232413f5001d81118007616ea001d8034800760b36001d8265800760b46001d82ce800761632001d81ad800760002001d84f380076073a001d85af8007610d6001d8005800760e72001d80448007608e6001d82da80076082a001d83e3800760026001d81cc800760ee2001d8400800760b72001d84de800760f72001d84bb8007611aa001d842d8007600d6001d83b5800760ade001d819d800760546))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d5000dc1524003704f3000dc2b24003701b7000dc198c003709c7000dc288c00370587000dc160c003707c7000dc235c003702a9000dc0df4003708df000dc1f3c003709eb000dc0e8400370387000dc2a5400370071000dc1fe400370075000dc1774003708e1000dc1eec003701f5000dc054c003704cf000dc1fac00370581000dc21640037) (ReplayFast.packedGroup 1 0xdc088c00370b75000dc166c003704cb000dc0e7400370b5f000dc21ac00370739000dc0a8c00370771000dc2004003705b9000dc26f4003707b9000dc25dc0037))))
def a13 : List (Nat × Nat) := [(9,0x3110400068021), (10,0x3f01c20d0058028013e09c04c024411c08b), (12,0xc4410007883801800b0050018003c010), (13,0xc440fc07c03c01c20de06e03041600a004f024411c08a04000c405a016), (14,0xc440e1047022c068021), (30,0x1a00be05a02c015e0a004f8244108010), (46,0x6901e20c005a02c015e0a004f8244108010), (52,0x6220788384068021), (53,0x622070827c068021), (58,0x5c41f80f8078039019c09e04882000c806002f01500a002e), (67,0xe2e0f807301c40d2049), (68,0xc440e10688270068021)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298019800a60ade00298198800a601120029851e800a611be00298014800be005e0a208044c2804011303a10044c0e7c011303910044c1dec01130a8b0044c2b2c011306830044c01d4011304d90044c089400f303a1003cc17ec00f301290482401d6159600758500801d60742007582b7801d60bba00758503801d6149e0075832e801d60c7e0075822c82bfa00d702230035c007c00d7001b0035c000400d709e70035c002c00d7035b0035c132c00d707710035c21ac00d708010035c14b400d705a30035c171400d705b90035c167400d70b190035c014c00d707c10035c155400d7056f0035c237c00d709d70035c266400d709a90035c02e400d7000f0035c0fe400d7053d04fd4014e0446005384de8014e0ee2005382cb8014e12d60053849a8014e07b6005385458014e053607e6800fc088c003f001b000fc166c003f04cb000fc1dc4003f09bd000fc21ac003f0801000fc168c003f05b9000fc1674003f001f0029c25dc00a7088b0029c00840b2d001f82cd8007e0996001f82d18007e0b3a001f83b88007e0b8a001f84008007e10d6001f84f58007e137a001f81ce8007e0f8e001f800d8007e0026001f81cc8007e0002001f84f38007e0016001f81ad8007e16be001f846a8007e10b6001f800f8014e15da0053839c8014e06fa005380108014e0b2a005381f68014e0a7a005381fa8014e00a6006b8027801ae0342006b8417801ae00f2006b850181fe200a701850029c166c00a709eb0029c0e8400a704cb0029c1f1c00a70a230029c161c00a70a950029c1e8400a708df0029c247400a708230029c15bc00a7082b0029c01e400a709db05454013e0446004f85ba8013e030a004f82ca8013e0b2e004f84278013e0d7a004f835d8013e1246004f80b88013e02de004f840b8013e02fe07248010c2c640043059b0010c27ac004303a10010c1f04004308730010c24740add001f81118007e030a001f85ba8007e0b36001f82658007e0b46001f80098007e0732001f84358007e0002001f84f38007e11aa001f842d8007e0a92001f82ce8007e1632001f84008007e0b72001f83b88007e0b8a001f84f58007e137a001f800d8007e0016001f81ad8007e1446001f82c38007e152a001f85af8007e13be001f80108007e009e001f82778007e00d2001f82aa8007e10e6001f84cb8007e13ae001f85778007e1352001f83d38007e06fa001f835e8007e0d76001f85458007e0ff2001f84078007e02b6001f80b18007e111a001f84d78007e0b52001f80358007e13f6001f829e8007e07f2001f800f8014e076a005384fe8014e0f4a0053811b8014e02fa005382858014e0cf20053813281d9a003f09eb000fc0e7c003f0771000fc1714003f04cb000fc0e74003f0b5f000fc05bc003f001f0029c014c0e49006b85ba801ae1002006b854a801ae10f608768034c088c00d30b750034c061400d303990034c165c00d305950034c0fb400d305270034c213c00d306bd0034c1aec00d309230034c05c400d3016b0034c205c00d3017b040f4013e0446004f85ba8013e030a004f80108013e0b36004f84de8013e0036004f84ef8013e0996004f82d18013e0026004f81cc8013e10d6004f80008013e13ce004f846a8013e10b6004f83b88013e0b8a004f84008013e13d6004f81ce8013e0f8e004f85af8013e0ade004f84b88013e0066004f835e8013e0d76004f82cb8013e0b2a004f81ed8013e109e004f84918013e0a7e004f80b78013e102e004f80bf81c920043059b0010c132c004305a30010c004c004303990010c21ac004300010010c279c004308d50010c216c0043059d0010c0e74004307c70010c006c0043000b0010c0d6c00430b5f0010c0684004300210027c15bc009f08390027c00cc009f00790027c1ce4009f05950027c0df4009f082f0027c14f407e9002181118008616ea002180ce800860342002180c8800860732002182cd8008610d60021846a800860a9200218400800860b72002183b8800860b8a0021826580086073a00218511800860b0e002185af8008609de002180108013e1516004f83fc8013e101e004f81be8013e132e004f85038013e0b2e004f81a6823aa004301850010c166c004309eb0010c0e84004307710010c1714004308010010c21ac004309bd0010c132c00430a230010c161c00430b5f0010c2b2c004305dd0010c1f9c004307a70010c2594004308df0010c0f6c004307dd04dc4006e0446001b85ba8006e0026001b81cc8006e0002001b84f38006e0016001b81ad8006e1446001b82c38006e16be001b80348006e0b36001b83e38006e0996001b83b88006e137a001b84f58006e10d6001b84008006e0b46001b81cf8006e0b72001b83dc8006e0b3a001b84bb8006e11aa001b842d8006e00d6001b846f8006e0ed6001b83e78006e0ade001b819d8006e0682001b800d80086069a00218565800861516002183fc800860042004f80c88013e0db2004f84938013e026a004f802781992004302230010c2dd4004301850010c0e640043059b0010c1dc4004309bd0010c25dc004308d50010c27ac004307c70010c0074004305270010c1f54004303f90010c056c0043053d0010c203c004303f50010c2c44004300e50010c0384004305a90010c1e540043087f0010c0e2c004303f30010c048402a1001d85ba8007613d6001d84de8007610fa0a9e800dc088c00370b75000dc004c00370069000dc166c003704cb000dc168c0037059d000dc01ac0037076b000dc15bc00370341000dc0cec003709bd000dc0004003709e7000dc002c0037035b000dc21ac003707b9000dc237c003707cf000dc0e6400370771000dc2004003705b9000dc25dc003708d5000dc216c00370b19000dc27ac0037039d000dc0e1c00370a23000dc161c00370a95000dc2d7c00370739000dc0df4003702cb000dc0b3c00370089000dc11cc003705b5000dc10540037001d000dc006c0043080f0010c056c004301a10010c01d4004309af0010c21f4153d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xafb0017c29c4005f0a8b0017c1524005f03850017c1484005f0b670017c1564005f04f90017c14ec005f03ed0017c024c01290029800f800a6003600298009800a60002002984f3800a60016002981ad800a616be002981c8800a600d6002982cc800a6061200298014800be0b2a002f829e800be07ea002f82d4800be005e008b80138022e11be008b851e8022e07b6008b80968022e0252008b85458022e16ca008b82c48022e16aa005c8017c0c24005f03910017c15bc005f0a010017c2d94005f03310017c2d54005f012b0017c0224005f0a8b0017c2bb4005f00750341400a6003e00298009800a600d6002982cc800a60612002981c8800a60002002984f3800a60016002981ad800a616be) (ReplayFast.packedGroup 2 0x1ae0b2a006b829e801ae07ea006b82d4801ae1446006b82c3801ae16be006b80f1801ae026a03b68017c0f6c005f052d0017c1654005f053d0017c0fd4005f05a90017c279c005f0a230017c161c005f0b5f0017c1624005f0b550017c0174005f0b0d0017c03d4005f))))
def a14 : List (Nat × Nat) := [(13,0x3110384068021), (14,0x3a086942fc0fc07c02000dc05e), (15,0x31103c0068021), (16,0x5d0078033c0c2021), (20,0x31101bc068021), (23,0x31103c41c00d006703001600a004f82381000710370180082010), (39,0x1d0836617e07203801680a504202000fe06e03201800bc02d), (41,0x34a0f107203801600a004881bc0c8060), (52,0x3a106cc2fc10107f03901c00c103701900c005e), (53,0x188825c0e005f02f01700b503881b80c003001780b405200e), (58,0x1e20ee06802d01600af0488224108040), (60,0x6cc1fc0ce05d02d80e206f), (68,0x3f81e20d006702c014009104201c40de040)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f81e4800fe15aa003f82a4800fe0192003f801f8248a009b0b750026c288c009b05870026c14ec009b09e70026c2d7c009b06cb0026c1b44009b03770026c013400ab0ad5002ac152400ab0073002ac032400ab073b049140136030a004d82ca801360792004d82be801360176004d8338801360cde004d82d780136039a089c8025c0614009705950025c13e4009703d30025c1b2c0097096d0368401260bfa0a928022c007c008b00130022c00cc008b05990022c0c24008b002f0022c2804008b03a10022c15bc008b001b0022c0004008b09e70022c002c008b035b0022c0f6c008b05910022c16a4008b0b550022c168c008b059d0022c2c64008b05550022c237c008b05fd0549400ce00260033800f800ce005e003382b7800ce06720033819f800ce140200338014800ce073200338000800ce13ce003385af800ce099600338435800ce1002003384cc800ce1382003382d1800ce0b3a0033858c800ce008a003382aa800ce11be003384eb800ce15de003384d4800ce125e003384af800ce149e00338579800ce06fa00338545800ce008e003380cf800ce033a003380198012607be004981f08012607a2004981e38012601f60049807881ada00670a8b0019c21ec0065004781118011e16ea004780c28011e0b720047819c8011e067e004781cc8011e146e0047843f8011e07f2004782d48011e0a7a03f48019c0df40067086b0019c2664006709c10019c288c006705870019c2a54006700330023c2674008f099f01fa401160446004585ba801160002004584f380116005e004582b780116003e00458435801161332004584e08011610020045826580116073600458469801160b8a004580098011606620045819c80116067e004585008011600520045800d801160732004580058011606b600458511801160b0e004585af801160b2e004582ca8011616ca004581f48011607d6004580348011607b60045829e801160346004580c880116034a004580ce8011607ea0045801980116125e0045848f80116107a00458430801161516004584aa80116009600458024801160afa0045859a8011616ce004584068011600ca004580318011600b600458030801160d8e0045802380116009a004580e98011608aa004580dd801161592004582c2801160a160045823580116008a00558310801561246005581c18015602fa06dc8026c0614009b01a50026c168c009b059d0026c2c64009b001f0026c004c009b002f0026c15bc009b033f0026c006c009b03990026c0004009b09e70026c002c009b035b0026c288c009b05870026c2d7c009b06810026c1a7c009b01cd0026c2b24009b05830026c16dc009b050b0026c116c009b04210026c109c009b0a190026c172c009b06dd0026c17cc009b043f04654011e0446004781ae8011e166a004782cb8011e06720047813f8011e009a004783408011e0c6e004780e68011e05aa004783458011e0b7a004781b78011e008e09228026c074c009b04550026c06ec009b0ac90026c142c009b046f0026c12440ca5004981118012616ea00498435801261332004982ca801260a7a004984978012610c200498400801261446004982c3801260b2e0049841e801261516004984aa801260996004985af801261342004982a480126101a0049802480136039e004d8174801360d8e004d83408013606c2004d80de801360cd2004d81308142a009702230025c2dd40097086b0025c2664009705950025c14f40097092f0025c2184009708010025c288c009705870025c165c0097083d0025c2a2c009709550025c237c0097091f0025c0fd4009703db0025c2704009704cb0025c0e740097039b0025c171400970a950025c2d7c009703d30025c28d4009700b10025c2604009700d30025c283400970af10025c1b34009705490025c2034009703730025c012c009b004d002ac012400ab06c7002ac015400db01bd0036c01ac00db02610285401560446005581ce80156146a0055843580156107a00558545801560b2e00558400801561446005582c38015616be0055834f8015615b2005582af801560b06005581698015607020055802a801b60b7a006d8374801b602de09228035c061400d70a230035c161c00d70b5f0035c074c00d704550035c06f400d70ac90035c161400d7050b0035c11ac00d700c30035c188400d7089b02d7400ce10d6003384cc800ce13820033854a800ce05e600338152800ce0556003384df800ce10f609808017c007c005f001b0017c0004005f09e70017c002c005f035b0017c2d7c005f00330017c009c005f08df0017c1804005f002f0035c166400d704cb0035c27ac00d7086b0035c24bc00d70a710035c0e8400d702ab0035c0a6c00d709cf0035c0f6c00d709d30035c20ac0021002f8000800be0066002f800d800be004e002f8300800be11be002f8014800be003e002f8009800be0732002f84f3800be0016002f81ad800be16be002f8184800be05fa002f817a800be0606002f851e800be16c2002f8341800be005e006b8057801ae067e006b819c801ae16ca006b8056801ae0156006b8144801ae04fa006b8142801ae07d2006b81f5801ae00d6006d8545801b616b6006d831f801b608ce006d822c82b2200d701850035c2d7c00d706830035c2d8400d70a810035c2a4c00d709730035c0d1c00d703db0035c288c00d705870035c14ec00d7006b0036c152400db06a50036c06dc00db03c90036c2b2400db05850036c2ddc00db01110036c1bbc00db01c70036c02fc00db07ff0036c1b4400db016300aa401ae030a006b85ba801ae1446006b82c3801ae07b6006b829d801ae12e6006b81a5801ae0b2a006b829e801ae07ea006b82d4801ae16be006b8035801b616ce006d80e7801b609f2006d8049801b603c6006d8369801b6007e03b68035c2dd400d701130035c288c00d705870035c048400d7006b0036c01b40117006f0045c0644011706ad0045c29fc011706d50045c1f7c011703a30045c2a0c1231) (ReplayFast.packedGroup 3 0x5870026c14ec009b03650026c277c009b0a010026c0e84009b039f0026c2a54009b0b5f0026c2d54009b04d90026c1254009b04930026c0894009b05a90026c19e4009b03f50026c1e3c009b06110026c23fc009b06cb0026c1b44009b0aef0026c163c009b0a730026c2c940b55003f80c2800fe16ea003f8511800fe0b0e003f8022800fe0a76003f800f800fe0026003f8017800fe0ade003f8198800fe0036003f84ef800fe0066003f82cc800fe0606003f817e800fe0612003f8500800fe0742003f819c800fe0052003f8000800fe13ce003f8005800fe06b6003f85af800fe0b46003f82ce800fe1632003f8024800fe11be003f82aa800fe0096003f8026800fe0292003f85bb800fe0da6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f8184800fe1402003f81d0800fe073e003f819c800fe0052003f81cc800fe0002003f84f3800fe0016003f81ad800fe1446003f82c3800fe0a76003f8026800fe0b46003f8024800fe007e005582ce8015611be005580c8801561632005582aa801560b2a005585b28015607d600558046801560d76005580be8248a009b01850026c288c009b) (ReplayFast.packedGroup 1 0x3f80c2800fe16ea003f8022800fe003e003f8009800fe005e003f82b7800fe0662003f800d800fe13be003f8019800fe0b32))))
def a15 : List (Nat × Nat) := [(23,0x3110104068021), (25,0x3110694068021), (31,0x188829c0e406700d005e021), (34,0x6220670138068021), (35,0xd986942fc101078839018207f03701900bc02f), (36,0x6803041680b3058028013e091), (37,0x155029c0e006703300e206e030017809e00e), (38,0x188829c0fe070034019c0b50580280122071037013c08002f), (53,0xddc62207e03801980c905e02d0140091047822409e047)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418216801060b360041827b8010606d2004181ad801061446004182c380106152a004185af8010600820055802a8018615560061818480186067e006185368018612c2006184738018611ca006184788018614d6006180d180186034a0061808d80186021e0061836d80186134a090a802ac000400ab0b57002ac16a400ab03f5002ac0e8400ab0579002ac0e7c00ab0083002ac24ac00ab0451002ac171400ab04db002ac166400ab059b002ac0da400ab035b002ac169400ab059f002ac2c6c00ab0a23002ac161c00ab0a95002ac2d7c00ab05dd002ac17f400ab0a8b002ac2b0c00ab053b002ac148c00ab08ff002ac1b2c00ab086d002ac163c00ab0a73002ac293c00ab02ab002ac16ac00ab01cf002ac0ba400ab0681002ac1a7400ab01bf002ac2b2400ab0733002ac11b40d1d004180008010609b6004182cc80106073e004181d0801060106004182bc80106124a004180948010616ae004182d48010607ea0041829e8010607f20041829380106125600418228801060b8a004182cd8010609ee004181b48010606b600418511801060b0e0041854a8010616be004183b3801060672004181318010605ce004185558010600360041834d80106144a004182fe801060c22004185458010604a20041829d801060a4a004184368292a00170b750005c0004001704db0005c0e84001705790005c0e7c001700830005c248c00170b630005c2a5400170b570005c16a4001709250005c21c4001705990005c245c001701290005c0fd40017053d0005c0fe4001705270005c0fec0017092b0005c1144001705c50005c166c001704f70005c0da40017035b0005c041c001700dd0005c058c0017019d0005c1ddc001706bb0005c0e540017000b0020c1d9c008303390020c00cc008309610020c05a4008301670020c2084008304390020c05fc008306b70020c29ac008305410020c05d400830a4b0020c00fc00830b670020c098c008302e7030f400fe1256003f808e800fe02aa003f8038800fe1236003f8545800fe04ba0a248019c2dd4006700010019c136c0067059b0019c2d5c006705a90019c0fd40067053d0019c0fe4006705270019c1d9c006703390019c0e7c006704510019c1714006704f70019c0e84006705990019c0da40067035b0019c288c006705870019c2d7c00670aa30019c177400670a8b0019c14ec0067001b0019c2d9c006700710019c23ac0067097b0019c1b4c006700510019c0d74006700290019c13ec0067004102a4400a604820029816d819ca00370aa3000dc0b9c15bd000b85ba8002e0002000b826d8002e0742000b82bc8002e073e000b80418002e1246000b85b18002e124a000b82cc8002e122e000b80948002e152a000b85ab8002e0b52000b84388002e033a000b835d8002e072a000b81fa8002e0eee000b806e8002e020e000b829e8002e07f2000b82938002e1256000b82cd8002e09ee000b81b48002e06b6000b82d28002e0b3e000b858d8002e1446000b82c38002e16be000b84788002e02f6000b83b28002e1192000b84108002e067e000b82198002e1546000b835b8002e0bba000b82fe8002e0706000b807d8002e1516000b846f8002e1586000b82f48002e0b56000b829d8002e054a000b83978002e06aa000b84508002e112e000b85648002e0b06000b834e8002e080e000b80e78002e12f60b668000c061400030b750000c2d7c0003000b0000c004c000303990000c006c0003001f0000c00a40003002f0000c15bc00030a010000c0cfc000303390000c0cc40003039f0000c0e84000300610000c277c0003003f0000c0674000300010019c00dc006704d90019c0894006705270019c158c006709050019c1f7c0ecd000180c28000600260001800d80006003e0001801480006005e000182b7800060662000180308000613be0001801f80006033a00018022800060066000182cc80006061200018500800060742000180008015613ce005580058015606b6005582d1801560092005582ce8015611be0055858c81552008b0b750022c0614008b03390022c0cfc008b03990022c1654008b0b650022c0fa4008b03eb0022c1af4008b06bb0022c05a4008b017b040b400fe030a003f8111800fe1446003f82c3800fe00aa003f8545800fe00c2003f8022800fe0a76003f800f800fe0026003f8017800fe0ade003f8198800fe0036003f84ef800fe0066003f82cc800fe0606003f817e800fe0612003f8500800fe0742003f8469800fe0b8a003f819c800fe067e003f8014800fe0002003f84f3800fe0016003f81ad800fe16be003f801f801a6009a006982d1801a616d200698024801a60b3a0069846f801a61632006982aa801a60b2e006982ca801a60096006981fd801a614e200698032801a6079200698148801a615aa0069859a801a616e206128032c061400cb0b770032c1b2c00cb06d10032c21a400cb00bd02a04018e16ea006382ca8018e0d76006380638018e02fa09228030c015400c30a8b0030c007c00c300130030c00cc00c305990030c0bd400c303090030c00bc00c3056f0030c0cc400c303390030c280400c300290030c006c00c303990030c000400c309e70030c002c00c3035b0030c288c00c305870030c2d7c00c30aed0030c28f400c308df0030c15a400c3005b0030c168c00c30a710030c293c00c30afb0030c281c00c3059d0030c2d9c00c30a270030c152400c30b190030c235c00c305550030c0f4c00c303c90030c025400c3015b029b4016e1402005b81d08016e073e005b826c8016e092a005b82498016e044a005b8308819e200ab001f002ac004c00ab0033002ac166400ab02f5002ac0c2400ab002f002ac280400ab03a1002ac15bc00ab001b002ac000400ab09e7002ac002c00ab035b002ac169400ab059f002ac2c6c00ab0b5f002ac2b2c00ab0683002ac01d400ab0477002ac11d400ab0b55002ac125400ab0493002ac16a400ab0679002ac0fd400ab026d002ac14f400ab08df002ac240c0b29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaa30034c177400d305fd0034c2a2c00d308df0034c2acc00d30ac30034c14ec00d300710034c148c00d308ff0034c1b2c00d3058f0034c29cc00d302ab0034c0b6400d305ab0034c2a6400d30ad502a44018616ea00618478801860346006180d280186104a00618376801861042006180808018602d206ea802ac2dd400ab033f002ac0ce400ab0961002ac1f5c00ab08f1002ac048400ab01a3002ac069400ab0825002ac1bb400ab0821002ac040400ab016903754010616ea004180008010609b6004181d0801060af2004181cf801060106004185b1801060b3200418492801060252004185ab801060b52004181fa801060a7a004181fc80106125600418228801060b8a00418215801060862) (ReplayFast.packedGroup 2 0xd300010034c136c00d303a10034c15e400d3039f0034c020c00d30b630034c2d5c00d305a90034c0fd400d3092b0034c114400d305c50034c10ac00d3042f0034c10b400d3059b0034c13dc00d305990034c0da400d3035b0034c169400d3059f0034c2c6c00d30a230034c161c00d30a950034c2d7c00d3))))
def a16 : List (Nat × Nat) := [(0,0x1888068021), (5,0x6220d9853c1fc0e00670304160021), (13,0x8003f41f20f105a02cc1600ad05002100f8040), (20,0x3e41e20c105802a414c0a4), (25,0xc441b309703e41820b003e01b809e021), (31,0x1b30b804001fa0c105a02c014008003881b80d006502000e806c02d), (32,0x188836614e07f03041600ad030817809e021), (34,0xbf04041e20e006081b80c005e), (42,0x1ac4366101078830410007f03a01c40dc06102f015007803a01c00d805a021), (45,0x3f816a0b0057028013c040), (48,0xd6208003f81f40f207403701b00c205e02a00f0070021), (49,0x6cc2fc0e004001fc0fa07103701800bc01f), (50,0xe84717377155029c0e507003380e206e02f013c09200e), (52,0x6220d985382000f906082c00dc06102f013c05a021)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb5f0006c0104001b00690006c0374001b01630006c0674001b00db0006c1ddc001b06bb0006c00fc001b07650006c2a8c001b00330006c0034007705dd001dc17f40077017b001dc1b9400770a8b001dc237c00770821001dc00ec00a3097b0028c1cbc00a300510275400fe16ea003f835d800fe0a7a003f81fc800fe0a4e003f81cf800fe08a2003f82e2800fe11e2003f80b4800fe02ce003f83b3800fe1042003f80bf800fe14d6003f8087800fa001b0b750006c0004001b04db0006c1664001b007b0006c04a4001b0b570006c16a4001b03f50006c14f4001b03f90006c0e84001b05790006c0e7c001b00830006c24ac001b04510006c1714001b042b0006c10bc001b042d0006c166c001b04f70006c0da4001b035b0006c288c001b05870006c2d7c001b0aa30006c00cc001b05dd0006c0484001b01790006c2a2c001b06df0006c1da4001b06d30006c23ac001b000d0036c29ac00db035d0036c2a9400db002902a4401a600020069826d801a60b360069827b801a60742006982bc801a6073e00698041801a61256006985ab801a60b52006981fa801a60a7a006981fc801a60a4e00698492801a6068600698020801a60b3200698094801a608a2006982e2801a60862006981b4801a606b600698511801a60b0e0069854a801a616be0069847f801a611ce00698472801a60d9600698368801a610da006982c7801a614d600698539801a6054e0069808e801a60b560069849c801a600c200698597801a600f600698034801b60eca006d8551801b60576006d816c801b60bba006d852f801b60c5e006d8288801b6114a006d82728185200d30b750034c136c00d305990034c04a400d30b570034c16a400d303f50034c0e8400d305790034c0e7c00d300830034c24ac00d3042b0034c043c00d301550034c05dc00d301a10034c242c00d309a5035d40186069e0b2c8020c0004008304db0020c1664008301290020c166c0083035b0020c288c008305870020c217c008305290020c2af411bd000b854a8002e0002000b85ab8002e0b52000b81cf8002e0742000b80418002e0af2000b84928002e10e2000b826d8002e0b32000b848b8002e0252000b81fa8002e0a7a000b81fc8002e0a4e000b84958002e0856000b82188002e085a000b82cd8002e09ee000b81ad8002e1446000b82c38002e1246000b85b18002e0016004180208018616ce0061802a8018600c20069842f801a60a520069855e8237a00c30b750030c000400c303a10030c15e400c3039f0030c020c00c304db0030c166400c301290030c2a5400c3059b0030c10b400c304310030c10ac00c30b570030c16a400c303f50030c2d8c00c300550030c01a400c309610030c14f400c303f90030c149c00c3092b0030c114400c305c50030c13dc00c303690030c0d6c00c30a230030c161c00c308e70030c239400c30a6b0030c043c00c3011d0030c018400db07670036c00fc00db01770036c068400db090b0036c26940d75) (ReplayFast.packedGroup 4 0x3f0019c0164006706d90019c1b4c006700510019c0104006707670019c00cc00d3019d0034c098c00d302e70034c258400d307770034c1aec00d301670034c0e5400d3044d0034c150400d30503030f4016609ee005981d0801661456005981228246a00a30b750028c2a5400a30a230028c161c00a3053b0028c00fc00a306d90028c1b4c00a300410028c067400a307770028c1aec00a3080b0028c05e400a308210028c1cbc00a304070028c282c00a30059034b401060d960041836880106081600418201813ea007f0b75001fc0374007f0191001fc1d3c007f06d1001fc1ddc007f04350410400ee003607668006c06a4001b01ab0006c1d9c001b001b03b24002600020009826d800260b36000981a1800260b32000981cf80026074200098041800260af200098492800260252000985ab800260b52000981fa800260a7a000981fc800260a4e0009821780026085a0009827b8002606d2000981ad8002616be0009800680026028e0009809c800260352000980d5800260ece000983b280026154600098019800260bba0009852f8002600de000981568002605420009836f80026165e00098004816aa001b0b750006c0004001b04db0006c166c001b03430006c0e1c001b05990006c0e7c001b03a10006c020c001b05790006c2494001b01290006c2d5c001b05a90006c0fd4001b053d0006c0fe4001b05270006c24ac001b04f70006c104c001b040f0006c0da4001b035b0006c2a54001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3848b8000e16ae000382d48000e07ea000384958000e08a2000382e28000e0856000382178000e1446000382c38000e152a0003859c8000e01d6000381c48000e055a000381538000e154e000385978000e0006058e8004c2dd40013039f0004c0004001303a10004c020c001305790004c245c00130b570004c16a4001303f50004c14f4001303f90004c149c001303fb0004c24ac001304510004c1714001304310004c136c0013059b0004c13dc001305990004c104c001303690004c0d6c00130a230004c161c00130a950004c2d7c001309250004c04a4001308710004c002c001303430004c0024001b0b670006c2aac001b05dd0006c17f4001b0a8b0006c237c001b053b0006c00340067) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa950005c0e240017086d0005c2a9c001700dd0005c036c001707310005c1d4400170aa1027d4000e0002000381d08000e0af2000381cf8000e0106000381b48000e06b6000385af8000e09b6000382cd8000e09ee000380048000e0662000382fc8000e1546000384b08000e0b32000385548000e0a92000380898000e1556000385b38000e09e2) (ReplayFast.packedGroup 0 0x5c13c40017))))))
def a17 : List (Nat × Nat) := [(1,0x18883660e10670304160080037017804200e), (4,0x18883660fe0670304160021), (5,0x7423589888aa80e506702000e206e03401780a004f01f00f007002f01680a404800e), (29,0x3a084001f20f105a02cc1600ad05002100f8040), (31,0xd6212f04001fc0dc05e02a014009e00e), (32,0x5540a701b80bc05002780ac04e00e), (48,0x8003841a00cd06483041680b00500244108048)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1479 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1479 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1479 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1479 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1479 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1479 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1479 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1479 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1479 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1479 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1479 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1479 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1479 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1479 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1479 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1479 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1479 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1479 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1479 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1479 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1479 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1479 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1479 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1479 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1479 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1479 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1479 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1479 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1479 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1479 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1479 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1479 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1479 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1479 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1479 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1479 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1479 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1479 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1479 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1479 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1479 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1479 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1479 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1479 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1479 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1479 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1479 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1479 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1479 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1479 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1479 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1479 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1479 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1479 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1479 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1479 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1479 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1479 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1479 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1479 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1479 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 27, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1479 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3931) : outRef i%2≠0 → outRef i/2<1479 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
  · by_cases he0_15 : i<960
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
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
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
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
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
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
      · by_cases he23_27 : i<1728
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
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
  · by_cases he31_46 : i<2944
    · by_cases he31_38 : i<2432
      · by_cases he31_34 : i<2176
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
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
      · by_cases he38_42 : i<2688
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
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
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
    · by_cases he46_54 : i<3456
      · by_cases he46_50 : i<3200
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
            · have h := routePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3931 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3931 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3931 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3931 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3931 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3931 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3931 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3931 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3931 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3931 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3931 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3931 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3931 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3931 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3931 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3931 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3931 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3931 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3931 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3931 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3931 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3931 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3931 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 7, newAt (1472+i.val)<3931 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1479) : newAt i<3931 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
