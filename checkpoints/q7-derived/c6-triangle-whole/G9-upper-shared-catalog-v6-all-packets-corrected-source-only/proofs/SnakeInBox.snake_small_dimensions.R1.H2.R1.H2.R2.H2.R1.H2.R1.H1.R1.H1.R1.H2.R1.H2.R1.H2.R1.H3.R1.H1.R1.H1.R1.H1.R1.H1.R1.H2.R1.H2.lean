import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xaf45600b085ca0b2460f15542ba15505bf0afc5be3cc4f223bf8efd134c13e13484cf040058e03f058d3bf04cb02d04ca13084fe01b04fd13242b30ccc2910df82980cc437c03e83620d6c35903d0065018c2ed017c0a204d813a04d413104c00de03740dc02b40ac02a40a80110043 else 0x3d082483c0c10a04241061f387cd3c080721e3c78e3d2c7813cfcf343c94f133c0446411a06150fa06170fa46a818643ea1ab06e91a9c385174c3801b9838317386ea1b9436b1658660165465e1650f490cf05650cd86a40ce05631ab46a30c00509141c65a1418f483c80f0c3bdc2cc) else (if page < 3 then 0x188462c209062718a45d917605df1fe05db1fd48e1177890815a856f1f247c623788f13de8f753dbcf653d70f553c5cf051040412103c4110e2438d0e207f422607f20d143401f148821f04f4c0b6c2d50b507bf0b602d71fbc2d21eec7ba0b682d9203c2d31ef47bc0b587ed1fb0f64 else (if page < 4 then 0x1d687611d948ca1d989923e28f893e1cf843df8f793da4f473cf0f1b3c24f863e0cf683c2070022946ec1bb86f0227c90d3e14f823dc4f673d3c6b51adc8871ae08861ae888923dcf4e19ecf813decf763dc0f663d10f393ca8f0618d863b18e483c20dc83823f090f187c628188062a else 0x3684bc92ee8d2b2ef4d5d349cbc035d4d2a356cb1933d8b182c5ccf233c0b1633b8d453518d433504add3500aa933b4aa833acce93398ce42980d112974d082970d0733a0b9f2fa0a532a48a902a3cb672c30b0a2c24ac72b08ac12b00a9d2a68a9928d8a353d407571d7c7591d80764))) else (if page < 8 then (if page < 6 then 0x39c4b1f2ba8ae639b4aaf2ac0e3b394ca633934e4c1dac7671da076c1db476f1dd076a1db87703834de435f8c7e3600dd535f4d7f3838c5f3594c5a3700c5e3164df73584dfd37d8db03104d4936b8dad307cd343064d2f36f0c1d3060dd034c4dcf36a4bf93450da6344cda5369c665 else (if page < 7 then 0x24fc93b24f893d24f094d2544956365894e254c959253c95b255cd973b74950255495c256095a3ba8d86362ce903b9cd6835b0e873a14ee23b78d3634ece6a34e0ece34e4e693b58eb03aecc633188e833accc26399cc242f60bd22f44e632f54bd42f5cbd63a24e6139f0b8d2e24e51 else 0x225488a212c8291fe87da1f2c79f1e2472b1c146f21b4c6bb1938630178c59b15d8510120438e0d1c3070b78252052410c02f407838b4e313b18e323b1ceed38ccec83b28e253b0ce103844ebc3810e033814ee6379cde837aceb43760eab3764ddb3aa8ddd3ab8edb3708dc43b4cd8f)) else (if page < 9 then 0x25986df1b746da1b5c6d61b546d41a7869b1a5868e1a3468c1a205a012c04ae25a087a129049e16cc3c00ef83bc0eec3b80ed83b10eb83ad0ea43a80e8439d0e6c3c70e6826109746e01a7ca160f10661367065233884c126dc9ae2688996265097b2494916243890323e08d222c48a7 else (if page < 10 then 0x2b3cace2b24ac62afca622934a4a291ca3a28cca172848a102b70a5b28f8a0f198c7d9242c50e23d48f21e2036f226c899225c79b1e68304220c881195849f12684990e1837f0df41390d6833e0cc82f102b838a0e083420cdc0f903c40ec036c0640158053013004d3e9cfa63e84997 else 0x2940a7c26e0dc62d44452375000138dc9d73538e783540e773b94d4f39d8ee33b84d1b3964eda3468e583b5ced53374cdc3b60cdb3b40ecd3000ea83958ea73954ea533ecda4368cda23360cd73354c602c54b143160c562c48c383080aa52a90c162a88bea2f9cc5c306cc0e2b8cad2)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x27b45592510ccf2770a2e3714a022574a0c08b8fa827689d93a2cc92324496d3a30ec227cca0027acdb925b021627d80272d803bd27b03a41dd8b6129e8ccd32e0cbc32f8cd124c86bc34a0cd3334054c32f47770240ca32a8031e329008e3400e08366c6641aa8cd234cc9391a00a3d else (if page < 13 then 0xa34e2a1d5086c3e4c03103389713bc077a367465138f0e42390c422040442d1d4c9e427889fc36d8db724b892d2734b5836e0aed08a892c33089313304a7e2e70c0326f017011a821a0a10aee347c3e31b88a7604a0aec152c54e0c7c059378456c23a8fa30f04b0224c02400f249d8 else 0x3028c0c286ca2d35e0b9334fc3091230854160c4f20bac2e9045408a035003d257c96023b08eb23548d326a88dc0e5c3980e64497125831d0de832d3e907ea3e7cfa01a84f9e1b8cf9d179066d3e705e519b0f9b1520f9a16d4f993e5cf953e58eec25088c12308862202c7b71a8866e)) else (if page < 15 then 0x2be865328c4b592d48002348ca882bf8b032c04aef29b0cb61620d5804b0de03410d562d54d013880e1c2f80a7f2f7cca53298ca7377cde2378ce0932a0af430a4e1e3830e0a3ae473f2e44eaf31b04f831acd3c1d2874e1d4474c2be4cdf38a4e283018c853680d791e10dcc3a84c0b else (if page < 16 then 0x25809805c82df1c4c7161c6445720ac45c1158124043c07c26e82e119a84b502446691a2c8b41afce1f3b14b2c2a08c9f3a08a692d5cdff29007483924b64031cd3d2bdcec13874c2b3138c4c2f78be130b8c4d29c4a6d31b4b95312cce01d2474b29e0cde2bfce392a14b632a18ae5 else 0x27a89a82828b5d36c833b26f4a32177009a03c8c7631dc4e32d50c5536a0a0527bca0b27c098b2818c1a2964af21ecc09301ec3211bd86c11b1043b09947a000b402b120843f111843918c84b604708a11bdc6f91be08a907984ea04741ca1a4820007fc2021de434a05e816d0200079))) else (if page < 20 then (if page < 18 then 0x7ac40727f49fe070881211cc4751b7015b059cccc276c99f2640435058053c1cdc92631a48b51cf00e7273016207900e80a381c3111c2ab27389b9112c1fb32dc9a715107a107607ff059814c07cc9c40a20289274c9cf2c9c2f405d01e928240a11ff033a14209f731289d027ec9d1 else (if page < 19 then 0x250458b3744bc51154bbe057846b1840bad0b3cb4d32301563634afb098811e2cf8b423724b280448a722a2cecb077851c1bd051e2110480331cdb1235c81e1090cc61ad01ab06b41b906e881611b4182077019e20449831c3461a170cef5268416525cc472067062b1c2c46f0f7818f else 0x10382c4171445113b0c7d0aa04490aa43b70e403950eb086111201a011307f11bd43a32194b882180c7137f8376112868306d8b302f0cd81067418c36b01d92d6c612239c9112d40b2e29687152634d8e2f1039e0e943931c303ab191452c1674e2c23fc685325cc981064df42a10405)) else (if page < 21 then 0x244c72809403aa091486b219c1e01174249081ced41a28d8410345d12d3045a0e3c1bf20a044f0f60190093424e061c3920604bc206441500ed439c168871f17509240ff4720330cd053b30ce32f341920f4cbb6095486a09103940e5815a2e90bc733dcbaf2db4a6f304c19f068c42c else (if page < 22 then 0xb3892f0c803ca26fca04371c681121096925acf8c1a084b3128c4b43364b0d0d4835421988a233ccd4c3120c362280e723a00e733a74e9f3148abc2af4ae939b0e74313cc503800def37c0eac39d4ea03a8ce02380470e24608db20a89b10878b2f082024c09047111c2047f26bc718 else 0x3eb020607c48e60f1818008149fa18783bf07889040ee83a224ac626023092a36d03b30f2074f331481f)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x970752339076933506b6115c1f125e84620b6c1f70f4016a0af100e28f0d0c117c6ae198d00e1ed4d2906d0630191048529001b014904d328684840af4a5905942c331783ec0ed43d906e81a91b4815b2f681931abc8a21ab0a5702043b40eb044104d428b00001520f3c3ce0ad40ac else 0xf84a081c7445a317c65911703bf02301711ad020e0f883ae1ad4c7639fd00e40383ad287cbb812d41c51934a4c1e403f828083a22d886be40387422ff4a1710fca4d0aa4cfe06189692828733096049a12309641d4c6ad309c32d061cd2310b49900e844561ae0b9918d06b12e00b82) else (if page < 3 then 0x40381fe292814b128900e19684a11748a1e243c08d19486993fe0d41249c4ca1e78ea240388b82ed900e0684e0738bd00e403900e403900e27b500e403900e403900e4038776389d00e1e9d00e3c9ca9a403889f403900e403900e287100e1148a0d350c2e4116c4183854d8f282c651 else (if page < 4 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e0ef100e403900e403900e403900e403900e403900e292d00e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else 0x403900e403900e403900e403900e403900e403900e403900e403900e296100e403900e4038975403900e403900e1de100e403900e403900e403900e403900e403900e403900e403900e4038743403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e))) else (if page < 8 then (if page < 6 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4038cf625d900e13ed00e403900e403900e403900e057100e403900e40384fc403896e403900e403900e403900e0b6900e else (if page < 7 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4038965403900e403900e403900e403900e403900e4038b44403900e4038cb0403900e403900e403900e403900e403900e403900e403900e403900e else 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e4038bb3403900e403900e403900e403900e4038b83403900e403900e403900e403900e403900e403900e)) else (if page < 9 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else (if page < 10 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else (if page < 13 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e)) else (if page < 15 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else (if page < 16 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e))) else (if page < 20 then (if page < 18 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else (if page < 19 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e)) else (if page < 21 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else (if page < 22 then 0x403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e else 0x100e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e403900e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0xe2031014804788104062029e203101680478810406202de203101780478810406202fe203101780a7101780a40230406202f014f101880bc05b880bc05a0118203101780b65e12d9784a65e111968447680c405a025c405a025006fa0310168097101680ac04bac05e02b005eb01780b4057780b405600bec05e02d015ca4223a4062029012e20290128027901880a404b880a404e025ce02f014809ef014809c00fb80bc052027ca02d014809708104042011c2041010806608084032011c204101080760808403a011c202100f80670808403e01db603b00d802ed80ec03e01bb603b00e806ed807c03a01bf807403600bae03700b801eb807c02e007ae01f00c805fe01900b801e200f00680268813402200d9a02d00e8036680b402200d9a01d0088036d00e804401b3402200d005da011006802fa011006802e8812402200992029008802648064022009a4032011004c9008802400f48044012007,0xaf00ac20a940a660a380a0a09dc09ae09810953092508f808ca08b4089e088808720844081707ea07bd078f07610734070706f106c306960669063c060e05e105b405860558052a04fc04ce04a004720444041603e803ba038c03600332030402d602aa027e0250022201f401c60199016b013e011200e400b60088005b002d0000) else (0xa784be7812c08e00fa684475813c09600bb604f025802e7813409600bd604f026812ed813c09a04ba484467812408e007ce04f024811eb813c092047a284cf28134092045a084be8212da084a68211fa0844704082039010e0810407e021fe03f01b80bff01b80bc03ffc07e03b017fe03b017807ff80fc076037fe04101f80be080fc05e01ffe04101f80dff810407e03b8203f01d80dfe810407a01dfa04101e80b6080f405a01dfa04101e80ee080f407601d8203d01d80b7f81ec07e03b8203f01e80efd80ec06601bf603b01980afd80fc076033fc076033015fb01e80ec067e80ec06602b9c84cfc8104072019f204101c80a6080e4052019f204101c80de080e406e0198203901b80a7f81dc07e0378203f01c80dfb80dc066017ee037019809ff01b80cc04fdc072037019f2037019809e6613199849e6611b99842788104062011,0xa2c0a1609e809d209a409760948091a08ec08d608a8087a084c0836080807f207dc07c607b0079a076b073c070e06e106b306860658062a05fc05ce05a005720544051604e804ba048c045e0430040203d403a60378034b031d02f002da02ac027e0250022201f401c60198016a013c010e00e100b300860070005a0044002e0000)) else (if page < 3 then (0xe206f02780bff81c40de02ffe071037813f881bc0ce02fe206f03580bfe81b409a02de206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da065e206d03580b7e81c40da06bf206902480a7c81c40d2029f20710348127881a40ca049f20710348197c81c40d2067b0853ec214db08526c2141b084eec2137b0847ec2111fe05f02b807ff817c0b601fc205f02b807f0817c0b601ffa05d0268077e81840ba01dc205d0268077e81840ba04dfa06102e816f081740b604df206102c806708164092019f206102c8127c81840b2057c205902b8126a2133e2061028804788144092011c20510248047881840a2049e205102680470814409a011e2061028813688134092011e205102681270814409a049e205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781369e141,0xa900a620a340a0609d809aa097c094e092008f208c408960868083a080c07de07b007820754072606f806e206cc06b606a0068a0674065e0648061a05ec05be059005620534050604d804aa047c044e042003f203c4039603800352032402f602c8029a026c023e021001e201b401860158012a00fc00ce00a00072004400160000) else (if page < 4 then (0x10207f0308106040fe071020c081fc0f20418103f81e40c30207f03e8106040fe07d03cdfc2fb7f0bcdfc2e37f0b0dfc29f7f0a6dfc2837f097dfc25b7f08fdfc2237d0b8df42c37d0a0df4223f40f605d01efd03d81d40bbec0d605b01dff03d816c077fc0f606b01dff03e81ec0b7fc0fa07b035de42e3790b0de4293790a0ddc267dc0ce05701bff03b815c06ffc0ee06702bf903b819c06fe40ee06702bff03c81dc06ffc0f207702bff03c81dc0cf75099f903a819406b710b0dc429f710a6dc4293710a0dc425f71096dc425371088dc010007103701b00d00500185c01e008003881b80d80680185c01e008003881b80d80500187882040e2051f103881a40a3e20710368147c40e206f034f881c40de06dde06702780bff81bc0ce02fde06b02780bff81bc0d602f,0x95d092e08ff08d008a108720843082d0817080107eb07d507bf07a90793077d07670751073b0725070f06f906cb069d066f0641061305e505b705a1058b0575055f0549051b04ed04bf049104630435040703d903c30395037f03690353033d0327031102fb02e502cf026b020701a301740145011600e700b8008a005c002e0000) else (0x5d82dc16a0b3f106082c4123e20b10548247c41820b1054f882c415a091f106082c415be20b105682a7c41620af048f883041620aff105882bc153e20b105782b7b415a0a5046f682f415a0a5bd056829411b620ad0528236f41620ad052f682b41560a5ad055829411b620ad0558296fc1760af055f582ec15e0abeb05d82b4157d60af05682aebc15a0ab045dd82bc15a0abe90548294113d20b90548296e41520a5044f482c41520a5b905882a414bd20a90538296c41520a7052f382bc14e087e705b82bc14f6e0a9053821f9c15e0a9053d782a414e087b705782a414fca0ad05482970414209d048eb82dc132097d704c825c10f6209104682268412208d044c8823c11a089a104f824411f9a0ad04882373413a091046d6827412208dcd05682341179a091046822eb412208d045ce824411a08bc90548244113920990488226a4132091044e48244112087a9048822410f81099c081c40c20418103c81c40830207d0308106040fa071020c081f40f2041,0xba70b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad047e044f042003f103c2039303640335030602d702a80279024a021b01ec01bd018e015f0130010100eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0xdf068833c197da0cd0628237ac19e0cb045e7833419608beb0678334197d20c90628227641920c7044f4832418e0c5e706b833c18f9e0c9063821f9c19e0c9063eb833c1920c7808304142041c10588284083820b90508107041720b1020e082f4162041c105e82e40830106082fc083820bf05081070417e0b1020e082fc17204180830417e0bdc105f82f4173fe0bf05b82befc16e0af04fff82fc1760afff06082fc16f820bf05b82bf0417e0bb057c041fa0c105efe830417a09dfd06082f415b820bd0568277f41820bd05afe82f417609dbd05d82b413bfa0c105e82ef0417a0bb056ff83ec17e0bbc105f82f4177f60bf05d82cefc1760b304ddf82ec1660abfb05e82ec1677e0bd05d82cfe41820b904cfc83041720a9c105c82a4133f20b905a82a7e41820b905afc82e416e099b905b82a4133f20c105c82df041720b7054e082fc1720b7f705f82dc1677e0b7059825efc16e0b3053fb82e416e0b3b905b82cc14f7e0b905b82cefc1760b7059db82d4166033,0xbc40b950b660b370b080ad90aaa0a7b0a4c0a1d09ee09bf099009600931090208d308a408750845081607e707b807880759072a06fb06cc069d066e063f060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x4001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e1e20d105881c6020f105881c6020f106881c6020f106882c7c41d20b1038f883a41a20718083c41d2071f107682c40e30107883b40e3e20ed07481c7c41da0e9058c041e20ed074f883bc162071f107783440e30107883bc0e3e20ef07481c7c41de0ed038c041fe0f1077f883bc19e0afff07883bc15ffe0f1077833e020fd07883b7c41da0cd056fe83c41da0adfd07883b419be20ed0758337f41e20ed075c041f20f1074f883a41920a9f907883a4153f20f10748327c41d20e5054fc83c41d20e5f1074839c153e20e90738327e41e20e9073f0837c1ba0d98083f41c20ddfd06e833413bc20dd0668277f41c20dd066c041f20e106cfc83841b2099f90708364193c20d906b8267c41c20d1048f88344192091e10688324123e20e10688327c41a20cd048f0834419a091f1068833c123c20d10678247c41c20d1067f8834419e0c9f1068833c19bbe0cf065823f3c1960c7047ef833c1960c7,0xc930c3c0be60b8f0b380ae10ab20a820a520a2209f309c4099409650935090608d708a708780849081907ea07bb078b075c072d06fe06ce069f06700641061205e305b305840555052604f704c80499046a043b040c03dc03ad037e034f031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1b2059d702be881473c09f9a04dcb025e481271c08f8a045bf01fde80f6ec07772039b701bd880c6bc05f5a02dab015d480a69c04f420219d00ecc80665c02f220118f007c680362c0171200987003c041e20e1060c041f20f1060c041f20f1070c041fa0f1060c041fa0f1070c041fa0f9078c041fe0f1060c041fe0f1070c041fe0fd070ff83ec1ee0bfff07d83dc1bffa0f506e82f7f41ea0ed05efe83d41da0ddff07d83ac177fa0fb07582effc1fa0fb05dff83f41f60ebf90748364173f20f506c82e7e41ea0e905cfc83d41d20d9f7073835c16ffe0f7073835fe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b82dffc1f20f706bff83e41ee0e7f907a839416bfa0f907a82d7f41f20f5072c001e20ee07603a01a00b0,0x8e508d008bb08a60891087c08670852083d0828081307fe07e907d407bf07aa07950780076b07560741072c0717070206ed06d806c306ae06990684066f063f060f05df05af057f054f051f04ef04bf049004610432040303d403a503760347031802e902ba028b025c022d01fe01cf01a001710142011300e400b5008600570000))) else (if page < 9 then (0x3f80fc073fe05d01f8075f00ba03c00eb8017406001d5d01540759c0ba02700eb3017404c01d6402e809003afe05b01f806df00b603c00db8016c06001b6702d809c036cc05b013006d900b602400dae816c03a01b5d02b007402cfe03f008fe00f0023a3039d1815720090023ae017008eb014602cfe04f01f803df809e03e007be013c07800f4f01cc03dc009e030007a780aa01ece04f013803d9809e026007b2013c04800f5d027807401eb604f00d803d5c09e017007ab013c02c00f54027805001ea304f007a7804601e9001180427812001e0085d02140756c08501b5182167810a01ef106082cc0e2041019ecc165b3019694149a5012404103fe07ffd03efd81efe40f3ee077ef037f681b7ac0d7d2069e7033f081877c0bfba05d,0x8fa08d808a9087a084b082907fa07cb079c076d073e070f06e006b1068206530624060205e005cb05b6059405720550052104f204c304a104720450042103f203c3039403650336030702d802b6029402720243022101ff01ea01c8017f01690153013d0127011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 10 then (0xab047822e6c11e08bcb046822eac11a08b8f046822f1c14e087c7047821e9c11e08797047821e9c1120878f044821e9410b1a08589042d1822e8c10f1608787042f3019fb035812fd81bc0d7bc0ce027ee06f033f7034819fa819408b7c0b601bf605f02dfb02e816ef81740b7dc0ae047be057023d902b805fb81640af7c0b2057e406a033cc0473808e5011dd01e8076e808403be808403b0807401b0807403764072019e4042019b201900be402e009aa01dd403b54033a8066b00d802e5803c017b007802fc01a00b9c02e0079c01e007b803c00f1c012007b003f16381f02377eb034eff03f00fc07c,0x75c073a071806f606d406b20690066e064c062a060805e605d105bc05a70592057d05680553053f051e04fd04dc04bb049a047904580437041603f503d403b30392037103500330031d030a02f702d602b50295027502550234021401f301d401c001ad01990186016601450126010800e800c800a900880077005f0047002f0000) else (0x1a00cf05802a4140091043f402e01600a90520222881140860425a82bf82d6f81600af055029811d6004001840b60580280083660bb05be9416bd00d8068032418c0c4af051024411e084eb06582afec1d60cbef07582afbc1d60cbfb07783afb41d60abed075832fec1da0ebef07683afbc1ce0a7ef073831fdc1de0e7e9073829fa41ce0c7f7074839fbc1d20e7eb051f3828fac1cfca0a3eb072f383977c1ae097f706f835f7c1ae0c7f706c835f641ae0c7df06c835fd416a0a5f505a82cef416a0b3b905a82cecc147560a3a5051ee82f413bba09d046de827411bba0a104ede828413b4209d046ee8274137b20b904cec826411372099044ec828413342099044ec826412f4209904bda8276d41333a099cb055822f2c11e08b,0x8e1088b0842081307ee07a5074e072b071506cc0690066e064c062a060805e605c405a20580055e053c051a04f804d604b404920470045b04460431041c040703f203d003ae038c036a03480326030402e202c0029e02890274025f023d021b01f901d701b501930171014f012d010b00e900c700a50083006e0059004400220000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x6230d203841420910425c010007103701b009a04901800a7d41e2075038f883b41cc0cd0516782bc14408f0427b832018e086c461b305ae941e20e906482b0144084d283c40e3c20dd06c8334168084aa804f00f803fa01c0f3c14409f0478212bc14409f0478213841be0cfe106f827f7c19e09ffc07a8390168074ff06f833ffc1c20dfb404e0260109c20c105a0284109820b40508244109f80f807a8390169f00f507202d00e955005e011007f082d014209f042554005001b841a00cf065031811d0007d03d01d80bc04f01f003dc20b405082441095209e037813c05e01ed983c4182041ee068033c1940c60477402c01520a60520223c41d40e9064828bc41da0e6056828bbc1c80cf057828bfc1de0e4057828bfc1de0e4067828a000f107703401600ad04681c2f008003c81d80d006102480e34a0ad054ff83c41de0e40517883bc1c80cf0516202d014f883bc1c80af0516941820419401a006002901300900110007083701ae0d00506b027812e089b5057f00e0062000f7070835c1a00a09402a00700300118023c41ca0b805a82c01520a68003f41e80ec06e02f37c1ae0be05c02dc165fc0c005f82cc15c09e019ecc076037ea07303901450007c83d01e20d805c02a7c41dc0ec070833c1820b003869406bdc0d00678328112087,0xf170ecb0e5a0e2b0def0db30d840d5f0d080ce50c9c0c6a0c520c160bda0bb80b960b740b380b160af40ac50a890a4d0a1109d509a30967094208f908950859081007e00797074e071206d6069a065e062205be055a053704fb04bf049f0463044003e9039f0370033e02f402aa0254020a01c1016b0148011900c2005f00490000) else (if page < 13 then (0x15f8120010d90690181b20d20103621a6c0a95f8aab55010c0840035540450210015b20d281d3641a507a66032018a044ba05b02d0167740b605980cb901900c5e40660317b41980c5b4c140060020007c03b01800a4041740ac01780ac0176982800c004000f806e030016808300081a00b405802a414409f0488212d014209f0488212000f507203841bc0d005a02801090107a83c41c80e105a4041fe0f507203841690007883b81c80d006682c01440840384001e20ee06803241600a204201c3b81c80be05b82c015e0a20470213b816e0b005782a811d0107f83d41e20e405a6802a414a0a0048823811955005e01f007ff83d41e20e406802d01600ad05102100e1fe0f1072038417c0b70517f83f41e20e406802c01440840384001fe0ee072037817c0b70517c83c416e0b00548298111b00b70548280132096048e94138098d806803301920c604402123c05e01f007c0340160074f02400c2041010d54027804401fa00b00500214021a00b0050024411c08cba21a505602a2d3018404201fafe0ba01d7c83841700a004c8258111a00cc05802b014009c048822010800cf106482c013209104702331102a0051a501680a6d300700314803401600a0049007801e000f907b03a01b00b8d2065014f4238b83940d4066ddc6b19e040807bf41d80e1068033418808c8003f41e20ee07203401600a204201c2aa013c05e00fd2839413c01ecf051024411e084,0x108910641041101e0ff90fe10faf0f7d0f5a0f370f080ed90eaa0e880e660e440dd10d950d220d0d0caa0c6e0bfd0bb30b690aeb0a7a0a0a09c10977092108ef0865080f079f073b06e5068f066c061605bf05830551051504cc049a0468044303ed0370031a02f502d202ad0256020c01eb01ac01940172011c009e006c003c0000) else (0x7003641ac0c804c7c03801b20c804c6402a01300890437303581900c70436082fc1680b3057f0030014209e0486582e81580abe406a03301900a803401100700313303901a80cc0640114cc0e405a02b0152fe0ea03d01b80d806b02500aac20e603b01b80d0067023009afe0d603b01780b0057023005ac20d603b01780b0057023005a8209c02e00f004001d00d0032c209802c00e004001900b00225e08a02500a803400e006002e9e086023009802c00e004001fb51d040e5d0c0e5d08e2e0ea07301a80cdd00e2a0ea07301a80cdd08e060ea07201a80c9d08e060e607201980c9dac1fc07ee2c6ed0720192e9169c14409e011007ad4828813c02200f5d0051027804401eba45a9051008ae8169c144022b5009c04c007003169813801cb4c09800c6ec362e5f06601334e197f4d19cf2f188416c036cbc623cbc62105d00eb391886fc82d015c0340175fb05a00d31117ef1102d015c0340176222fc82d0069880bf37e8ba20a80145fa2e9dfa2e882b00597e0ba3740b536a0ad7698affa40786900e1c08dda0e00306ef07001835883580ac054d3a0ce02765f06401231182d806d880168034,0xd530d170cdb0c9f0c630c270beb0bbc0b4d0b030ac60a6209fe099a093608d2086e080a07a607810769071d06d106850639061405e205960557051804e604b404750450042b041303ee03d603be038c03740342032a02eb02c602ae026f023d022501f301db01a901910179016101490133011d00eb00c60094006f004a00250000))) else (if page < 15 then (0x1d80bc05802b415408c9901c807403601a00cf1814c096047022010fdc0be05802bc15408eee05802bc1540a6047420050018008002400df00e907303901900a8e806c03401920c40446e034019a0ca0620233b01b80d00668328119d80dc068033418808cd0058028012208e0466802c012208e0460223901680ac0540294145d40ba05602ac11402afc07803b41c80cc0566602b013808d0450032000f907a03a01b00b8f607703a01ce0c60537e03b41d40e406602b3b817c0b0057829811ddc0be05802bc1540a68003fc1f40f607702fa000ff07b03b81bc0bef605f02e016e0a604b7402e01600a90530223d817c0b7059029812dc20de06e03601a00a08003841b80d80680282000e106f03601a00a0f907b03d01d00d805c4001f20f607a03601710007c83d81e80e805c4001fa0fa07603701790007083781b80d00506e02f014009d04d0233e81780bb05902a81350007f83e81ec0de05f4001fa0fa07a03b01790007e83e81e80dc05e4001fa0fa07a03b01b90005f02e016009d02070028413c09c04c0242000f907b03d01d00d8fe06002fc16c0ae04f7302d81500a7043009bf817e0ba05b02b813df40be05e02ec1640aa8002f01700b00500102000be05e02e01400408002f81780b80580102000be05e02c0140040ec05e02c015a0a40467602f01600ad0550292020fe07e03e01e00c08083f81f80f80700303e01720b605a02a0131820bf05a02cc13ffe0c105f82d0167fe0bf05a02cc15f440620190098045fe07b83981ac0b6fe07c03dc1cc0d6f806c8358190098,0x11fd11b4116a112110d8108f10450ffc0fb30f6a0f210ed80e8f0e460dfd0db40d6b0d220cd80c8f0c460bfd0bb40b6a0b200ad70a8e0a4509fc09b20968091f08d5088b084107f707ae0765071b06d10687063d05f305aa0560051704ce0485043c03f203a8035e031402cb0282023801ee01a50169012d00f100b40078003c0000) else (if page < 16 then (0x29006802c012408c0440045200d0058028012408c0088f017807c02000f805801d1e02f00f804001f00d005afc08003f81d80dc05e01f5f810007f03d01b80bc03ebf02000fe07a03b017807d6004001840bc05c0280082c008003081780b805802858010006102f01700b0020b002000c205e02c01400414c03601700a004d025003220050018008002200e0064400a00300100044018008ee05f02c015e0a604302126c07601f00dc06402600b5d01e807c03a81c80c80349401a007003001480980492803400e00600290120022e80f403c01d40e406401a4001780b80580280080036c002040fc07c03c01c00c17803c81d80e806802c00e3fc1ec0f1077038417dfe0fa07b03c41dc0e1f106482a414009104777839c1700b00548223fc1c20dc0680304141fa0f107083781b00cdd0058028012208b04478839c15e0aa054823bfc1fa0f606f0304177a00b005002441180878002f016e0b00500103b81bc0d0067832818ddc0de068033c19408e8d016807401c00d802be81dc0ec0758328155d80b005682a814808c8003fc1f40f6077037a000ff07d03b81bc0befa05f02f01760aa04d7e030017a0ba05a0273f017a0ba05a02b0139ec0b805b82c814c096f605f02e016e0b204b7d02f81780bb059026bf01800bd05a02b0139a00b0050024411c088d0058028012208c0447f030017e0ba057027b001620ae05602a0121800bd05d02d015809cf405e02e016a0b20525f02f01700b00500102000be05c02c0140040b805802a414c0a40447402e01600a90530293b01a00cd0650310119d80dc06803341940c4d8068032418c0c40447703781a00cf063023ba01a00c90630310111dc0de068033c18c08b,0x1386132f12d81281122a11d3117c112510ce107710200fc90f720f1b0ec40e6e0e170dc00d690d120cbb0c640c0d0bb60b6d0b240adb0a920a490a0009b7096e092508dc08920849080007b6076d072406da0690064705fe05b5056c052304da0491044803ff03b6036d032402db0292024801ff01b6016d012400db009200490000) else (0xd005a02bc15a0a20500244109fe0f1072038417c0bb05101fbfc1dc0e807382dc1600af0427f03dc1dc0e6068033c16c08ed986941fa0fa07603701780b4bc02000fe079034015c070019cd05a02881400910468224109e20ea07203401920c4044021fa11c0c1680a504201a80cc02da401e40d0057028013c092008a601b00b8050026803c0170007f83b81c80b7051027e000ff07703901760a204ffa82d81680b305281d404bfe0f105b82c015e0a60474001e20e106f033414009d8003e41e80e805f82dc167e20e405a02c415e0a50427202d01620af0528244109f20e106f03401820b40427883901680b105282441090007c839c1b00b705481e3c41c80c105a02c414a0848003e41ec0e806b82a4133dc0be05b82c015e09f043e802c015e0a20500244119d00cf06483101220870244a00d003801800a404c00888014006001100700300113802000e406c0340140062f808003e81d00d805c01e5e010007903b01a00b0038bc02000f207603a01a007140060020007c03801800826007002000c405c0280085400e0060028813809804893019806c02e013808800d2601b00b8050027011001a4c06601b00b805002701150018008001f00f0060020a0030010003e01e00e00414006002000780380180082800c004000f80780380184b00d803c01800b40540249601b007803001680900197c04001f40f40740360172f808003e81e80d805c01e5f010007d03d01d00d803cbe02000fa07a03a01700797e04001fc0f4076037017a5c06e01f00c005e02a0074b80dc03e01800bc0540269601b007803001680a80192e03700f806002f013003aec07e03b81c80cc05601b5380dc05e028013c08c00ea701b80bc04f025011801d4e03701780a004f025003a9806c02e014009a04a0224e80f403e01d80c805401a8f017807c02000f806801d1e01f008003e01a00b003a20050018008002200e0044400600200088038018008,0x163415d1156e150b14a8144413e0137d131a12b4125011f911a2114b10f5109f10480ff10f9b0f450eef0e990e420dec0d950d3f0ce90c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 20 then (if page < 18 then (0xe065540d284b810807103700f806002f016803b58817c0a804f00fc001f20e106f03401680a00424001fa0e106f03401680a004262309703fc17e06e03200c005e02d011003a000e106f02d0140084038814409fa50700278082021ba01a504f0104043fe0fb070836417407c03c00ea2007102480c0052020008803ad304400e2049018008002200eff07d83b81c80e106c834019e0c90516941fe0fa07b83901c20d9067828411e084e820fc03e74107c01e2d3050018008003e80f806e0300105a62aa04400a0030016808002200efd07883bc1da0e4070834017a0b805802a41440a004c81800510007e83e41ec0e405f02dc1680b005282881080780204001fe0f107203781a00cb058028811408403f01c2000ff07b03a41ce0de06c035c1800b4059828813dfa0f807883901c20d006082e414409904201c00c10007e83e41e20e405f82e41680b3052828810804090037014007c03001780b4040011007002f901a00cf06482e815e0ac055828811c084aa811f04801b80a003e01800bc0400110075702000fe07a037017808202f01680a801d7f06701b80bc05002780c0040011007002f0013008002c00f8070029010006402c011a703380e406e02f015009e04d024808801d0007f03701840bc05b028013407c03b0105540b082b80dc05001f00c005e020008f703901bc0d006782c015e0a20470213401900b005582a01440910470218109dac2c010107f83c40c205002681240412f04001fc0dc05e02d814009e03e0077883b81d20be05d82c015e0a9052828bfc1fa0f907b83b81c20b405982880fddc0e806082dc1600af054823c1080288003841bc0d005a028010804c02455409701b807c03b01800bc05200ef1070833c1680a204882100e204eb4c5540880140092030010004401d55022005001800b4040019008803aaa04b80dc04b01f00dc06002f0077203401680b0052828012208e0426802d01600ad051028012208e0086803241680b0051028012208e0087703b41d00d0067832418c08e0426941e20e405f02d015e0a204702134019e0b0054828814009d048823aaa05380dc05e02b813c03e01b00bd5408f01780b603e010007c03200eaa812e037019c07c03001780b401de20ed075034019e0cd057829c10955025c06e01f00c005e00e0068026000ee070834019e0a0047018009d7804001e40ec06803080dc0337804001e40d005801b80cc04fe20ee070833c1680a204f8212000fc07083601a00cc0500273b81bc0d0067832414408e0424001c20de06803241680a00427703781a00cf066828811c084,0x1d881cee1caf1c4b1be71b5a1ae91aac1a6d1a0a19a6194018c31838181317ee177b1708163d158b14e61441139d12f8126e11e4115710cd10420fb80f2d0ea30e230da60d290ca90c2b0bae0b310ab40a4309d0096008ed087a08070797072706b7064705d6056604f30480040d039d032a02b9025501f1018e012a00c700630000) else (if page < 19 then (0xf00386941f60ee07202f81740b705802bc15802ad284001f20f6072030417c0bd05d82df4a0ff07202f815e091b001f40c205e02c0140041a507f839017c0b00578246d304400a0030014808002200eb4c0610208087110694082031017f702f81600af0548294140091c441a502080c40230007f83901bc0d0067828811da5067830417c09faa811f03700f805e029012808002200ed283d41c80e106082f81700b0fd07582ec1600ad0466941dc0e4068033c1600af054026012208e0170098021dc0e4068033c1740b005782b01560a504e024411c0880150033f81dc0c005b02c015e0a604f023bb81c80b705802bc14a09f0477f03dc18e0b6fe07803901820af054827c12208e9c04001840bc05c02800f004001d00d0033f81e00e405f02e016e0b005782a411c088e807203601920c60446cc34a0f807a8393661a509703900dc03e01800bc05200eba21a501600a2f808003e81b00be05b01e6220d280b0051a741c00ce0388146e8069413c090010c001fe0f9072033c17c0a2d284001fe0e40678304167d08e060e403f81c40de064e8470307201c40de064027da60a0030010007d01f00c00520208003fc1c80de068033c17c0a2e8465f072038414007f03d81dc0e2064028813c06f69818009004001b807c03001780a404a0200076002000dc03e01b80c005e029010003b5884bc10006e03081500a004f010003b58858029c08003701840a8050027808001dac40c205f02a013f4a0cf04781040435500dc05e028013c07c02b013808003e00ee847032aa04b81c806e03200f806002f014803b58850410007f037015007c02000f803ba086941c20de04881f00f0071028813fa084041c207c03c6b10bf027810007f03b01b809e03efe04f010407e02fe0617007802000f2071037014006002dd906941fa0f9d283fc1de0e106f02f81760b705481f6d305002200c0040014007c030010004401dd041ea07c03c01d6d30240082021d6217e08f02000fe06e02a00f804001f00771707f01c80e206f017eb10bf02000fe076037015009e03ed28278120041010da8048010404201fb4c12f06002000bc03e018008003e00e,0x18a4188f18041786173c16e5168e162815f615b71554151514b1147413f413901347129511ca115a10f710c810580fce0f440efb0ebe0e400e0e0db70d850d460d070cb00c590c000ba70b340ad00a29098f09120892080507c6078906fc066205e20562052304b0047403f403c4034602b9027a024801bb016f00fc00bf00800000) else (0x35881fc0be05400fd3019807102f816c09a02d008e5f0b803c01c20de05002000f806e02800c005b97cb4c160068824410006102f01500a0020d283b81c80cf06682c015e0a804880b804d7e0b405982bc13fac4b4c55404001c40dc06102a014009e02901000475885c410007f03701840a003e0106b12d3155010006e03081500a004f01800b4040011e061a507202780fe07b03b81900b601ee825a60d2850018009e04000f8060029010007b5886942c009e04001fc0c2050026812404001ed986941c80cf06082f80fe03f00f7423819ac41dc0e406f834019e0cd04701fc0f606402b01535885f82c008003f81b80c205001f008358858410007f037015007c02000f803b5896982c008003e81840ba05902a014009e020d625a603081740b2054026df010007f03e81b00c205b01e6941c80cf06082f805c01ed620e806f834019208803b81640a9e00cf060023f5881680ac054d2837819e0be050027f661a507e83e81d80dc06082ef4a07c03a81900c205a02c81500396982c008003081780a004d02480834a05501d00db5882000fe06e03081500a004f01f008001da507203401820910476941c80cf05f02bc123a5072033c1820be057eb109782000fe06e02a00f804001f0075a62bf02400dc05e028013c07c030016808003e00ed906941740b3d621b30d2839010007f03e81e40dc05402780f806002f014803b4a0ee07202f81600af04762207802b806202fc441a5032e602b00fa071036f703901bc0d0067829411ddc0e4070833c14a09104772033c1960c7051021f661a50bf02000fe07d03c81b80bc03ee821a507e83841820bd05481e34a0fd07203841820be0586941dc0e405f02bc1237e0b803c01de0e4070833c1800be05c029813c09104682200fe07c02f80f805a01eb803c01c80cf04f022010007903701900a204d018007b4a140060027810003e01800b404001ed621b30d285f810007f03e81e40dc05402780fb58955029c0ef07202f81600af054829413c09104701fc0bc050027812408203f00f5d10780104063b305400e806c028d982b00740360166941fa0e106f0340183f00c805401c40d3b307e01f0074036d284001820be05982c015a0a0d283e41c20c105f02c015a0a0d283f819c05f00fff03ec1de0df05d6941fa0e106f8374170088fe06002e807e01f,0x1aa61a671a03196918dc18511815176e16fb165415d4153a14a0142f136e12ee126e11d4117b111710c0104d101e0fec0fa20f3e0ecd0e5a0e2a0d9d0d530d090cbf0c3f0b980b680a9a0a430a0409df09a3094d08f708ae083007ca07730729061c056a04ec04520343031102d40297024d021101d40170010c00cf0093003c0000))) else (if page < 21 then (0xcbe0fc06601c40dbb30d282b813c07f01fe220d282b809e00fd621a50bf039013c08003f81b80da06402f015009e03e00f6942fc0ce05d02d813c08003f81d40dc06402f013c07c00fd3a0ce03f817c0a9ac41fc072030817c0a988c34a12e072030417e06e01800bc05200ef00105540a605200d806802e01600a004d024803fa11ac4aa814e07281b80bc054028013c01d88834a0e5c461b301d00db4a0ff072033c1820afd6206102f815003f7c04001f40d806b030813407602d8003fc1c80cf05f028811dac4ba01a50b0027810007d0308140041a5088027812005001800bc05002000f6b10b8838010006e028013c04000eba20f007201bc09fac4b4c16004001e40c205e02a0140041ac4b4c16004001f40c2054028008003fac4aa811e02f015007c037010007c01d5a815c090027803ebf024009e00fe847032d3039018008003701900bc03e01800bc05202000f803b4a0e4067030015c09e04001b807c030016008003da50a703fc1c80e106703301900be05d82dc13c07c037014009e01e0076941fe0e405b82bc123ac4aa811e02f015007c03b010007c01da506002a013c08002800fc076030010007002200ece04f02400e205100f69416c09e02080e405801ed282b815209e02080fc0596c0ae04f010407ff80ba02080f405b7441e00e405701bf661a5057010407e01fba057027808203fff07b839019e0cb05b828b1c16c0a8053ecc34a0fc07a83939019e0cb05782a414e0a5d283901a00cf0608246aa047816c05e01f00ec04001f0076b12b5050419c09004001fc0dc05401f008003fa5072034019e0c905782a0123a506702b813c00fd283f819c09e03f817c0a99c0ba04f00e801fa507003301900ba05b027810007f03a81b80c806102800f804001ed285801c00cc064027810007f028008003d8883661a507202b80dc05001f00c0052020008803b4a0e4070834019e0bf054827c123a5072034019e0cd06482bc123c80de068033c15e0a5d283901a00af0500247c0180091047e941fc0e807203841a00cf066830017e0b8053024411c08d0447f03c01c20de06803241880c00548280133ac429e08003f81b80a803e010007c01dbb8b4c1a508f01fc07c02000f803ad3044012005001800bc05a020,0x19c81989193f1900183f1780174116f51668165315c61539151414e21498145913e8139113111293122011e1116110e1106110220ff00f220e7d0d970d4d0ccd0c280bdf0b880b310af50ab90a7a0a3009f4099e096f093208dc0892081f0785072106e4068d0651057804ed044603d50371032802de02af01e3015900d900660000) else (if page < 22 then (0x2e88694082031008c001e20ee072038419a0b005102100e15fc13c01e00c62204f007b401820bd05802b41520910460213c41dc0de06783341920a20425a605ae230d980d71102d015c0a2017008b000e7ac40e77ec34b69806b8002380023aa8023c0051e941d80e407083701ac0cf066824411b4d06b81e80bc05c02d81280356106b81e80bc05c02d8128035ac41ae05a02a7e03b01ba0d706602c015a0aa02e4001f80f107603a41c20de06c035c1940c405882b414bae0cc06582af7c1ac09bd605d8274137ac05beb06b033c197c20dd06b0337741ac0cbdf06e835bec1ba0d6fc07003741ae09cea06b833019608aea06b833819608ad6067832c117ac0cf066832f7c1ac0cbe006e835c19809cfc06e835c19809cfb0758358177f80fb075035c175fc0fb075035c175fc0fc07d83a81aff60d6065fd837c1adfe0fb075835bfc1f60d605dfe83ec1ac0bbe8469d0b8839019c08003f81b80c805402800fbf81e00e4070833c17e0ae054027c12206ee060fe07803900de064b002000c205e02a8143c015009e0405f82f814c07f03c01de0e406f03741a00c005f02f015409e04001f40dc064028013407c01e007ff83901c20cf052824411dd08d3a171072033810007f03701900a8050027803b4a0ce04f024009e00fd282b813c090017803fa11c0c2fc0e404001fc0f206e03681900bc03ee846b10bf05381c808003f81b80c805e02a014009e03eb4c0900308087c01c80c10540244101d043661a50bf03f01f008003f81b80bc03e,0x117a113b10bd108b10660ff60f930f7b0f560f0a0ef50edd0ec50ead0e980e840e6c0e570dd90d750d110cdf0c6f0bbd0b8e0b6c0b3d0b280af90aca0aa80a860a640a2809ec09b009810952093008f408b80889084d081107d507b30791076207330704066a05e00594054a051b03e7039102ea02a0025601bc010800d6008d0000) else (0x2e8955034a14e078839019c0c105102780fe06e03201780a8050027807b58955029c06e03581780a8050027803ba11ac4aa814e05a029410806e02f01500a004f016803ae886940cba5070034019c0c1050027803da504f01fc0dc06703201780a004f01f007801dac4aa814e037019c0bc054028013c01da508003901820be05802a4140084d625d12d306941c009004001b80c205402780bf4a0ce06082780fc01ed625a6070024010006e03081500a004f01780a401dd08e065d10d2839c1c808403569418209e037807b4a0cf06082cc13c02e00f7a83c41dc0e406803041680b00568288108070e8470307201fc0de064017e942200cf06082f813c090030814005201e0044001ea0f107703901a00b405802a41440840384041ea0f10720304169a507703ac19e0c105482780c205100f6941e00c104f007b4a10007f83e01e80f107483981c80be0580288081a507f83c41c80cf06082f8145d08e060e403f81bc0c804f,0xb3a0a5209d2091e08f9089507fd077d070c067206280581051b04de048703f0039702ff0267021d019f016200bd00590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1432 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4012 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x2000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000400000000000000000000002001000004002000000044000000080004010401180000000000040000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4013 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4013 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4013 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4013 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4013 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4013 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4013 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4013 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4013 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4013 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4013 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4013 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4013 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4013 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4013 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4013 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4013 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4013 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4013 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4013 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4013 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4013 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 24, refAt (1408+i.val)<4013 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1432) : refAt i<4013 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4013, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1432) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4013, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1432
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b382c480ace0e4602b3842a80ace0aaa02b382ac80ace0f9602b3829a80ace0b3607a6814ac108c052b066f014ac10d4052b0427014ac10cc052b06c7014ac180c052b0571014ac107c052b0b07014ac214c052b00ad014ac025c052b03fb014ac2c9c052b03c3014ac02d4052b0b1d014ac1064052b05ef014ac1684052b05d1014ac181c052b05a3014ac06ec052b0765014ac0954052b071f014ac0abc052b02c1014ac0eb4052b03ab014ac1c8c052b0635014ac1d1c052b059d014ac0ddc052b050d014ac1534052b0243014ac1c0c0f4d025581e18095604960255814f809560492025581bb80956068a02558331809560682025581d4809560b12025583a3809560b3a025582ab809560f06070080ddc0f0c0377040500ddc15c40377041f00ddc214c037705ef00ddc1684037705ab00ddc0afc037707bd00ddc1c7c037708d50387402d60ae200b584d2802d6164200b58066802d60c4e00b58211802d6131200b582e8819ba015b00970056c1114015b04350056c10cc015b0ae90056c1a74015b06cb0056c1a4c015b05710056c109c015b05d30056c1754015b067f0056c044408910097858e8025e0832009782238025e143a009782228025e162e009783018025e0ae2009782138025e083e009785838025e10a6009782d08025e086a009782198025e15d20097834e8025e0d960097857c8025e0d620097835b8025e0906009783058025e165e009780ab8025e03d60097853b8025e0376009781f68025e016a009782118025e14fa009782d18025e1346009780e98025e019a009781eb8025e0baa009780568025e08920097840e8025e14aa009783f58025e0fe2009782088025e012e025582268095613be0255821e8095611b6044e80e9c2be403a706b100e9c1adc03a7048300e9c183403a7048500e9c17a403a7060b00e9c111c03a703c300e9c0f0403a7044900e9c238c03a70a85052a403360ae200cd820f80336131600cd859081d92015b0b170056c1114015b0b1d0056c1064015b04470056c2874015b0b2f0056c07ac015b0a770056c06ec015b00b50056c1084015b00ad0066c10fc019b04150066c055c019b0b070066c10d4019b04330066c2ba4019b069d0066c1b2c019b05710066c2be4019b06b10066c1adc019b04830066c182c019b04270066c0f5c019b05d50066c1124019b07eb0066c1fc4019b04010066c2774019b09df0066c110c019b044f0066c0d14139d00b5858b802d6088a00b5858e802d6083200b58223802d6143a00b58597802d603d600b5853b802d6037600b581f6802d602ae00b58583802d6086a00b58219802d60d8e00b58594802d60c0600b582b8802d6083e00b5820e802d615f200b58358802d60d6e00b58241802d60c1a00b58242802d6089600b5836c802d60c1600b58337802d60ce200b58585802d60e3200b58369802d6016a00cd821f80336056a00cd820b803360ba200cd80668074e103a01d3820a8074e03a6025581f48095605420255814a809560c4e025584328095605660255812a81c8207d3057101f4c180c07d30b0701f4c2c2c07d3042701f4c107c07d3085301f4c168407d3060b01f4c1e4407d3096301f4c0f5c07d307f102244033607da00cd8301803360ae200cd821380336083e00cd85838033610a600cd82d080336082200cd804b80336087a00cd814a8033612f6071a805ac180c016b044b005ac1b64016b0af9005ac1ac4016b06b7005ac120c016b060d005ac1214016b0435005ac10cc016b06c7005ac2ca4016b0427005ac1c64016b0b19005ac1b44016b0571005ac2c1c016b066f005ac2c2c016b0b17005ac1114016b0b1d005ac1064016b0447005ac2874016b0b2f005ac07ac016b0a77005ac06ec016b03ed005ac107c016b0853005ac1684016b060b005ac0fa4016b00b50066c03340a1709bb0285c20740a17043d0285c10440a1701af0285c11340a1702950285c1cb40a1707910285c1e940a17050b031a41c66162e0719822281c66163a0719820c81c66088e0719850e81c66165e071980f581c6614ee071980dd81c6607da0719830181c660ae20719821381c66083e0719858381c6610a60719830581c66086a0719820581c660b120719838c81d2e087e074b84dd81d2e01a2074b805a81d2e019a074b821d81d2e103a074b821e81d2e0b46074b844e81d2e047a074b820881d2e0fc6074b827781d2a0e330571038cc180c0e330b07038cc19bc0e330b0b038cc2c5c0e330445038cc2c740e330419038cc111c0e330a1d038cc2cbc0e3301eb038cc29dc0e3301bb038cc0fb40e330157038cc109c0e33041f038cc214c0e3305a1038cc182c0e3302b5038cc105c0e3301c9038cc17440e33081d038cc10440e330097038cc10f40e330295038cc25ec0e3502b582b880ad60c0602b5858380ad60cde02b5858580ad60ce202b5821380ad6083e02b5842980ad60b4202b5821a80ad6086602b5857480ad60d3a02b5836580ad615f202b5835880ad60d6e02b5824180ad60c1a02b5824280ad60bd202b5830580ad6088e02b5822780ad6121e02b584d280ad6056a0719822481c660e320b2581eb829520377043500ddc10cc037706c700ddc2ca40377060300ddc2be4037706b100ddc1adc0377048300ddc18340377048500ddc112c037706d900ddc182c0377044700ddc109c03770b2500ddc1fdc037707f500ddc1b44037709ed00ddc2c64037709d300ddc0724037701cd00ddc06c4037701bb0598c113c1663044d0598c299c12290a77858e829de08320a778223829de143a0a778222829de162e0a778583829de086a0a778219829de0d8e0a778594829de0c060a7782b8829de0c160a778213829de079a0a77850f829de113a0a7781f6829de0dee0a778162829de058e0a778211829de14ee06708597c2c74165f04190597c111c165f0a1d0597c1114165f0b170597c2c1c165f04350597c10cc165f06c70597c2ca4165f0ae90597c1a74165f06cb0597c1a4c165f06770597c180c165d) (ReplayFast.packedGroup 3 0x25f81578097e0c4e025f85898097e0b46025f81598097e0f7a025f838f8097e0e46025f81cd8097e073a025f81518097e06ee025f83a38097e0bae025f82ad8097e04be02b5856180ad60a3202b5855481cda056703c30159c0994056702670159c0af4056703770159c1534056703390159c0e64056705890159c199c056708870159c15940f1502af814a80abe082602af830180abe012e02af81fd80abe160e02af805680abe164e02af81e180abe084e02af82b880abe084602af833780abe0caa02af821a80abe086602af836380abe083e02af842980abe016a02af858e80abe083202af82f780abe0b4202af819d80abe054202af858680abe06ee02af838f80abe0b4602af82ad80abe055e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x25f84298097e015a025f804b8097e07f6025f85938097e0786025f805a8097e163a025f820c8097e0bde025f82d08097e0846025f83378097e0caa025f814a8097e122a) (ReplayFast.packedGroup 0 0x25f821a8097e084e025f82198097e0d8e025f83018097e0ae2025f820f8097e160e))))
def a0 : List (Nat × Nat) := [(75,0x34a0ce06082780a001e), (86,0x34a0ce060828413c01e), (90,0x174434a10007203841820be0580288140084), (102,0x34a100072030417c0b30580288140084), (221,0xd283f41f00f107203841a00c10568288140084), (233,0xb4c16008083c418209e04801780a001e), (298,0x7e83e01ea0f107783901c20d006082e41600a90528288140070), (303,0x34a0ce06082c813c01e), (345,0x7e03e41ea0f107783901c20d006082f41600ad0528288140070)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4330141c2ba40507069d0141c1b2c0507030b0141c112405070a850141c0c1c050703090141c0fec05070b170141c1b1c05070b290141c180c0507060b0141c10ec05070b150141c2994050702c50141c0b1c050704230141c114405070a19033840926012e0249858380926061e0249821a80926086602498574809260d3a024983658092606160249822480926150a0249818380926088602498184809260882024981fd80926162e02498301809260ae20249821380926083e02498429809260d8e02498594809260c160249834d809260eca024985908092607da0249812480a0e04be0283821d80a0e162a0283853280a0e058a0283821180a0e08a20283850c819c204bf03ed012fc10d404bf0433012fc2ba404bf069d012fc1b2c04bf0a85012fc1a4c04bf067f012fc1b1c04bf0b29012fc19dc04bf0af9012fc1ac404bf06b7012fc120c04bf060b012fc0f8404bf0a8b012fc01ac04bf08c1012fc280404bf09e9012fc018c04bf08f702284092607da0249804b80926160e0249818780926086a024982198092615d20249834e809260d960249818580926089202498542809260d260249833f80926060e024981848092607f60249858b809260cee02498305809260592024981638092608a20249821d80926142e0249803582302015b08530056c2c4c015b0b0d03b24025e0c06009782b88025e084e0097820f8025e160e009784298025e083a0097821a8025e0866009783638025e012e00ad81fd802b6015a024985938092607860249805a8092604be02498155809260492028384a680a0e0b9e028384dd80a0e050608648124c2be4049306b10124c1adc049304830124c1834049304850124c17a4049302ab0124c238c049305710124c10d4049304270124c10cc049306c70124c180c0493041f0124c2c1c049308530124c02b4049300970124c0fec04930b270124c0f0c049300b50124c097c049306f70124c287c0493043b0124c0fb404930b1d0124c1064049304450124c2c5c049305ef0124c2ca404930ae90124c112c049306d90124c182c049304470124c0cb4049302910124c0b440493043d0124c1c8c049301b30124c0ab4049309070124c0794049303410124c1a6c049307650124c092c0493029f0124c09240733037901ccc0ddc073305d701ccc156c073306d301ccc01540733081b01ccc01ac0733042f01ccc1e740733022101ccc148c0733073103ac40d06088a0341822380d0615f20341835880d060d6e0341824180d06162e0341858e80d060c160341821a80d06084e0341821980d060d8e0341830180d060ae20341820f80d06160e0341842980d06015a0341804b80d0607f60341859380d0607860341805a80d0607da0341830680d06090a034182f480d0605560341847180d0605220341821e80d0603660341848380d0603ca0341812f80d060dee0341850f80d060876034181ef80d060b56034180dd80d0612920341838780d0614e20341828280d060a2e0341828980d0600e20341844380d06085e0341811181e72065b066f0196c2be4065b06b10196c1adc065b04830196c1834065b04850196c17a4065b02ab0196c238c065b05710196c10d4065b04270196c10cc065b06c70196c180c065b041f0196c2c1c065b08530196c02b4065b00970196c0fec065b0b270196c0f0c065b00b50196c097c065b06f70196c287c065b043b0196c0fb4065b0b1d0196c1114065b0b170196c17bc065b05a10196c182c065b04470196c1c7c065b032d01a0c0f7c068305ab01a0c06ec0683026501a0c099c068302bd01a0c25240683044f01a0c0ddc0683037b01a0c18d4068309b901a0c15340683007101a0c1dcc0683042f01a0c084c0f39032d821a80cb6084e032d821980cb60d8e032d830180cb60ae2032d820f80cb6160e032d842980cb6015a032d804b80cb607f6032d859380cb60786032d805a80cb604be032d82d080cb60e3e032d815280cb60cde032d820280cb6163a032d820c80cb60bde032d857480cb60d36032d83b280cb60c32032d819680d0611f20341830380d060582034184c280d060c6a0341846e80d0606ee0341839780d06049a09828196c15c4065b04350196c109c065b04330196c1b1c065b06030196c107c065b0b070196c214c065b00ad0196c025c065b03fb0196c2c9c065b03c30196c02d4065b025f0196c1bdc065b043b0196c0a94065b043f0196c2ba4065b069b0196c0144065b07650196c0aac065b0a1f0196c0fb4065b0b1d0196c1064065b04470196c2874065b0b170196c2be4065b06b10196c1adc065b04830196c1834065b04850196c17a4065b060b0196c2a04065b07a90196c0794065b05050196c1484065b05250196c206c065b07470196c1674065b006b0196c1c04065b042f0196c08540f3902ab812f80aae086a02ab821380aae086602ab836380aae0c0602ab82b880aae083e02ab858380aae10a602ab805680aae012e02ab81fd80aae164e02ab81e180aae016a02ab82d080aae15f202ab835880aae0d6e02ab824180aae0c1a02ab824280aae0bd202ab820980aae0556032d83b280cb60676032d815080cb60e3e032d815280cb6134e032d84dd80cb60cd6032d85158217a055704270155c2c1c055700970155c0fec055700ad0155c2c9c055703c30155c15c4055708fb0155c10d4055704330155c1b1c055706030155c107c055708530155c02d40557025f0155c1bdc05570b1d0155c1064055705ef0155c16840557041d0155c0abc055702b50155c0a44055702d10155c234c055702a30155c1c8c055705d70155c0aa4055702ab0196c0c84065b032d01a0c0e7c0683073901a0c09a406ed032183a380c8608020321856180c86064e0321829e80c8615aa0321839480c86065e05b6815ac1684056b0571015ac1c7c056b02a5015ac0af4056b066b015ac18d4056b028f015ac0c840e8102af81e180abe10a602af858980abe052a02af838f80abe057e02b2814ac0a44052b08d3014ac21940bb9) (ReplayFast.packedGroup 3 0x69d0124c1b2c049306930124c180c049306c70124c182c049303fb0124c0c3c0493030b0124c0c24049303070124c19fc049304490124c110404930a850124c0924053f03df014fc2524053f0009014fc0a44053f0b03014fc2c3c053f0451014fc0524142d0291804b80a46160e0291818780a46086a0291821980a4615d20291834e80a460d960291818580a4608920291854280a460d260291833f80a4607f60291858b80a460d8e0291859480a460cee0291830180a4615f20291835880a460d6e0291824180a460c1a0291824280a4608960291836c80a4607da0291814180a4607c20291854580a4600e20291849180a4600c609728141c0fb4050700970141c2c1c0507030f0141c10d40507))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb070155c1b1c05570b290155c19dc055706030155c2be4055706b10155c1adc055704830155c1834055704850155c112c055706d90155c0a7c055704370155c2524055703330155c01ac055706d10155c280405570063044a40a7e0d26029f833b80a7e00e2029f849180a7e00c609728124c025c04930b070124c10d4049304330124c2ba40493) (ReplayFast.packedGroup 1 0x55703e10155c2a2c055704350155c10cc05570ae90155c1a74055706cb0155c1a4c0557067f0155c2c5c0557))))
def a1 : List (Nat × Nat) := [(75,0x1a5067030413c01e), (86,0x8003d41e20ee07203401820b40528288108070), (292,0x6942000d1060828013c01e), (303,0xd282fc13c09003701840a004d02480bc05a01e), (321,0x6941a20c105f827805c01e), (328,0x6941a20c105f827805201e), (330,0x4001f20f507883901820bf05c82d01660a50510210080025), (335,0x74238196981c806e032014007c02f014808002200e), (341,0x34a0e9060827812005001f00bc04001e), (343,0x1f20f507883901c20d006082fc1680b305682941440a004201c0080025), (346,0xd284001f20f4070830417e0b805982c015a0a0), (400,0x4001f80f907a03c41c20df06c03401600ad055028814009d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f845280e7e07ae039f82f780e7e012e039f832d80e7e15d2039f830580e7e0882039f833380e7e022a039f822180e7e073e03a981be80ea6069203a981a580ea6068603a9834d80ea6089e03a9836980ea600d203a980e480ea6133a03a980f381fd2073f044b01cfc1b64073f0af901cfc1ac4073f06b701cfc120c073f060d01cfc1214073f060301cfc10d4073f043301cfc1b1c073f0b2901cfc1144073f0b1101cfc109c073f057101cfc107c073f085701cfc2294073f03d701cfc025c073f065b01cfc2ba4073f05e901cfc182c073f035f01cfc0cfc073f08e301cfc1c44073f032901cfc088c073f069b01cfc1d94073f006901cfc0ccc073f099d01cfc1b44073f01e701cfc06bc0fed039d816880e76086a039d830180e760b4e039d820f80e76084e039d830080e76135a039d822480e76135e039d82ed80e760ae2039d842b80e76114a039d82f780e76012e039d84e180e760732039d822080e760cce039d808a80e760886039d81cd80e7606be039d819f80e760e22039d819480e760796039d811180e760442039d811480e760eca039d812180e760eee039d81ee80e7604b2095c8194c1dac065307670194c0ca4073b050f031a40e6e0bb6039b821380e6e086a039b81be80e6e0692039b81a580e6e0686039b844980e6e0bf2039b838880e6e0eee039b84ad80e6e0722039b81ee80e6e04b2039b83b180e6e0de6039b827c80e6e0eb6039b83b780e6e0a760ac281ccc288407330a1101ccc08540733033d01ccc19940733076701ccc1dc40733051b01ccc14440c6902d1815280b46086a02d1830180b460b4e02d182f780b46086602d1857480b460d3a02d1836580b460d2602d182b880b46083e02d1821380b460cfe02d1816880e6608a20399819680e6610ba039982fb80e66141e039982f180e6608920399809180e66023a0399822080e660886039981a080e66067a039982f880e660b720399817b80e6604a6039982de80e660c920399851681dda0683037d01a0c17e4068302eb044f40cb60492032d807180cb6086a032d821980cb60d8e032d804b80cb60cb6032d857480cb60d3a032d836580cb60d26032d833f80cb615fe032d848680cb61652032d833b80cb60c06032d82b880cb6083e032d820e80cb615f2032d835880cb60d6e032d824180cb60c1a032d824280cb60896032d836c80cb60c16032d821380cb60876032d854580cb61622032d849880cb61036032d84a480cb6112a032d802a821ba05a304270168c10d405a305db0168c0ed405a304490168c048c05a3011d0168c110405a30af5022140a96012e02a5832d80a960c0602a582b880a96084e02a5821a80a9607da02a5812f80a96087602a5851c80a96146202a5848c80a960ae602a58323819ba04bf0571012fc17dc11390249821a8092608660249836380926012e0249832d8092615d20249834e809260d9602498349809260cfe0249857f80926121a0249857c809260d620249835b8092609060249830680926090a024982f4809260c16024984f580926133a0948804bc10d4012f0433004bc1b1c012f0b29004bc2ba4012f069d004bc1b2c012f0693004bc19dc012f0603004bc15c4012f0af9004bc1ac4012f06b7004bc120c012f060d004bc1214012f05e9004bc112c012f06d9004bc182c012f0447004bc2c1c012f0b17004bc025c049305a70124c092404bf03c3012fc0edc04bf03c1012fc0ef404bf0b0b012fc112404bf0451012fc29cc04bf08e3012fc113c04bf066f012fc108c04bf0b15012fc0f8404bf0a7d012fc26a404bf01ed012fc079404bf025f0152c289c054b067f0152c074c054b0a8b0152c0a0c054b081b0152c248c054b04370152c2524054b0b090152c01540da5025f82258097e088e025f857c8097e0d62025f835b8097e0906025f81e18097e0892025f81db8097e14e6025f81fd8097e061e01d28124c025c049306030124c15c4049304270124c107c04930b070124c214c049305ef0124c10d4049304330124c2ba40493069d0124c1b2c049306930124c1b1c04930249012fc0f5c04bf05d3012fc175404bf067f012fc097c054b0b030152c2704054b09d90152c1144054b0a8b0152c0a0c054b02910152c110c054b02a50168c0c2405a304410168c0464055704410155c10d4055704330155c2ba40557069d0155c1b2c055706930155c19dc0557060b0155c285c05570149045540a96086a02a5830180a96012e02a5858380a9604be02a5858180a9608a202a584ec80a960b4e02a582f780a960ae202a5820f80a96084e02a5805680a96054a02ab84f3819ba052305a70148c0c1c0c9d0283803880a0e00d60948812fc10d404bf0603012fc2c1c04bf0097012fc169c04bf05ef012fc15c404bf041f012fc109c04bf025f0141c2c54050702830148c108c052300ad03374097e07da025f82b88097e084e025f81248097e0baa025f82248097e0ba6025f804b8097e162e025f85838097e086a025f82198097e0d8e025f81528097e07f6025f81848097e060e025f81488097e0882025f82218097e04be09488152c15c4054b04270152c0924054b05d50152c1124054b04350152c10cc054b0ae90152c1a74054b06cb0152c1a4c054b05d30152c19fc054b03d70152c180c054b0b070152c025c054b05a70152c107c054b08530152c17bc054b03790152c1934054b02ab0152c048c08810249821a809260c060249858380926012e024982d3809260ae20249821380926083e02498429809260bde024982d080926086602498574809260d3a02498365809260d260249812480a96144e02a581bc80a960c0e02a5832680a9606f602a5832780a96015a02a5833f80a96088202a5822180a960cde02a5808c80a96084602a5858a80a96019a02a581f680a96055602a5854280a96089202a582f180a9610b202a583a280a960e7602a5812580a960b5602a5813380a960f7a02a5838f80a960a2e070e8125c1d940497024b0152c1c7c054b02a50168c14940f51) (ReplayFast.packedGroup 3 0x39f81cf80eae075203ab81be80eae113e03ab817480eae05d603ab834480eae0da203ab82db80eae037203ab834d80eae0fee03ab803480eae03ce099c81d4c112c075306d901d4c2be4075306b101d4c1adc0753048301d4c18340753048501d4c180c0753043501d4c10cc075306c701d4c2ca407530b1101d4c025c0753065b01d4c17a40753060b01d4c0cf40753033901d4c0cc40753043701d4c238c075306d101d4c02840753006f01d4c06bc0753083d01d4c079c0fed039f822580e7e0db2039f857c80e7e0d62039f835b80e7e0906039f830680e7e090a039f830180e7e086a039f821980e7e0d8e039f859480e7e08a2039f858880e7e0892039f821380e7e0ae2039f820f80e7e10ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d1804b80b460cb602d1821980b460d8e02d1859480b4615d202d182b880b46083e02d1857c80b460d6202d1835b80b46090602d1830680b46090a02d1822580b460db202d1830580b46088e02d1821380b4605a2039d842b80e760c02039d84d780e76114a039d84d680e760806039d82ed80e7607ae039d822880e76073a039f821d80e7e1622) (ReplayFast.packedGroup 0 0xb46054a02d1821a80b460c0602d182d380b460bde))))
def a2 : List (Nat × Nat) := [(75,0xd2830413c01e), (292,0x34a14004f024007c01e), (293,0x2000fc07483901ba0bf05a02cc1600ac0528288140040), (303,0xd283c41c80cf05f02bc144084), (321,0x5d10d280c405e011), (328,0x100078839019e0cd0580288108070), (338,0x6942020f1067827807e01e), (341,0xd283801980c804f01fc0a0030010007802200e), (360,0xd284041e20d006782780a201e), (404,0x6941fa0ec06803341880b0050824411c08c), (406,0x69415c09e04801fc07c01e), (416,0x7883b81d00d006783341920b00510238108070), (460,0x6941e20e4068033c1920b0057828412208e), (461,0x2020f107703a01c00df068033c19a0c406002fc1600af04f02380e001e), (468,0x6941e20e906482780fe05e01f00bc04001e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39b802980e6e033a039b856e80e6e081a081680f1c0f2c03c7043500f1c10cc03c706c700f1c182c03c70a9500f1c0f6c03c7094900f1c025c03c7065b00f1c29bc03c708f300f1c241403c7099700f1c25fc03c70b2900f1c2ba403c7069d00f1c1b2c03c7069300f1c19dc03c7060300f1c2be403c706b100f1c1adc03c7048300f1c183403c7048500f1c109c03c701ef00f1c078c0737091701cdc267c0737044301cdc08840737021b01cdc18d4073706bf01cdc19cc0737031d01cdc12bc0737005301cdc2b740737040d040b40b46086a02d1821980b460d8e02d1859480b460c0602d1857c80b460d6202d1835b80b46090602d1830680b46090a02d1830580b46088e02d183fb80b460fea02d180d880b4613da09d28023c025c008f065b0023c10d4008f04330023c1b1c008f0b290023c2ba4008f069d0023c1b2c008f06030023c107c008f0af90023c1ac4008f06b70023c120c008f060d0023c1214008f05e90023c112c008f06d90023c182c008f04470023c109c008f05a70023c0a94008f02d10023c0e7c008f09af0023c0e74008f04030023c178c008f05db0023c1104008f04490023c23cc008f04510023c011c0737043b01cdc2c440737026901cdc113c073703b901cdc238c07370a5501cdc07b4073707f701cdc1fd4073701b101cdc27b413a502698114809a603da026983f8809a60fd60269809e809a6026206168114c2ca40453060d0114c1214045307f70114c1fd4045301c90114c072c04530b190114c274c045301b903684011e054a004781688011e073e004783018011e084e004782b88011e083e004781d48011e10ae004784528011e079e0047821a8011e0b4e004784d78011e0bb6004782288011e012e0047832d8011e0bc6004784798011e0892004781ce8011e0cce004782f78011e0866004785748011e0d3a004783658011e083a0047857c8011e0d620047835b8011e0906004783068011e090a004782f48011e0d8e004783058011e088e004781f08011e04be004781d58011e02a2004780ed8011e0452004781be8011e0736004781a58011e089e004781218011e086e004783138011e13d600478023809a604d203e984af80fa60a1e07668121c1034048703db0121c16ac048709490121c1d64048700bf0121c151c0487055f0121c1584048709db0121c16f4048707770121c2b5c04870237037c408a60756022980a8808a6086a02298213808a60c060229812f808a6054a02298168808a6073e022982b8808a6083e022981d4808a610ae02298452808a6012e0229832d808a60b4e022984d7808a60bc602298479808a6073a02298333808a60bb602298219808a60d8e02298305808a606be0229819f808a60e22022981148090e075a024383b98090e07b60243812180fa6133a094881d6c154c075b055101d6c1ddc075b05bd01d6c2b4415690243820f8090e083a024381ed8090e0b56024381268090e048603ad84a480eb60ece03ad83bb80eb600ba03ad828d80eb609f2075e8114c180c045304270114c15c40453041f0114c2294045300970114c196c045309af0114c178c045308f30114c2ba40453041d0114c10d4045304330114c1b1c0453060b0114c0ca4045303cb0114c088c045302210114c08a4075b069b01d6c1d94075b099d01d6c090c075b005901d6c1ddc075b025904ae40eae086a03ab821380eae0c0603ab812f80eae0ae203ab820f80eae075203ab842b80eae0b4e03ab815280eae05a203ab81cf80eae135e03ab82ed80eae08a203ab804b80eae0cb603ab82f180eae11e603ab822480eae073a03ab833380eae080603ab82f780eae086603ab857480eae0d3a03ab836580eae15f203ab835880eae0d6e03ab824180eae0c1603ab822380eae142e03ab852a80eae073603ab819f811320753060301d4c107c0753043501d4c169c075302a501d4c0b440753039f01d4c26bc075305db01d4c11440753009701d4c196c075305e301d4c23cc0753044901d4c0e740753066701d4c100c075305ef01d4c10cc07530ae901d4c1a74075306cb01d4c15c407530af901d4c1ac4075306b701d4c120c0753060b01d4c111c0753042701d4c09240753032d01d4c05440753085d01d4c097c07530a1701d4c29540753039b01d4c0cfc0899039f804b80e7e0cb6039f821a80e7e0866039f857480e7e0d3a039f836580e7e0d26039f836380e7e084e039f81e680e7e0c02039f849380e7e0bee039f833f80e7e0492039f821d80e7e15fe039f806d80e7e12e60a5a81cec0b44073b02a501cec10d4073b060301cec169c073b009701cec196c073b043301cec2ba4073b069d01cec1b2c073b041f01cec2be4073b06b101cec1adc073b048301cec1834073b048501cec17a4073b060b01cec111c073b09af01cec100c073b05e301cec176c073b044901cec23cc073b045101cec0e74073f033d01cfc0ce4073f03a901cfc238c073f043b01cfc2954073f0a2101cfc05440491039d830180e76083e039d821a80e760b4e039d84d780e760bb6039d822880e76012e039d832d80e760bc6039d847980e760892039d820180e7605a2039d815280e760bde039d821980e7615d2039d834e80e760d96039d82b880e7615f2039d835880e760d6e039d824180e760c16039d822380e76084e039d81ce80e7e0492039f819680e7e02a2039f842e80e7e0fe2039f83f580e7e0682039f84ee8110a073b060301cec107c073b043501cec169c073b09af01cec176c073b045101cec025c073b065b01cec178c073b08f301cec1124073b040301cec0b44073b02a501cec17bc073b043301cec1b1c073b0b2901cec15c4073b0af901cec1ac4073b06b701cec120c073b060d01cec1214073b044b01cec1b64073b060b01cec111c073b042701cec215c073b08a501cec0df4073b034101cec0e64073b034b01cec227c073b044301cec10ec073b044f01cec0ba4073b02eb01cec04e4073b0b1101cec1a24073b06d101cec1fc4073b01b901cec07b40fed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa3821a8028e086600a383638028e146a00a382138028e0ae200a384528028e0c1600a3854a8028e0c8a00a381158028e07b600a384a48028e0bc600a384cb8028e12fe00a385748028e0d3a00a383658028e0d2600a3833b8028e15f200a383588028e0d6e00a382418028e0c1a00a382428028e0bd200a382238028e082e00a381958028e123a00a383a48028e07fe00a380f18028e05a200a381208028e088600a383328028e02e600a381cd8028e02be00a3808b8028e032e00a380e38028e034a00a380d18028e033e00a3847f8028e14da00a382588028e098e00a3830b8028e13a600a38051821d20737041f01cdc182c07370a9501cdc025c073709d501cdc180c07370a6f01cdc0f5c0737042701cdc15c40737065b01cdc2414073708a501cdc091c073708f301cdc2a44073705e301cdc19140737043501cdc110407370a0701cdc212c073705d701cdc085c0af5024185378090607ae0241804b809060cb602418479809060bc6024183a4809060c060241820f8090613aa02418482809061522024185068090608760241848c8090608a20241830580906152a02418213809060ae20241845280906048a02418123809060482039b832280e6e0456039b81e580e6e086a039b821980e6e0d8e039b81ed80e6e1292039b84d680e6e132e039b857480e6e0d3a039b836580e6e0d26039b833b80e6e0442039b810d80e6e1412039b831a80e6e0d7e039b833980e6e1342039b818e80e6e095e) (ReplayFast.packedGroup 1 0x28e0c0600a3820f8028e012e00a380238028e13aa00a3832d8028e14de00a384828028e11e600a385488028e07ae00a385068028e087600a3848c8028e08a2))))
def a3 : List (Nat × Nat) := [(35,0x6942020f1068033c13c01e), (81,0x6942020fd068033c13c01e), (276,0xe846b12e886942fc0e404202000fe07d03701780a803e), (289,0xd625d10d285f01f80ee07683901a00cf06603201600af054823810007f03e81840a8041), (308,0xe846b12e8969834a0e404202000fe07d03701840bc054028012407c020), (360,0x1a50bf02780fe079037017807c01e), (463,0x69419e09e047814007c01e), (470,0x1dc0e9073837c1a00cf06602c015e08e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd833b800360ae2000d820f8003615f2000d8358800360d6e000d8241800360c1a000d8242800360896000d836c80036088e000d821380036020a000d80b9800360326000d80cf80036034e000d85478003611fe000d85958003608a2000d851c800361462000d8201800360ae6000d8337800360ca206548003c025c000f065b0003c10d4000f04330003c1b1c000f0b290003c2ba4000f069d0003c1b2c000f06930003c19dc000f06030003c15c4000f041f0003c2be4000f06b10003c1adc000f04830003c1834000f04850003c17a4000f060b0003c109c000f03f90003c011c000f00070006c25fc001b0a6f0006c2a54001b09970006c2754001b03d70006c2414001b08f30006c25c4001b00a30006c0f6c001b05ab0006c1914001b0a910006c2834001b088f0006c178c001b09490006c0f2c001b0a990006c10ec001b06550006c220c001b07450006c23ec001b073b0006c23e4001b09190006c19bc001b04410006c238c001b05ed0006c148c001b044f0006c29fc001b04210006c108c001b015f0006c110c001b075f0006c1e84001b01950006c1634001b01170006c13e4001b01a50006c067c001b01dd0006c07bc001b0a93047f4001e012e0007832d8001e086a000782198001e15d20007834e8001e0d96000783498001e0cee000783018001e083e000783638001e084e000782d38001e002a00078003800360616000d82f180036135e000d81e6800360c02000d849380036073e000d833f800360492000d857f8003601b6000d80f18003615ea000d8220800360cce000d8005800361002000d81e580036001e000d821c800360692000d83b5800360f16000d8193800360a02000d835f80036001a06728007c0f2c001f06930007c19dc001f000f0115c004c045706730115c1afc045705010115c0c9c0edd01e3800a8078e083e01e383018078e000e01e381858078e0bc601e385078078e086a01e382138078e0b4e01e384d78078e0c0201e381968078e08a201e381248078e01b601e382198078e0d8e01e3804b8078e0cb601e385748078e0d3a01e383658078e0d2601e3833f8078e15fe01e381cf8078e124e01e381e68078e008e01e382b88078e088601e383328078e003601e3808c8078e100201e382208078e078e01e384418078e000201e3821b8078e067a01e383b88078e11d201e3847381f3a000303c70000c1a4c000306770000c000403c7000500f1c19d403c706bd00f1c0bb403c7051103c34001e002a0007821a8001e0c06000782d38001e0bde000780238001e012e0007832d8001e0866000783638001e1652000785748001e0d3a000783658001e0ae20007820f8001e15f2000783588001e0d6e000782418001e0c1a000782428001e08960007836c8001e0c16000782238001e084e000782248001e11e6000780038078e03c6022b842b808ae0c02022b8148808ae0c0e022b81bc808ae0c9a022b81bd808ae135e022b8221808ae089e022b8220808ae0806022b82ed808ae0272022b808a808ae08a2022b83f8808ae04d2022b80ed808ae1622022b821d808ae075a022b8121808ae0b6e062680f1c001c03c7044900f1c005403c7043500f1c180c03c705a700f1c10cc03c70ae900f1c1a7403c706cb00f1c1a4c03c7041f00f1c109c03c7067f00f1c078c045704510115c176c045709af0115c0e7c045701230115c0474045704410115c2bd4088501e3800a8078e049201e380a88078e086a01e382198078e15d201e3834e8078e0d9601e383498078e0cfe01e380038078e012e01e3832d8078e11e601e382248078e0c0601e382d38078e0bde01e380238078e0ae201e3820f8078e0c1601e382138078e065a01e3842e8078e052201e383268078e088601e3808e8285a002b0097000ac196c002b0603000ac109c002b0435000ac0fb4002b022b000ac097c002b0919021d4001e012e0007832d8001e11e6000782248001e008e0007821a8001e0866000785748001e0d3a000783658001e0d260007833b8001e0c06000783638001e0c16000781fd8001e061e000781848001e060e0007833f8001e0882000782218001e15fe000780f18001e08a2000781158001e073e000781248001e14be0007806d8001e1156000782e68001e0876000781678001e05960007821f8001e000e001582e480056000600158246800560fca0015800b80056002a022d84a4808b6147a022d835f808b60c2e022d8282808b6026208c68003c2bfc000f06930003c19dc000f00db0003c22ac000f04930003c1254000f07e50003c0024000f00070116c2524045b06170116c02dc045b03d50116c04ec0dc5022b82ed808ae086a022b8301808ae0b4e022b8023808ae012e022b832d808ae084e022b81f6808ae04be022b831d828e203c7043500f1c10cc03c706c700f1c025c03c7065b00f1c2ba403c7069d00f1c1b2c03c7069300f1c0c3c03c7067f00f1c2bfc03c7030700f1c0c2403c703fb00f1c23cc03c7067700f1c180c03c7060b00f1c109c03c70a1700f1c0aac03c7015100f1c173403c7024900f1c10ec03c703ed012f4011e012e0047832d8011e08960047857c8011e0d620047835b8011e0906004783068011e090a004782f48011e0db6004783058011e008e01e381fd8078e014601e385378078e054a01e381878078e061601e381848078e060e01e381248078e089201e382208078e088601e380a88078e13d201e3845d81142014709050051c0c3411e50047804b8011e0cb6004783018011e0ae20047820f8011e0c16004782138011e086a004780238028e14de00a3854a8028e13aa00a381eb8028e120a00a384798028e0b5600a383228028e114a00a382f18028e135a00a385488028e045600a381238028e048a00a380518078e0e2601e381918078e0e9201e382918078e0c6a01e383108078e03c6022d810d808b6158e022d8116815ea03c7052300f1c0f2c03c7066500f1c2ac403c7075f00f1c1dc403c70ac500f1c137c03c705c700f1c155c0df1) (ReplayFast.packedGroup 3 0x15830680056090a001582f48005608960015836c80056088e0015800a8011e11fe004780338011e033e0047836f8011e102e0047807c8011e01ee004780b88011e03ca004784378011e13a6004782278011e13f60047848f8011e036a0047847c8011e120e004781d981142002b0905000ac0f5c002b0a0d000ac23cc002b0571000ac2464002b0a39000ac28c4002b0573000ac19bc002b0651032a40036000e000d804b800360cb6000d853780036120a000d83018003607ae000d850680036143e000d821d80036086a000d8219800360d8e000d830580036152a000d81ed800361292000d847980036088a000d852b80036132e000d84bf800361652000d8574800360d3a000d8365800360d26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15821d80056084e00158574800560d3a00158365800560d260015833b8005614160015820f800560c8a001580068005608860015810d800560ce6001580298005604420015835f80056095e0015825580056000e0015850f8005607960015847980056088a0015852b80056132e001584bf800560ae20015857c800560d620015835b800560906) (ReplayFast.packedGroup 1 0x15821a80056086600158363800560c160015854a8005607b6001584a480056012e0015832d8005614de00158482800560c06001581eb80056141a))))
def a4 : List (Nat × Nat) := [(0,0xb4c0d006783241880a104200a4022009), (3,0xd2833c13c01e), (6,0x34a0f0068027809a01e), (7,0xb4c0e1068033418808f04200b402200d), (10,0x34a0f006f034013c01e), (81,0x34a0d10678278082021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x929007cc278c01f301570543403ce02a200f380f38278a008f05710023c0c6c008f05c3050640066001a00198301800660ae20019821380066002a0019822880066003200478023803ce01e600f9818d803e60b860a0c8079c025c01e7065b0079c2be401e706b10079c1adc01e704830079c182c01e704490079c23cc01e7099d0079c054401e701e704f14011e00320047800a8011e000e004782238011e08a20047850e8011e001a004783018011e086a004782d18011e0ae20047820f8011e084e0047842e8011e0bde004782228011e012e0047857c8011e0d620047835b8011e0906004782258011e0db2004782198011e0d8e004783058011e07f6004785068011e07ae004782e18011e133a004782248011e03ce004780848011e05a2004781148011e0882004782268011e089e004781dc8193200330015000cc001c00330447000cc114400330a1d000cc003400330603000cc10d4003305a3000cc15c40033041f000cc109c0033085d000cc17bc00330445000cc025c0033065b000cc10cc00330ae9000cc1a74003306cb000cc1a4c00330677000cc2be4003306b1000cc1adc00330483000cc112c003306d9000cc1b1c0033060b000cc19fc00330a8d000cc243400330249000cc036c003301e7000cc237c003302d1000cc08a4003303fb000cc04440033044d000cc113c00330449000cc0efc0c0d00158006800560c060015821a800560b46001582b880056083e001582138005610ba001582f780056000e0015822280056012e0015832d80056086600158574800560d3a00158365800560d260015833b80056002a0019833f80066151a001984868006604920019806d8006611be001981fd800660222001980838006608920019822180066076a064e800ac107c002b0571000ac180c002b0435000ac0f7c002b0765000ac0034002b05a3000ac109c002b085d000ac17bc002b0007000ac1114002b0097000ac196c002b0433000ac2ba4002b069d000ac1b2c002b0af9000ac1ac4002b06b7000ac120c002b060b000ac111c002b0975000ac1c24002b0423000ac19bc002b0647000ac2c34002b03fb000ac0c6c002b0313000ac0c64002b0449000ac23cc002b0443000ac1104002b0929000ac2674002b015104e540036000e000d822280036012e000d832d80036086a000d8219800360d8e000d85948003615d2000d834e800360d96000d8301800360ae2000d857c800360d62000d835b800360906000d830680036090a000d82f4800360896000d836c800360c16000d82238003612fe000d853780036152a000d84cb8003614ae000d84828003611e6000d81ed800360b56000d84a480036001a001581fd800560622001582218005602e6001580c980056034a001580d08005603ba001580ce80056002a0019854e8006608a200198023800660b66001984bc80066059e001983848006605960019821e8006608460019821f800660cde0019833880066016e0019841580066094e0019804e800660c2e0019822680066121e0019800c803ce027e00f3848a803ce0fd200f3840b803ce104600f383b0803ce07ea00f38079803e607ba00f9820a803e60f6a06d28023c0054008f097f0023c182c008f000d0023c0fec008f00070023c1114008f06030023c10d4008f04330023c1b1c008f0a570023c025c008f065b0023c265c008f0a950023c0f6c008f09490023c29bc008f08f30023c2414008f03110023c110c008f01730023c064c008f019f0023c2ba4008f069d0023c1b2c008f06930023c19dc008f0af90023c1ac4008f06b70023c120c008f060d0023c1214008f04270023c10ec008f0a1f047f40056002a004784bf8011e0c16004780068011e07f6004780038011e088a004783018011e086a004782198011e0d8e0047852b8011e012e0047832d8011e132e0047854a8011e07b6004784a48011e14de004784798011e120a004781888011e0886004780b98011e0326004780d38011e062e004782b88011e07da00478023803e612f200f9850f803e6147200f98518803e6148e00f982b9803e6122600f98337803e60ca2063a8023c0fb4008f097f0023c182c008f000d0023c0fec008f00070023c1114008f06030023c10d4008f04330023c1b1c008f0a570023c025c008f065b0023c265c008f0a950023c0f6c008f09490023c29bc008f08f30023c2414008f03110023c110c008f01730023c064c008f01a70023c0c5c008f04410023c282c008f0ae90023c1a74008f06cb0023c1a4c008f06770023c15c4008f041f0023c2be4008f06b10023c1adc008f04830023c111c008f04270023c1144008f09190023c2874008f043b0023c216c008f099904db4005612fe0015830580056001a001581fd80056000e00158222800560c060015821a800560866001583638005614ae0015804b800560cb6001584cb80056152a001581ed800561292001585378005611e600158482800560622001582218005602e6001580c980056034e0015818b8005608820015850580056165200158574800560d3a00158365800560d260015833b800560ae20015820f8005615f200158358800560d6e001582418005608960015836c80056088e00158213800560806001582ec8005616560015822880056143e0015854e8005610b6001581f680056133209b68006c10d4001b04330006c1b1c001b060b0006c2a54001b03db0006c2524001b00970006c196c001b0a6f0006c2414001b0a0b0006c23cc001b03d70006c001c001b04450006c180c001b0a570006c265c001b097f0006c2ca4001b0ae90006c1a74001b06cb0006c1a4c001b06770006c107c001b0af90006c1ac4001b06b70006c120c001b060d0006c1214001b04470006c109c001b06450006c2834001b03cb0006c10ec001b0a1f0006c0034002b0443000ac0884002b021b000ac1afc002b0673000ac12bc002b0053000ac0054008f04030023c1764008f04510023c2464008f08ff0023c019c008f01e50023c29e4102d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2b8349800ae0cee002b82b8800ae083e002b8306800ae090a002b82f4800ae0896002b836c800ae0c16002b808b800ae0626002b818c800ae13f2002b8221800ae0882002b80a8800ae02aa002b80ab800ae03b6002b80f6800ae118a002b8417800ae150e002b8228800ae148a002b8384800ae0596002b821e800ae0846002b821f800ae0136002b804e800ae0cde002b8338800ae0c2e002b8487800ae07aa002b809d800ae12a6002b8530800ae10d6002b83f4800ae0056013f8437804fe0b92013f807e804fe15ae013f84e9804fe037a013f8246804fe025606e4808bc111c022f0007008bc1114022f0af9008bc1ac4022f06b7008bc120c022f0427008bc180c022f000d008bc10d4022f0433008bc1b1c022f0097008bc196c022f0019008bc2bfc022f042f008bc011c022f0449008bc24a4022f08f3008bc168c022f09a3008bc107c022f0571008bc0f7c022f0765008bc2174022f05ef008bc2ca4022f044b008bc1b64022f060b008bc045c027f0157009fc07b4027f0a87009fc1144027f0709009fc108c027f066f009fc191c1619011782238045e000e011782228045e15f2011783588045e0d6e011782418045e1252011780068045e0c060117821a8045e0b46011782b88045e083e011782138045e10ba011782f78045e0866011785748045e0d3a011783658045e0c16011783f88045e14aa011783f58045e089a011784ef8045e0676011782278045e06f2011781a580df201f3) (ReplayFast.packedGroup 2 0x2b8223800ae000e002b8222800ae15f2002b8358800ae0d6e002b8241800ae084e002b8301800ae001a002b821a800ae0866002b8363800ae012e002b832d800ae0032002b857f800ae085e002b8023800ae0892002b8494800ae11e6002b82d1800ae1346002b820e800ae00be002b802d800ae00ba002b8594800ae15d2002b834e800ae0d96))))
def a5 : List (Nat × Nat) := [(6,0xd283c013c01e), (10,0xd283fc15e09e01f00c005a01e), (12,0xd282bc13c06e01f00c005a01e), (21,0xd282bc13c06e02800f805a01e), (35,0x6941e20e407082bc122084), (121,0x6b10a082000fe06e030814007c020), (124,0xe846b10bf039010007f03701900c2054028013c07c020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b833f8012e022e004b857f8012e002a09488024c24140093004704794009607f60025800680096000e0025822280096012e0025832d80096086a002582198009615d20025834e800960d9600258349800960cee00258301800960d8e0025821380096004a0049822480126008e0049818a801260cfe00498546801260492004982208012615fe0049806d822aa004b044b0012c1b64004b0af90012c1ac4004b06b70012c120c004b060d0012c1214004b06030012c001c004b04450012c10d4004b04330012c1b1c004b0b290012c0064004b0b010012c1144004b02cb0012c10fc004b02cf0012c0fec004b0ae90012c1a74004b06cb0012c182c004b04470012c24a4004b00490012c0094009707f10025c277c0fd50025804b800960cb60025805d80096088e0025800380096088a0025857c800960d620025835b8009609060025849480096087a002581fd80096001a0025821a80096086600258574800960d3a00258365800960d260025833b800960ae20025820f80096083a0025830680096090a00258225800960db20025830580096084e002580a68009602a2002580aa8009603b6002581248009611c2002584178009606260025851e800960136002582218009600ba0025802f800960c2e0025809c8009614c2002583f4800961046002581ea8009612a6002584378009601e20025807a8009601620025826a8009609a6002584e9800960b920025801281f82009304470024c001c009304450024c2be4009306b10024c1adc009304830024c24a4009306030024c112c009306d90024c1834009304850024c10d4009304330024c1b1c00930b290024c006400930b010024c11440093000d0024c15c4009307090024c108c0093066f0024c191c009306710024c0b2c0093043f0024c0b3c0093043d0024c0fec009305a30024c107c009304270024c2174009305ef0024c025c0093065b0024c2ba40093069d0024c1b2c009306930024c19dc0093041d0024c17a40093060b0024c113c0093090f0024c245400930a550024c0274009301c50024c053c009301510024c054c0093083d0024c20bc009302490024c0fac009300b70024c02e4009303190024c2524009304390024c1afc009306170024c1104009303db0024c058c0093004b0024c0d1c009305050024c087c009301310024c22340093086d0024c0dfc0093077f0024c1b84009309d30024c1dcc009303dd0024c0944009300930024c2c64009306730024c135c0093002f040440066001a0019830180066086a001982d1800660ae20019820f80066084e0019842e80066000e0019822280066012e0019832d8006608660019836380066165200198574800660d3a00198365800660d260019833b80066083a0019857c800660d620019835b8006609060019830680066090a001982f48006608960019836c800660c1600198223800660032004984a48012602060049808b80126134600498023801260892004984798012612520049809f8012613d60049802680126009200fd8025803f6105e00fd80ca803f6062600fd818c803f613f200fd8221803f6088200fd80e2803f602a600fd80ab803f603da00fd8462803f6150e00fd8228803f6148a00fd8384803f6059600fd821e803f6084600fd821f803f60cde00fd8338803f6017600fd8487803f6025e00fd82d6803f610da00fd830a803f60ffa00fd80db803f613a600fd8344803f60b9200fd807e806860da201a1809a80686005e01a1856c8068603a20b1880cac111c032b000700cac1114032b0af900cac1ac4032b06b700cac120c032b042700cac180c032b000d00cac10d4032b043300cac1b1c032b001900cac2524032b010300cac045c032b004700cac1124032b092900cac025c032b065b00cac23cc032b05a300cac268c032b043900cac15c4032b041f00cac2174032b05ef00cac2ca4032b0ae900cac1a74032b06cb00cac112c032b06d900cac182c032b019300cac1144032b00f900cac07b4032b07f100cac2954032b07eb00cac1134032b09df00cac113c032b03b903034064e0ae20193820f8064e10ba019382f78064e0e12019383208064e0846066e809fc111c027f0007009fc1114027f0af9009fc1ac4027f06b7009fc120c027f0929009fc0034027f05ef009fc10d4027f0433009fc2ba4027f069d009fc1b2c027f0603009fc182c027f0427009fc0544027f00f3009fc27e4027f07f1009fc1fac027f0451009fc277c027f063d02274045e000e011782228045e012e0117832d8045e086a011782198045e15d20117834e8045e0d96011783498045e0d8e0117833f8045e151a011784868045e04920117857f8045e01b609728081c0064020704390081c0034020706030081c10d4020705a30081c15c40207041f0081c109c0207085d0081c17bc020700070081c1114020704330081c2ba40207069d0081c1b2c020706930081c2be4020706b10081c1adc020704830081c1834020704850081c17a40207060b0081c111c020703fb0081c00ac020704490081c011c0207067f0081c0924020701070081c079c020704430081c193c020706530081c0ed4020703bb0081c0efc0207066f0081c11440207044f0081c266c11c5002b81fd800ae001a002b8301800ae086a002b82d1800ae0ae2002b820f800ae084e002b842e800ae0bde002b8003800ae088a002b8088800ae0212002b8081800ae085e002b8220800ae0886002b82b6800ae141a002b81a4800ae0446002b81be800ae0ece002b830e800ae05ea002b82eb800ae0a3e076a800cc003400330603000cc10d4003305a3000cc15c40033041f000cc109c0033085d000cc17bc00330007000cc111400330097000cc196c00330433000cc1b1c003303df000cc1d94003300190015c2bfc0057042f0015c15b4005700470015c11240057002b008bc0424022f0103008bc0fec022f0441008bc110c022f033d008bc0854022f037d008bc1d9c022f0343008bc0bf4022f021b008bc21c40af5) (ReplayFast.packedGroup 3 0x603000ac001c002b0445000ac10d4002b0433000ac1b1c002b0b29000ac0064002b0b01000ac1144002b000d000ac168c002b0571000ac107c002b0427000ac2174002b05ef000ac025c002b065b000ac2ba4002b069d000ac1b2c002b0693000ac19fc002b0aff000ac0054005709490015c10e4005701170015c00ac009701070025c1124009704430025c0ed415f900258213800960c060025804b800960cb60025800680096009200258225800960db20025857c800960d620025835b8009609060025830680096090a0025800380096088a0025821a800960866002583638009616520025800c800961602002582288009615d20025834e800960d96002583498009607f6002580128012e12f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15857c800560d620015835b8005609060015830680056090a00158225800560db2001582138005610ba001582d1800560032001585808005608a20015801280056002a002b84d1800ae0e12002b80c9800ae0846002b83b2800ae0cde002b832382c32002b044b000ac1b64002b0af9000ac1ac4002b06b7000ac120c002b060d000ac1214002b) (ReplayFast.packedGroup 1 0x56001a001582f780056000e0015822280056086a00158219800560d8e00158594800560c06001582b880056083e))))
def a6 : List (Nat × Nat) := [(10,0x1a5057827807c01e), (36,0xd283c41c80af04f0210082021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85d000cc093c00330755000cc08f4003304f1000cc1624003305b7000cc15ec00330501000cc13dc003307b5000cc25840033077f000cc2abc003305d1000cc0adc003302a7000cc0e4c00330635000cc0a640033022f03d240056001a001582f780056000e0015822280056012e0015832d80056086a00158219800560d8e001585948005615d20015834e800560d9600158349800560cee00158301800560ae20015820f8005615f200158358800560d6e00158241800560c1a00158242800560bd200158225800560db20015830580056088e0015821380056002a0019821d80066143e0019802580066009a0019800c8009612920025821c8009614920025849180096120a002584798009603ca0025842b800960056002580128024e08a20093850e8024e1236009381688024e0fea009381148024e123a009384f68024e089e009384e98024e0c0e009381a38024e0372009381bb8024e0a9a06d0800cc0064012704350049c10cc012706c70049c025c0127065b0049c00540127043b0049c0134012704270049c112c012706d90049c2be4012706b10049c1adc012704830049c1834012704850049c180c012700070049c11140127004b0049c287c0127000d0049c17bc01270b290049c2ba40127069d0049c1b2c012706930049c19dc012705710049c107c0127060b0049c01a4012700e30049c09240127099d0049c215c012708f30049c0c6c012700930058c1b4c016300b10078c16a401e303b50078c176401e3037b0078c15740f5d00b18225802c60db200b1857c802c60d6200b1835b802c6090600b18306802c6090a00b18213802c60ae200b1820f802c6012600b18437802c6086a00b18219802c615d200b1834e802c60d9600b18349802c60cee00b1800a802c6087600b18003802c6143e00b18363802c60c0600b18222802c6009600b1804b802c60cb600b18026802c600d200b180f2802c6165200b18305802c6088e00b18228802c6143a00b1848d802c60fea00b180dc802c613da09d28049c109c0127044b0049c1b6401270af90049c1ac4012706b70049c120c0127060d0049c12140127041f0049c15c4012704350049c10cc01270ae90049c1a74012706cb0049c1a4c012706770049c00540127043b0049c001c01270a1f0049c1b1c012706030049c11140127004b0049c025c0127065b0049c0134012700690049c038c012702490049c00340127060b0049c2674012708f30049c0c6c012708570049c0794012700ff0049c0f7c012707650049c17bc01270b290049c111c0127040b0049c1624012703330049c01bc012704510049c28740127091b0049c1fd4012709ed0049c1364012709d30049c1314101d006f82d4801be076a03788034c225400d3081b0034c015410dd0019821a8006608660019836380066012e0019832d80066002a0019821d80066009a001982138006608960019836c8006615f200198358800660d6e00198241800660c1a00198242800660c060019800380066088a0019802580066143e001985948006615d20019834e800660d960019830580066003200698486801a6049200698196801a6149200698071801a611ee04508026c01bc009b006904a440066084e0019821a800660866001983638006608960019836c8006615f200198358800660d6e00198241800660c1a00198242800660c060019800380066088a0019800a8006608760019802580066143e0019804b8006615d20019834e800660d9600198349800660cee001982b880066083e0019822380066009a001981ef800660032009382288024e0f36009383938024e143a009382b98024e0cde009383388024e012600b180f2802c6112a00b1840d802c600aa086e8049c109c012704350049c10cc012706c70049c112c012706d90049c2be4012706b10049c1adc012704830049c1834012704850049c180c012700070049c1114012700150049c10ec0127004b0049c17a40127060b0049c111c012702d10049c08a4121d004d821380136086a004d8219801360d8e004d8225801360db2004d857c801360d62004d835b801360906004d830680136090a004d830180136000e004d822280136002a004d821d801360096004d850f80136012e004d832d801361652004d8574801360d3a004d8365801360d26004d833b801360c16004d8223801361292004d821c801361492004d8015801361246004d84798013603ca004d80128013608a2004d83cd801360e4e004d850e8013605a2004d8114801360ae6004d822680136122a044e8012c0034004b03b500124012e1652004b80c38012e0306004b858c81b42005700970015c196c005700150015c10ec0057006f0015c0034005700070015c1114005704350015c10cc00570ae90015c1a74005706cb0015c2be4005706b10015c1adc005704830015c1834005704850015c17a40057060b0015c111c005703fb0015c0c6c005704490015c23cc005709290015c27e40057015104f540096012e0025832d80096002a0025821d80096086a00258219800960d8e002581ef80096129200258037800960b560025830180096001a002582d480096084e002582b880096083e0025842b800960bde0025800380096088a0025857c800960d620025835b8009609060025830680096090a00258225800960db200258305800960c9a002581bd800960b5e002582db800961632002580c1800961492002581eb8009611e6002583ce800960f7e002582ec800960e8a0025828a81bea00330435000cc180c0033000d000cc16a400330427000cc15c40033041f000cc215c00330007000cc005400330a1f000cc10ec003305ef000cc111400330097000cc196c00330433000cc1b1c00330b29000cc2ba400330af9000cc182c0033069b000cc1d9400330069000cc1704003308f7000cc038c0033099d000cc0f5c003308f3000cc0ed4003305d9000cc0c6c00330afd000cc1cec00330379000cc09340033079d000cc1f14003303cb000cc148c0ebd) (ReplayFast.packedGroup 3 0x7550015c1f8c005703dd0015c13fc005707630015c13cc0057087d0015c1d6c005704490015c0e24005709290015c0444005708e30015c237c00570149052a40096002a002581f680096001a0025804b800960cb600258301800960ae20025820f8009615f20025821380096086a002582288009612320025806380096018a0025821d80096087a0025821f8009614ce0025842e800960b460025844e800960cde0025800c800960eca0025811a80096116e002583aa800960fc60025812b8009609d600258279800960b12002583a6800960c72002583ad80096052e002582e880096072e00258144800960bae0025854f80096159a0025815c81e8a00330571000cc2274003305a3000cc107c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6030015c0094005700150015c0fb4005709790015c19fc00570aff0015c109c005705710015c00340057089d0015c0f34005700490015c16a4005704190015c001c005704450015c19dc0057041f0015c2be4005706b10015c1adc005704830015c1834005704850015c17a40057060b0015c111c0057069b0015c1d94005703330015c08e40057) (ReplayFast.packedGroup 1 0x5705470015c10d4005704330015c1b1c005700970015c196c00570ae90015c1a74005706cb0015c1a4c0057))))
def a7 : List (Nat × Nat) := [(10,0xd2827807c01e), (12,0x6941ea0f107202f81760b705782b4144084), (18,0xd283f813c01e), (21,0x6941ce0b005782b013c01e), (37,0x742381974434a0e404201bc09e02f), (38,0x5d10d2810406202f), (52,0x742381955025c0b405282100dc03e01800bc05a00e), (55,0xff07883a01c80e106802c0144070)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67b000ac09f4002b0279000ac2bc4002b0a4f000ac10dc002b06a9000ac2c6c002b069d03654003607da000d8003800360d1e000d821d8003602fe000d808780036080a000d83488003606da000d81b98003606ba000d81f18003615f2000d8358800360d6e000d8241800360c1a000d8242800360bd2000d821a800360866000d8364800360d2a000d8305800361472000d8518800360c76000d82b9800360cfa000d813e8003604f2000d813a8003605be000d81708003601ae000d852780036086e000d821c8003614b2000d800680056002a002581d180096075e00258227800960e7e002580b88009611c6002580b08065a002b0007000ac1a44002b068f000ac0d9c002b0373000ac0d74002b03e3000ac2be4002b06b1000ac1adc002b0483000ac1834002b0485000ac17a4002b060b000ac1d4c002b05c5000ac0e34002b0171000ac238c002b016100cb400360d22000d83478003606e6000d81ae800360bf6000d82ee800360b9e000d81d180036071a07528003c2be4000f06b10003c1adc000f04830003c1834000f04850003c112c000f06d90003c10d4000f04330003c1b1c000f060b0003c111c000f04270003c107c000f05710003c2ba4000f06030003c1a74000f06cb0003c025c000f065b0003c001c001b04450006c0034002b00150012c0fb4004b00250015c00ac012708570049c21740127043b0049c28e40127004b0049c18fc01270b1f0224400ae086a002b8301800ae001a002b8012800ae0b52002b800a800ae07da002b82f7800ae000e002b8222800ae012e002b832d800ae0ae2002b8213800ae00560093851c8024e14620093831f8024e0ae6009382248024e0cde009383238024e012600b181fd802c6021200b1832681102012704470049c182c012704350049c10cc012706c70049c2be4012706b10049c1adc012704830049c2ba40127069d0049c1b2c0127002b0049c10ec012700070049c11140127000d0049c0094012700150049c0fb4012706030049c025c0127065b0049c28e40127063f0049c109c0127044b0049c1b640127060d0049c12140127004b0049c112401270b1f0049c24a401270a310049c15cc0127066f0049c23cc01270a1f0049c17bc012705710049c024c016306270058c1904016303130058c0c64016309f90058c110c016304410058c055c1189009383018024e004a009380068024e0ae20093800a8024e012e0093832d8024e00560093851c8024e1462009382b98024e0cde009383238024e088e009383058024e086a009382198024e0d8e0093857c8024e0d620093835b8024e0906009385748024e0d3a009383658024e0876009380038024e088a009381f68024e0c7e009382138024e08960093836c8024e0c1a009382428024e0096009382248024e163e009384948024e11e60093850f8024e0b52009382f78024e0d260093833b8024e083e0093851d8024e161a009385958024e02ae09f88015c10d4005706030015c0034005700250015c16a4005704190015c0054005703ed0015c001c005704450015c025c0057065b0015c10cc00570ae90015c1a74005706cb0015c1a4c005706770015c15c40057041f0015c1b1c0057060b0015c109c005700490015c2274005709790015c0f340057067f0015c2bfc0057002b0049c1624012700930058c1a6c016307650058c02c40187043d0061c0254018700c30078c10fc01e3087d0078c0e9c01e302570078c112401e307550078c044401e302370078c237c01e3057b0078c036c01e304fd0078c20b401e303eb03d6402c6083e00b182b8802c60c0600b1821a802c6012600b183b2802c6086600b18363802c615d200b1834d802c6012e00b1832d802c60d3a00b18365802c60d2600b18012802c6002a00b181f6802c612f200b1833f802c615fe00b18213802c6001a00b1844e802c6079a00b18024802c60b5200b18003802c6088a00b1833b802c615f200b18358802c60d6e00b18241802c60c1a00b18242802c60bd200b18305802c6088e00b1831f802c6046a00b18224802c60fc600b18494802c6022200b18275802c611be00b1831c802c6029200b1852a8238a012704350049c180c0127002b0049c1624012704330049c1b1c012700970049c196c01270ae90049c1a74012706cb0049c1a4c012700250049c0054012703ed0049c25e40127067f0049c2bfc012704270049c15c40127000d0049c2274012703cd0049c0124012705a90049c001c012704450049c182c012705ab0049c16dc012702530049c1d54012703d90049c13c40127057b0049c1c94012705010049c13dc0127063f0049c1ed40127077f0049c1124012703a10049c0e9c012707ab0049c04440127043f0049c0f541481002b821a800ae0866002b8363800ae012e002b832d800ae15d2002b834e800ae0d96002b8349800ae0c06002b8012800ae002a002b81f6800ae12f2002b833f800ae15fe002b8213800ae0ae2002b8006800ae113a002b81e6800ae0092002b82d4800ae000e002b8222800ae15f2002b8358800ae0d6e002b8241800ae0c1a002b8242800ae0bd2002b8305800ae088e002b80158024e07be009384a48024e012600b1821f802c6018600b1821e802c60c7e00b1843d802c6089200b18197802c6125200b18088802c611c600b184b9802c602920a548049c10d4012704330049c1b1c0127002b0049c0f7c012709490049c025c0127065b0049c2ba40127069d0049c1b2c012706930049c180c012700250049c0054012703ed0049c25e40127067f0049c2bfc012704270049c15c40127000d0049c2274012703cd0049c0124012705a90049c1064012700070049c111401270af90049c1ac4012706b70049c120c0127060b0049c111c0127087d0049c093c012704490049c1bd4012707550049c24a4012701110049c08f40127023f0049c25cc01270a3d0049c15ec012701490049c036c012704fd0049c13dc012707f10049c20b4012704010049c12cc012703eb0049c1ce40d7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x93813d8024e0872009384f7810ba0057092f0015c22bc14cd0025800a80096000e00258347800960876002580bf80096021e002582028009607c6002583488009615f200258358800960d6e0025824180096086a00258219800960d920025834a800960c16002582238009604fa0025813c8009604ea0025821780096149e0025831780096086e0025821c8009611a2002584968009616360025840a800960d9600258021800960d3a002582e4800960d520025833b8009609360025824f81662002b0007000ac1a3c002b043b000ac05fc002b010f000ac1014002b0691000ac2be4002b06b1000ac1adc002b0483000ac10d4002b0433000ac1b24002b0695000ac182c002b0447000ac196c002b) (ReplayFast.packedGroup 2 0x36000e000d834780036021e000d81f1800360d22000d857c800360d62000d835b800360906000d8305800360866000d822380036086a000d821d8003602fe000d800a80036001a009380128024e0cfa009385788024e0d520093834e8024e0d96009383498024e12e20093833b8024e0c0a009384968024e00560093821b8024e04e6))))
def a8 : List (Nat × Nat) := [(3,0x69413c01e), (6,0xff07202d01620ae04f018409e01e), (10,0x5a02c415c09e030813c08001e), (18,0xc105a02c415c09e030813c07c01e), (21,0x6232aa06cc25c0c004001b807c03001780a404000e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c70057c067c015f01dd0057c206c015f08150057c222c015f0a670057c02ec015f00af0411402ce07f200b38003802ce0d2200b38347802ce06ea00b381b9802ce06ba00b381f1802ce00ce00b3833b802ce086a00b38219802ce0d9200b3834a802ce0cf600b3833e802ce04fa00b3816b802ce04de00b3813c802ce04ea00b38172802ce147e00b38527802ce087600b3821b802ce087200b380bf802ce016200b38228802ce012e00b3840d802ce102a00b38029802ce008605c88058c1764016307d10058c1f24016307af0058c165c158100ab81fc802ae07c600ab8033802ae0cee00ab8003802ae0d1e00ab8348802ae15f200ab821a802ae086600ab8364802ae0d2a00ab8284802ae0a0e00ab82f9802ae0cf600ab833e802ae04fa00ab8137802ae04f200ab813a802ae085e00ab851f802ae149e00ab821d802ae086e00ab821c802ae02fe00ab8048802ae0d8200ab8009802ae006a00ab83f3802ae00c600248048c00e4012308a90048c018c00490067821a8019e0866006783648019e0d26006782bc8019e15f6006783658019e09360067835481a7200cb000d0032c112400cb008f0032c0fe400cb03e30032c001c00cb068f0032c1a4400cb0af90032c182c00cb04330032c10d400cb0af10032c17cc00cb06a90032c1a7400cb06cb0032c1a4c00cb00ab0032c196c00cb00650033c09ac00cf02710033c09b400cf04390033c10bc00cf0a3f0033c293400cf090d0033c10dc00cf09730033c036c01250065821a8019608660065857c801960be600658578801960d520065834e801960d9600658349801960cee00658003801960d1e006580bd80196001a0065822480196011e006581f1801960d220065821d801960c0a006580328019e14ce0067803380246012e009184578024610360091821b8024600a200918139810e200cf04350033c10cc00cf0af90033c17cc00cf0af10033c1aa400cf069d0033c1b2c00cf06930033c19dc00cf043b0033c181400cf00ab0033c196c00cf03f90033c111c00cf06b10033c1adc00cf0a750033c001c00cf068f0033c05ec00cf03e30033c1a4400cf04830033c182c00cf044b0033c063400cf0a3f0033c09dc00cf027b0033c10e400cf04370033c014400cf00b70033c22bc00cf08cb0033c019c012300e30048c0794012301cd0048c073c012308290048c205c012300930048c20ac0123091b0048c274c0123003f0048c12b4012304a70048c06e40de10065821a8019608660065857c801960be600658578801960d520065834e801960d9600658349801960cee0065830280196001a0065822480196011e00658055801960cb6006581fc80196088e00658358801960d6e0065853a80196000e006583478019602f6006581f1801960d22006582418019608960065836c801960c1600658213801960122006580c780196147e0065813b8019604f6006582ff8019608720065821b8019600820065804c80196102a00658032802c603ca00b183ee802c6123600b183fa802c6007e09328048c10d4012304330048c2be4012305f30048c2bc4012306a90048c1a74012306cb0048c1a4c012306770048c1814012304210048c0fe4012304470048c1ac4012306b70048c29d4012300070048c1a3c0123017b0048c120c0123060b0048c025c012308150048c229c012300910058c2034016301eb0483402ae086a00ab8219802ae15f200ab82f9802ae15e200ab8354802ae0d3a00ab8365802ae0d2600ab833b802ae000e00ab8347802ae02f600ab81fc802ae07c600ab8348802ae0d9200ab834a802ae04fa00ab8137802ae04f200ab851f802ae149e00ab821d802ae086e00ab804b802ae115e00ab840a802ae00820a66804bc0fe4012f0447004bc2be4012f06b1004bc1adc012f0a75004bc001c012f068f004bc05ec012f0483004bc182c012f00ff004bc0794012f08b9004bc2044012f091b004bc131413a5008f80038023e0d22008f857c8023e086a008f81f68023e011e0097832d8025e0cf6009781378025e0846009782f98025e08760097804a8025e08a2009780688025e01aa0a668047c0fb4011f00070047c1a44011f0af90047c10d4011f008f004bc09bc012f067d004bc108c012f05f3004bc0254012f0451004bc031c012f00c505334025608320095843e802560c7e066a8047c0fb4011f00070047c1a44011f04350047c10ec011f0a390047c18fc1231000d8003800360d22000d83478003606e6000d81ae8003607c6000d857c800360d62000d835b800360906000d821a800360866000d8364800360d2a000d830580036088e000d808780036001a008f82bc8023e0be6008f833b8023e0cf6008f833e8023e04fa008f816b8023e04de008f813c8023e04ea008f816f8023e05c2008f82178023e149e008f83178023e0876008f821b8023e0872008f80bf8023e125a008f80128023e1472008f85188023e1232008f831d8023e04fe008f82c78023e1542008f856781e8a004b08150012c2344004b004302e440036000e000d834780036021e000d857c800360d62000d835b800360906000d8305800360866000d822380036086a000d8047800360876000d800a80036001a002580bf8009608a20025848c80096004a0095833e8025615e200958354802560d3a00958365802560d26009584b8802560cee009583028271a011f00070047c1a3c011f010f0047c0f8c011f06910047c2be4011f06b10047c1adc011f04830047c1834011f04850047c112c011f06d90047c182c011f04330047c111c011f04350047c09bc011f026b0047c09c4011f026d0047c196c011f067d0047c10e4011f042f0047c18bc011f04370047c1084011f0af10047c1aa4011f069d0047c1b2c011f06930047c19dc011f0a4d0047c237c011f09f30047c013c011f00610047c036c011f01890047c062c011f09390047c00fc011f00930047c025c011f0a670047c0254011f008f03ee4025e016600978055820a20127065d0049c198414cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17f0057c1814015f00af0061c0f5c018705ff0061c10bc01870a3f0061c0144018700630061c038c1221005181f18014600ce0051833b80146000e005183488014615f2005183058014610360051801580146086e005181398014608720051846f8014600a200c3806d8030e0cba0a668057c019c015f06770057c1814015f00070057c1a3c015f017f0057c02cc015f04210057c02ac015f06910057c0dd4015f03730057c0f8c015f0af90057c1ac4015f06b70057c120c015f060d0057c1214015f05e90057c182c015f04270057c23d4015f08830057c23ec015f08f90057c1cec015f07450057c1104015f08e30057c113c015f04010057c0ffc015f05ed0057c057c015f0a7f0057c065c015f) (ReplayFast.packedGroup 2 0x1b03e30006c019c001b06770006c001c001b068f0006c1a44001b0af90006c182c001b04330006c109c001b04350006c0fe4001b000d0032c112400cb008f0032c02ac00cb00b30032c108c00cb0af10032c0194015f06a90057c1144015f069d0057c1764015f00950057c1b2c015f070b0057c1c24015f065b0057c10ec015f))))
def a9 : List (Nat × Nat) := [(6,0xe4058827809e01e), (18,0x55409702400dc05001f00c005e02d014808002200e), (40,0xb4c1b3097030016209e037014007c02f010007802200e), (51,0x15fc13c01e), (71,0x1c80e1058827807e01e), (72,0x55404801b80a004101f00c005e02d014806402200e), (73,0x188cb4c1b30a0030010003e01800b4052020), (74,0x7f83c41c80e105f02d01660a2), (75,0x9782780fe05002780f803c00e), (88,0x10007f83c41dc0e1068030417c0a0)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13001fc049c007f00b3001fc178c0891001380338004e0cee001382178004e0876001382e68004e08720013821b8004e086a001382198004e0d92001380488004e0136001382248004e007e001382848004e0a0e001383608004e006a00138009802ae004a00ab803181f9a01370067004dc19dc0137042f004dc10ec013705cd004dc2be4013706b1004dc1adc01370483004dc182c0137062f004dc230401370025004dc079413c5005182ed824d2000b000d0002c1114000b00070002c1a44000b068f0002c0dd4000b03730002c2be4000b06b10002c1adc000b04830002c1834000b04850002c121c000b044b0002c10d4000b04230002c17cc000b00050028c09bc00a3043b0028c014401370909004dc176c0137070b049a4014600ce0051833b80146000e0051834880146000a0051813e80146085e00518137801460876005182e68014604ea0051821c8014604f20051821b80146086a005182198014615f2005182f98014615e200518354801460d3a0051836580146001a00518222801460d1e005181ba8014606e6005181ae8014607c600518358801460d6e00518241801460c160051822580146088e0051801f8014608920051854280146024e005185008014600c6005180a480146004a005181f68014600a2009b852a8026e089a009b849f8026e08a2009b80688026e01aa0a668028c100c00a309350539400fe0872003f821b800fe000e003f8347800fe0c16003f8213800fe0bc6003f82ea800fe1106003f847d800fe11f2003f839d800fe0e8a003f8059800fe0882003f84c7800fe089e003f82f6800fe0012003f84d8800fe0886003f80cb800fe002e003f80cc8211a000b04350002c10cc000b0af90002c17cc000b0af10002c1aa4000b069d0002c1b2c000b000d0002c1114000b00070002c1a44000b068f0002c0dd4000b036d0002c0d9c000b035d0002c0f8c000b06b10002c1adc000b04830002c1834000b04850002c121c000b044b0002c1b64000b060b0002c111c000b04270002c196c000b00510002c1124000b09710002c0014007f0277001fc09ec007f0601001fc09c4007f0439001fc10dc007f00d7001fc10ec007f0403001fc176c007f0909001fc2464007f0451001fc023c007f0151001fc037c007f01e7001fc03cc007f07f7001fc1fd4007f018f001fc046c007f0121001fc110c007f0441001fc0074007f07ed001fc12fc007f09d7001fc2794007f03c7001fc084c007f003f004dc1f6c013704a9035e400760c02001d8200800760992001d856b80076156a001d82de800760eda001d8176800760436057a8002c10d4000b04330002c2be4000b05f30002c2bc4000b06a90002c1a74000b06cb0002c196c000b00510002c1124000b09710002c0034000b04450002c0f8c000b00670002c19dc000b00070002c1a3c000b06910002c1ac4000b06b70002c120c000b060d0002c1214000b04870002c112c000b06d90002c182c000b042f0002c049c000b009b0002c100c000b05db0002c1144000b009f0002c023c000b01510002c036c000b00df0002c0384000b00f30002c1fc4000b01890002c062c000b093b0002c2424000b043b0002c09ac000b026d0002c10e4000b04370002c237c000b003f0002c0014003b07e5000ec167c003b0493000ec123c0b910005800e80016000a00ab8413802ae09660616804fc031c013f00c505334026e00a2009b82248026e000e009b83478026e085e009b80938026e086a009b82198026e15f2009b82f98026e15e2009b83548026e0d3a009b83658026e0cb6009b84b88026e001a009b82228026e0d22009b81ba8026e06e6009b81ae8026e084e009b806b8026e0bee009b80618026e0876009b806d8026e011e009b81f68026e126a09188047c196c011f04350047c10cc011f0af90047c17cc011f0af10047c1aa4011f069d0047c1b2c011f03e30047c001c011f06910047c182c011f083d0047c20c4011f008f004dc185c0137009f004dc026c015704370055c299c015702730055c02dc0871008f80038023e0d22008f857c8023e017a008f805c8023e0872008f85338023e04e6008f804c810da00a3065b0028c10d400a304330028c2be400a305f30028c2bc400a306a90028c1a7400a306cb0028c003400a304450028c001c00a306910028c1a3c00a303750028c0d7400a303e30028c1ac400a306b70028c120c00a3060d0028c121400a304870028c182c00a3044b0028c109c00a308ad0028c178c00a3008f0028c10bc00a3090d0028c02ac00a300b30028c035c00a303cd0028c17dc00a300650028c10ec00a3090900284035e0f7200d783c28035e135600d782bd8035e157200d7817d8035e05de05888061c109c018704350061c0f34018705f70061c02bc087500b38003802ce0d1e00b38348802ce084e00b3821a802ce024a00b3808f802ce088200b3857a8110a015704350055c10cc01570af90055c17cc01570af10055c1aa40157069d0055c1b2c0157065b0055c001c015706910055c0034015704450055c1a3c015704270055c22b40157090d0055c10bc0157008f0055c178c015704230055c0dd4015703730055c0d74015703e30055c25a4015700950055c0f34015705f70055c10ec015700ab0059c036c016700af0059c23ac0167011f0059c110401670af50221402be085e00af81f1802be000e00af8348802be140200af84b9802be087200af8139810da0157065b0055c10d4015704330055c2be4015705f30055c2bc4015706a90055c1a74015706cb0055c0f8c015700070055c1a440157060b0055c20c4015700ab0057c02dc015f06610057c10e4015f0273021b402ae0c1600ab81f1802ae107a00ab820c802ae0cb600ab821a802ae086600ab857c802ae0be600ab8578802ae0d5200ab834e802ae0d9600ab8211802ae000e00ab8348802ae0d1e00ab81ae802ae087e00ab8533802ae056200ab804e802ae11c200ab83e7802ae089a00ab845a8113a00cb00630032c038c1221) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x68f004dc1a4401370427004dc10d4013703fb004dc049c0137011b004dc04840137042f004dc110c01370441004dc180401370091004dc00fc013702e7004dc18a40137079f004dc086c0137020f02bd4024606c6009182dc8024605ee009182de8024605d2009181788024615860788801fc0e04007f089f001fc0bac0bf1000d82e982282000b00070002c1a3c000b06910002c2be4000b06b10002c1adc000b04830002c1834000b04850002c121c000b044b0002c10d4000b03e30002c0d74000b03730002c0dd4000b000d0002c1114000b0005001fc19ec007f067d001fc0b5c007f027d001fc09bc007f0279001fc09d4007f042f001fc10ec007f0051001fc1144007f0909001fc2464007f) (ReplayFast.packedGroup 2 0x5cc001c0173068f005cc01d4017303e1005cc019c01730677005cc2be4017306b1005cc1adc01730483005cc182c01730447005cc10bc0173062f005cc2304017307eb005cc1fc40173012d005cc04dc13a500ab8314802ae0f3e00ab810d802ae041e057a804dc178c01370449004dc001c0137))))
def a10 : List (Nat × Nat) := [(2,0x7202c413c01e), (6,0x1a00c906082d01600a20488238108010), (9,0x100077034019e0c105702b015009e04801fc0dc05002080f806001e), (14,0xd620ee076037c1a00cf066832414409104201ec0ba054), (31,0x8003c41dc0e8068033c19a0c9058028811c084), (40,0x4001fe0e4068033c17c0a2), (50,0xb4c12f06002000a003e018008002200e), (71,0xd985001800b104f00f804001e), (72,0x3c41dc0e906f834019e0cd064828811c071), (77,0xee06f833c1820b004f014408201e), (79,0x6230d981fc08203f), (85,0xd006683241600a2050024411c084), (87,0xb4c1100588278120050017808003c00e), (89,0x3b81bc0cf04f014403c011), (92,0x4f02400fa07903701840bc05002080f805e01e), (107,0x7703901bc0d0067828811c084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf1814d803c6070200f1839f803c60c2600f18206803c6113e00f18299803c6032e00f18179803c605d600f182be803c609a200f1821b803c60c2206d08070c0f3c01c300070070c1a4401c30af90070c1ac401c306b70070c120c01c3060b0070c111c01c304270070c10d401c307f10070c1fac01c301390070c04d401c303ff0070c113c01c309d30070c04ac01c3012d0070c110401c3044d0070c003401c303850070c0ce401c3029b03ae4037e000e00df83478037e00ea00df81f08037e00ce00df833b8037e15f200df83588037e0d6e00df82418037e0c1600df82178037e0c5e00df82e68037e118200df84f18037e03be00df80f28037e100600df844881f9a01a300070068c1a3c01a300750068c0f8401a300670068c19dc01a30af90068c1ac401a306b70068c120c01a3060b0068c109c01a304350068c0f3401a306010068c10bc01a3062f0068c230401a309e30068c077c01a301e50068c200c01a3089103f3402e6000e00b98347802e600ea00b981f0802e6000a00b9821a802e60d2200b982d3802e6013600b982f1802e6089200b98033802e60cee00b9857c802e60d6200b9835b802e6090600b98305802e6084e00b98062802e6017200d181e6803460c0200d1821780346118200d184f18034603be00d180f280346100600d1844881f9a01730007005cc1a3c01730691005cc001401730435005cc169c0173009b005cc014c01730307005cc02e401a3044f0068c0d1401a303810068c102401a300750068c182c01a305e30068c112401a30af90068c1ac401a306b70068c120c01a300c50068c27c401a301970068c0f8401a300670068c19dc01a3060d0068c121401a305e90068c111c01a304270068c024401a304410068c199c01a300d50068c0be401a302f70068c2adc01a303010068c15ec01a305890068c2b5c01a3053f0068c154c01a3032f0068c1dec01a308e30068c034401bf012f006fc10bc01bf08c102ba403560b7a00d583c4803560a760ac28068c10d401a300070068c1a4401a3068f0068c169c01a303070068c024401a306670068c001401a305e30068c112401a300c50068c026c01a304030068c2be401a306b10068c1adc01a304830068c183401a304850068c17a401a3060b0068c109c01a300c70068c1da401a3078b0068c1dac01a302e30068c0b6401a302f90068c0bdc01a30ab70068c100401a3057b0068c162401a3053d0068c14fc01a307f10068c13b401a3032f0068c07b401a3074f0068c238c01a307f70068c06cc087900c780038031e0d2200c781838031e086a00c782d38031e0d1e00c7857c8031e0d6200c7835b8031e090600c783068031e090a00c782258031e0db200c782138031e044600c7810d8031e087200c782bd8031e02ce00c780b68031e0b0200c7817b81b4a018b00070062c1a44018b03070062c10d4018b04330062c1b24018b04270062c0f5c018b003b0062c18bc018b00370062c1804018b06290062c1e7c018b02210062c21cc018b05070360402e6000e00b98348802e6060e00b98347802e600ea00b982f1802e6089200b98201802e6086a00b982d3802e6000a00b9857c802e60d6200b9835b802e6090600b98306802e6090a00b98225802e60db200b98305802e6088e00b98213802e6017200c5822680316018a00c7806380346032e00d180d18034603de00d184f8803460fee00d183fa8034607ae00d1831780346039600d1830080346015600d184e9803460f3e00d1822080346025600d1826280346078e07fc8063c112c018f06d90063c2be4018f06b10063c1adc018f04830063c1834018f04850063c001c018f06910063c1a3c018f00050063c10d4018f05a70063c02e4018f044d0063c0314018f03070063c01d4018f03e10063c178c018f04490063c100c018f00670063c19dc018f060b0063c109c018f04090063c0e04018f03430063c17e4018f03490063c10e4018f00c70068c1b4c01a3015d0068c110401a3003f0068c0bac01a303cd0068c180401a3042f0068c18bc01a308c10068c25dc01a309e30068c0ffc01a301df0068c253c01a303c704014031e07c200c7802a8031e039200c783fa8031e119600c780f28031e0dd600c7840c8031e092e00c7824781722018b04170062c0c1c018b05e30062c1034018b01650062c05a4018b03810062c1b4c018b03390062c0bdc018b06670062c1e24018b078b0062c2b0c018b0523055f402e6000e00b98348802e6060e00b98347802e600ea00b982f1802e6089200b98201802e6086a00b982d3802e6000a00b9857c802e60d6200b9835b802e6090600b98306802e6090a00b98225802e60db200b98305802e6088e00b98213802e6017200c5830080316017a00c580f780316018600c580cb80316081a00c580b28031602d200c580b880316070200c5836980316087200c580488031605ee00c58111803160cce078a8061c001c018706910061c0c1c0187068f0061c109c018704350061c10240187015f0061c00fc088100bd83fb802f60fea00bd80d8802f6039609d28029c001c00a7068f0029c01d400a705e30029c112400a704030029c019c00a706770029c1a4400a70af90029c1ac400a706b70029c120c00a7060d0029c121400a705e90029c182c00a704270029c10d400a703710029c0f0400a703bd0029c0b9c00a708e30029c113c00a700b90029c180400a706290029c0f2c00a700bd0029c110400a7012f0029c057c00a700c30029c088c00a7021b0029c10e400a706730029c05c400a700bf0029c014c018b01970062c0674102d00c382278030e000e00c383478030e15f200c383588030e0c1600c382218030e14fe00c3809c8030e032e00c380d481fba017b079f005ec0f1c017b0007005ec1a3c017b0075005ec019c017b0677005ec1a44017b0af9005ec1ac4017b060b005ec109c017b0435005ec1f34017b00ab005ec083c017b0437005ec29fc017b0675005ec0584017b00a1005ec010c017b0197005ec066c1091) (ReplayFast.packedGroup 4 0xe18003803860d2200e1818780386088600e182f180386089200e1820180386000a00e183478038615f200e18358803860d6e00e18241803860c1a00e1824280386089600e1836c803860c1600e184f88038601c200f180f6803c60fee00f183fa803c6082200f1820a803c601e2010382208040e01ea010382268040e01fa010380cb8040e0bfa010382048040e086e010381508040e0c260103829a8040e0dfe0103828a8040e0a22079e807ec0f3c01fb0443007ec001c01fb068f007ec2be401fb06b1007ec10d401fb040d007ec05cc01fb016f007ec29fc01fb0439007ec0afc01fb073d007ec171401fb0ac3007ec2acc01fb0385007ec08c4114500f580af803d6032e00f580b582a2201e304030078c182c01e300050078c178c01e304490078c110c01e300070078c1a4401e3030f0078c038401e301ed0078c1fd401e304150078c1fdc01e30af90078c1ac401e306b70078c120c01e309f10078c0f3c01e306650078c1a3c01e3060d0078c121401e305e90078c111c01e304270078c10d401e3000d0078c142401e300f1007ac238c01eb00bd007ac06c401eb044f007ac1a2401eb02bb007ac14d401eb053b007ac2acc01eb073d007ac0d8c0add00f18208803c6086a00f18003803c60d2200f182d3803c6000a00f18347803c615f200f18358803c60d6e00f18241803c60c1a00f18242803c6089600f1836c803c60c1600f18213803c60672))
def a11 : List (Nat × Nat) := [(41,0x80837c19e0c105802780dc05002080f805e01e), (92,0x72037c19e0cd06082780fe06e02080f805e01e), (94,0xd6217e04001fc0fa07903701780a803e), (97,0x2000ee067833416009e04701e40d201e), (98,0x67833416009e030810404201e), (99,0xe4067833413c09104682240da01e), (104,0x33c13c08f03f81b80c205002080f805e01e), (106,0xee076037c1a00cf066832818808e), (111,0x13c09003f81b80c205002080f805e01e), (112,0x8003901be0cf066030413c09104701fc0dc05001f00c004001e), (122,0x3a11c0c2fc17007202000fe07903881b80bc050026812407c030), (126,0x2000fa07c83801be0d0066030416009e04882380da01e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4490078c046c088500e58003803960d1e00e5834880396084e00e5821a80396010200e5803c8039600ea00e5821780396087200e5821d803960ada00e581a780396059600e5812781de201c3038b04284037e0f5e00df83a98037e0a7a0ac2806cc001c01b3068f006cc1a4401b30427006cc10d401b3007d006cc020401b30075006cc10dc01b3042f006cc10ec01b3056d006cc08d410c500b7832d802de00f200b7805b820c201a301510068c0404125500c783b48031e0eda00c783df8031e0a02057a8061c088c0187022103cb4026e0ed6009b83c48026e0436009b85538026e0ad20aba8031c072c00c70a750031c05ec00c707f5001dc18b4007701df001dc07ac007708c9001dc200c00770811001dc122c0b91003982fb82202006b03d7001ac00d400730ac7039d4000e0b9a000381e78000e11a2000382e48000e000600398401800e600c60039840d800e6112a0039802a8183a006f0233001bc00dc00730063001cc206c00730815001cc0f74007303d9001cc1c54007302dd03c6400de1006003783f3800de078e003781e5800de0afa0037816e81c5a006b03d7001ac00d4006f0039001bc1d14006f0861001bc0c740d81002f82ed800be05fe002f8017800de006e003b801d810ea005f0ab50017c14d4005f053d0017c2be4005f06b10017c1adc005f04830017c111c005f0ad70017c176c005f04510017c178c005f04490017c0c14005f02ff0017c0014005f04350017c001c005f06910017c169c005f009b0017c100c005f03f50017c1a3c005f060d0017c1214005f05e90017c121c005f044b0017c1b64005f060b0017c109c005f01890017c062c005f09090017c24ec005f043b0017c02e4005f03ed0017c0b54005f02c50017c0b1c005f02db0017c10fc005f043d0017c073c005f002f0061c238c0187009d0061c06cc018707f30061c07c4018701e90061c16b40187083f0061c1104018704cf0061c014c018704430061c0244007d0053809a8202a005f0af90017c1ac4005f06b70017c120c005f04470017c2b5c005f03f50017c019c005f06770017c001c005f06910017c109c005f04350017c184c005f03390017c0cbc005f04410017c1624005f02f70017c0bec005f04430017c19cc005f01350017c0394005f002f0029c2b6c1015003b857c800ee0d62003b835b800ee0906003b8223800ee000a003b821a800ee000e003b8348800ee0b4e003b8213800ee0bee003b845f800ee156a003b856b800ee0bb6003b8228800ee0172003b8162800ee087e003b80e7800ee05b6003b816a800ee07da003b829a800ee0a7a003b82f1800ee0892003b804d800ee0806003b8347800ee0c16003b83fa800ee03de003b801d8014e0c26005382048014e0676005381978014e086e005382c48014e00fa0053817b8014e0ad2005380cb8014e08860053807e8014e0c5e08c2801dc001400770435001dc001c00770691001dc169c00770427001dc17dc007708bf001dc100c007700b9001dc0fb400770af9001dc1ac4007706b7001dc120c00770447001dc2ad400770ad7001dc176c00770451001dc0b140077043f001dc073c0077060b001dc1fd4007701ed001dc0b6c007705e3001dc11240077009b001dc1a3c0077060d001dc1214007705e9001dc238c0077003b0029c18bc00a708c30029c1fac00a704430029c04bc00a704410029c0244007d003b857c800ee0d62003b835b800ee0906003b8306800ee090a003b82f4800ee11c6003b821a800ee084e003b82fb800ee000a003b8003800ee0d22003b82d3800ee0136003b8187800ee00760053829d8014e0b7a0053805c8014e05b20053816d8014a01730779005cc1d5c01730503005cc15ac0173057b005cc08fc0b11005380038014e0d22005381878014e15f2005383588014e0d6e005382418014e0c1a005382428014e0bd2005384718014e086a005382138014e0bee005382f18014e0892005382d38014e000a005383478014e0c16005384268014e0f3e005380818014e0446005380638014e018a005380618014e0872005384f88014e00f20196801dc001c00770691001dc0c3c00770435001dc109c007705f7001dc0014007705a7001dc026c007705e3001dc112400770403001dc1a3c00770af9001dc1ac4007706b7001dc120c0077060d001dc12140077044b001dc1b640077060b001dc111c00770689001dc2ad40077012d001dc06c4007707f7001dc07c4007701ed001dc1fac007703d7001dc03640077084d001dc1e7c00770841001dc160400770161001dc056c00770159001dc15ec00770437001dc1b44007704f903e1400de000a0037821a800de000e00378348800de0b4e0037804d800de0bc600378224800de080600378228800de00ce0037833b800de0d1e0037857c800de0d620037835b800de090600378306800de090a003782f4800de0c1600378223800de084e0037803a800de123200378029800de017200378068800de01be00378187800de01c2003781eb800de00760037801b803c60f3e00f180788043e11c6010f80818043e0d12010f855a8043e025a010f80d88043e0b7a010f82c08043e0fee010f81f88043e0cea010f80f28043e0dce010f82488043e091a08148081c0c3c0207079f0081c18a4020705a70081c14ec020705bd0081c13ec0207057b0081c2af40207020f0081c15fc020705470081c157c0207077301c0403c6000e00f18348803c6061e00f18314803c6079600f183cf803c6088600f182f1803c6089200f18347803c615f200f18358803c60d6e00f18241803c6086a00f18219803c60d9200f18305803c6088e00f18213803c601e20103856b8040e0a760103809a8040e0b7a010381fa8040e09f6010382bd8040e157a010381078040e0afe010382b48040e08820103821b8040e01fa010382fe8040e034a07e88078c0c3c01e30ab50078c16f401e305810078c15ec01e302170078c1b0401e302a30078c145401e302130078c17d401e306f90078c0cbc0c25) (ReplayFast.packedGroup 3 0x10b83588042e0d6e010b82418042e0c1a010b82428042e090e010b836c8042e14e6010b852a8042e03da010b83fa8042e0fee010b80d78042e0366010b83078042e039a0a668082c1a44020b03370082c17cc020b029d0082c164c020b03870082c19f4020b04f50082c0f04020b05f5039f4040602f2010180bb8183a01fb030f007ec09ec01fb089b007ec1e7c01fb021102eb403c6000e00f18347803c60d2200f1857c803c60d6200f1835b803c6084e00f181fd803c601e200fd8222803f6128600fd8082803f6021600fd81da803f60bfe00fd82ec822c201e303fb0078c001c01e3068f0078c1a4401e304270078c10d401e303f90078c180401e3034d0078c176c01e308ad0078c220401e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfb807d8048613fa012184e980486097a0121826181ff2022f03090442404460ba600fc8087c09e4021f02a10087c15f4021f05870087c1cfc021f05150087c14e40dfd) (ReplayFast.packedGroup 0 0xfb805d8207a01df07fd0077c15d401df04c304e94005e002e00ef83f2803be01de))))
def a12 : List (Nat × Nat) := [(1,0x74238b95501ca06e028012407c03001780b4040011), (11,0xd620cc03881a00be05402801340920300168080022008), (23,0x72037c19e0cb060827808201e), (26,0xb5010007883841bc0d00668104042011), (27,0x7603a01ca0c105802b415206e028010407c030017808002200e), (28,0x7703781a00cf06682bc144084), (29,0xaa817f06701b80bc05002780c0040011), (41,0xa601b00c205b0280134094044), (49,0x1a74aa80ce04001fc0fa07102d81500a004f01f00c0040011), (77,0x7d83b01b80d00670334188091), (91,0xa0030010007101f00ec05a020), (92,0xee072032c17c0b0057828811c084), (97,0x3341800bd05d02d012208d), (99,0x1d80dc06803341600a20500244118084), (104,0xd6214104001b80c2054028013c04000e), (108,0x3fc16e0b004f010406201e), (111,0x2000ff07d03b81ba0be), (112,0x4001fe0f9074035c152099), (114,0x3fc1760b004f010406201e), (119,0x6b10b00520100068030817c0b00540280124040008), (120,0x1fe0b404f02440a201e), (125,0xbe02000fa07a03a017008203b), (126,0xf106782d01520a2050024411c084), (128,0xe8471707281c40de02f), (129,0x2000f807883901be0d706783301600a2050024411c084), (130,0x6230d203e41ca0c806382d41600a9), (133,0x188cb4c1b307f039410007f03c81c80dc06102a014007c020), (135,0x2000f907a03c41d00e006403041520a4), (136,0xf106783041680a9051024411c084), (139,0x7883b81bc0cf064828811c084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff823e803fe08f200ff84c6803fe08f600ff82d4803fe0bb200ff81c6803fe070600ff8394803fe10be00ff847781cd2011703d70045c29bc01170ae50045c2b7c011700d30045c1abc011706b70045c120c011704210045c108c011704630045c0a04011706230045c19dc011704770045c038c01170a670045c103c01170aed0045c1b640117008b007fc11e401ff05c3007fc19fc01ff012d007fc027401ff08fd007fc04dc01ff047d007fc16a401ff034f007fc29ac01ff0aef007fc03fc02ff081b00bfc249410290137847e804de081e0137801d804de14de01378572804de15be01378353804de0d3a01378362804de0d2a01378576804de0db201378511804de140a01378485804de107a01378535804de119a0137825d804de0b4606a48096c188c025b067f0096c29bc025b0ae50096c2b7c025b00d30096c1abc025b06b70096c120c025b06770096c11dc025b040f0096c0d44025b034d0096c2bbc025b047d0096c2334025b09ff0096c26fc025b08070096c1fec025b081b0096c2054025b04990096c12440b91008b823b8022e15ca008b856f8022e01a6008b83578022e0d6e008b82418022e14c6008b85378022e081e008b832d8022e025a008b804e8022e069a008b823e8022e01e6008b84f08022e107a008b8045820c2025b0a6f0096c2b94025b0adf0096c034c025b06af0096c1adc025b04830096c188c025b06770096c11dc025b040f0096c2bb4025b06d90096c196c025b00d10096c271c025b083d0096c20c4025b047d0096c022c025b05a90096c055c14d500e382158038e0ae6042c805dc0f3c01770659005dc1394017704e7005dc18ac0177022503b34029e0cee00a785268029e0bd600a7832c82be2013b0469004ec15cc08e9009985728026615be00998353802660d3a00998362802660c2e00998361802660d3200998351802660a120099828381b02011704210045c12ec01170a970045c1fac011707f10045c12a4011704b30045c185c011706c30045c1a640117008b004cc1a9c013306a3004cc1a7401330509004cc141c013306c503604022e0966008b82548022e0c2e008b83618022e0d32008b82108022e0976008b85378022e081e008b83588022e0be6008b835b8022e0d52008b82418022e0d3a008b83628022e0b32008b833b8022e0132008b81a68022e069e008b83438022e0d56008b83028022e125a008b840d8022e102a008b80538022e01160a66804cc1ac4013306b7004cc120c0133060d004cc1214013305e9004cc1084013304bb004cc17cc013306a9004cc1004013303ff004cc0fac013303e7004cc108c013300bb004cc0f9401330099004ec027401c7066b0071c1a7c01c708e30071c161c01c706130071c155401c707050071c2b5c01c701370071c239401c7073d0071c0e0c01c703a502c4402ee0d6200bb835b802ee090600bb8306802ee090a00bb82f4802ee07fe00bb81f5802ee0d0600bb8533802ee0ae600bb805d8038e11ca00e382c88038e0e7a00e382b18038e155600e383448038e025a00e384718038e070600e383098038e072205888054c1004015303eb0054c1054015301d50054c1cf411c9008d832d80236013e008d82108023601c6008d80f280236107a008d8418802360fee008d83fa80236011a00a980548299a02fb00a900bec029c02fb07f500bec07941035017b82f0805ee0b9608fa80bcc037402f300db00bcc1fec02f304a30401405de09360177824f805de15e2017782cc805de0d4e0177834e81b1202e7017b00b9c07f4032d012584fa8049604d601258427804960ef201258127819aa001301250004c002402e7007f00b9c23b402e704ad0423405c60d4e0171834e805c60d2601718362805c60d86017182bc805c60d46069880b7c14a402df0adf00b7c114c02df052700b7c09d402df034903d9405b6060e016d82d38220202d7045900b5c152402d7054500b5c152c02d7045b00b5c058402d706d900b5c19dc02d706d700b5c058c02d706cd00b5c1ab402d706bb00b5c19e40d690169825a805a6096e059e8027c10c4009f04570027c1174009f08ed0027c0024009f0ae30027c0284009f004f02ca4034e0d4200d3834c8034e0d8600d385738034e15e606808067c2bac019f060d0067c1214019f05e90067c1b6c019f06d90067c103c019f068f0067c107c019f09b30067c214c019f0b110067c193c019f03b7036740326019200cf80678034e01a60169833d805a60d5e016982b981aca02cf017d00b3c11fc12110011826f8004609ba0011833b800460cfe00118339800460b9a0011800881f9a007b0485001ec1834007b0483001ec1adc007b06b1001ec1a9c007b069d001ec19dc007b0ae1001ec1b14007b067f001ec240c007b003d00b3c2be402cf08890346405960356083e8020c01040fb9016383508058e0d320163834b8058e0af2016383408058e09360163824f8166202c304e300b0c138402c3042900b0c19d402c3048903394057e0a82015f82a181b5202bb045f00aec05f408a9015b8212819a202b303ef0336405560a0e0155828480556093a0155825081b0202a7095700a9c21e402a7078500a9c16f402a7038f055a4053e14a2014f85128118a029b052d00a6c14c4029b057100a6c1a44029b050700a6c1cfc029b074100a6c0ce40dfd014b83578052e0b1606b2809fc11f4027f058b0237400ce0742003381d8800ce0e7e003383a0800ce066a00f68018c00cc006300310360404c60cb60131838d804c60e3a0131813e81caa025f02bb0097c14bc025f0423033e400b615ae002d8016804be0296012f856c804be1486012f83fc804be092e012f824681722025702bb0095c107c0257068f0095c1f04025707510095c0b24025702d50095c1e540257042503344049e074207b0807bc162401ef05b9007bc0cbc0df900e98408803a6101a00e98074803de01da00f784e9803de01ee05c88090c0ffc0243012d0090c1a24024302e90090c18cc024307810090c13ac0af5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12d80ff804b608f2012d82e1804b60cfe012d84de804b6142a09448045c0f5c01170a6f0045c2b9401170adf0045c034c011706af0045c1adc011704830045c188c011706770045c11dc01170a670045c10840117040f0045c2bb40117012d0045c11f4011709ff0045c2814011709210045c20f4011704bb0045c1df40117008b009bc1a3c026f09b3009bc29a4026f05a7009bc0274026f0b23009bc2cb40ddd008b81eb8022e14de008b81aa8022e06ae008b81ac8022a025b03d70096c29bc025b0a670096c2b7c025b05a90096c0d4c025b0a690096c1a3c025b03550096c0d5c011500ff81ac803fe06ae00ff8231803fe084600ff856f803fe0cb600ff80fe803fe041200ff8101803fe040e) (ReplayFast.packedGroup 2 0x22e07ae008b85378022e0842008b82118022e08c6008b81408022e0c46008b80718022e14ce008b82078022e15ca008b856f8022e0cb6008b8045803fe01fe012d8347804b60b06012d8534804b60d46012d82d3804b60b46012d82d4804b60d32012d804e804b6130e012d823e804b60d86))))
def a13 : List (Nat × Nat) := [(4,0x4400e2049014807402200e), (8,0x57e088024010e05002680c005e020), (22,0x35895502c20d703d01780b805401f00ec04001f), (24,0xb5009c04c018404201f), (25,0x8003fc1fa0fb07c83d01e20e005f82e0144098), (30,0x3811bb4afc0f1077033c1680a20480210082021), (32,0x9401a007003701800bc052024), (39,0x1f00c805402400e2030014808c04000e), (69,0xd983bc1800ba050814007c03a01b00c003e00e), (70,0xc461b3097830010007f0370178060020), (76,0x62206000d0038018), (78,0x1b30670138074036), (83,0xc4457e06802d01600a9051021009e00f), (84,0xe8210007601ec0ba03d), (93,0x3401680b0054828813e091), (100,0xcbc6210d200fc05e01f), (103,0x6b131103c41c80d006683041680a204201c00de02f), (105,0x1880144022), (113,0xd98214074036), (116,0xd625540a701b80bc054028013c09200e), (123,0x7883a81d20e40700364144098), (144,0xd620ee06f034019e0cc064828811e08403c81840b2054), (146,0xf107702d01660af056827c11c087), (147,0x4001fe0fd07b03b81d60de), (149,0x8003fc1fa0f607a03c41dc0de06082d4148041), (151,0xd203f417a0b5), (152,0x2000f107002f81780b804f0270130040), (159,0x1b307f02e816c07e), (165,0x65e31086cc1740b6), (166,0x4001f20f6070035816a0b3), (167,0x1ac4aa811e05d02d80bc05401f008003e00e), (169,0x7f03e41ee0ee068033c16c08e), (170,0x16a016a055), (172,0x3301900c5), (173,0x3c41820ba05b02cc0e2041), (174,0xfe05701c40de023), (175,0x74038a83940d4066), (176,0xaa80a3), (177,0xc4057f), (178,0xbc02000f20760340194070035), (179,0x71707f01c40de02f), (180,0x25006801800a4046008), (181,0x5181a80cc064), (182,0x7883901bc0cf066828811c084), (183,0xf1066828c11802c), (184,0x6222bf8288068022), (185,0x17003f81c40d8068028013c082030), (187,0x57f0d9828806a022), (188,0x28205e02800f806002000f806402200e), (189,0x4001f20e106802d013e084), (190,0x2000fe06e02f00f807a03b01980c005e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d832d801b60c46006d833f801b60ba6006d802b801b60d1e006d820e801b614ce006d84a2801b600ba006d84ca801b60b56006d826d801b60b06006d83be801b6035a006d8073801b60106006d8052801b614d2006d84d9801b607c6006d8295801b6144e006d83e2801b60f3a006d804e801b60af6006d8290801b601d6006d81e2801b60c6a006d830f801b60f52006d81e9801b60c6e006d81fb801b6082e006d8422801b60eea006d81ff801b60e0e006d83ef801b60ffe006d80e181f4a00af03e3002bc108400af0423002bc118c00af0281002bc188c00af00e3002bc299c00af052b002bc12e400af00570036c2bbc00db09b50036c01d400db00770036c01cc00db006d003dc196c00f7067f003dc265400f70461003dc0a4c00f705d3003dc01e400f7028b003dc01ec00fb07bd003ec0af400fb05d7003ec084400fb078f003ec1d3400fb0265003ec0dac15ed007b82e9801ee06ca007b81b4801ee06e2007b8169801ee0e9a007b8451801ee041a007b8113801ee0af6007b827f81dfa00f3065b003cc174c00f30793003cc1e4400f302bd003cc0da400f30371003cc175c00f30af7003cc084400f3026502be4015e00ae007981f1801e6084200798211801e608c600798140801e60c4600798071801e600f2007b81ed801ee00fe007b803e801ee0b4a007b807f801ee0cfe007b832d801ee08c2007b8348801ee0ba6007b8541801ee0dee007b820d8262a00f30057003cc0f8c00f30421003cc108c00f30463003cc0a0400f30623003cc038c00f3052b003cc265400f30235003cc01e400f705ab003dc1a4400f705a3003dc01ec0103065b0040c02040117067f0045c15b4011706490045c192c011702530045c0944011702850045c16240117057b0045c0ccc0117020d03a6401ee0a56007b82d5801ee0d22007b82d1801ee046a007b837b801ee0c96007b83aa801ee1166007b8129801ee06660588803cc118c00f30995003cc08d400f303e1003cc015c00f303e3003cc108400f304b9003cc108c00f3052b003cc034c00f306af003cc1adc00f30483003cc0a0400f30623003cc19dc00f30477003cc038c00f304db003cc1b6400f30461003cc01ec00f300790045c19fc0117065b0045c15b4011706f70045c0a4c011705770045c192c011703dd0045c159c0117040f0045c168c011705b50045c16cc011707630045c1624011706910045c25440117009d0045c11f4011709550045c0f24011704df0045c101c011705550045c107c011705830045c2714011703c70045c085401170a750045c286c011705c90045c1d3c0117077d0045c0fec011706850045c2cac011703d10045c021c011700ed0045c20cc0db9005781f18015e0842005782118015e08c6005781408015e0c46005780718015e14ce005782958015e0972005785348015e0d22005780838015e00ae008b85778022e01fe008b84ca8022e0466008b80458044e08c2011381ac8044e00f60113803c8044e0cfe0113832d8044e0ba60113837b825b2020f0a670083c29a4020f06910083c0f8c020f04210083c108c020f04630083c0a04020f06230083c038c020f052b0083c12e4020f01070089c2bbc022700750089c01dc022700730089c01b40227065b0089c19fc022709950089c1184022702930089c174c022703370089c1e340227023b0089c0a2c0227057b0089c1e44022707930089c086402270371057b4041e14ce010785348041e0d22010781f18041e0842010782118041e08c6010781408041e0c46010780718041e0a560107807f8041e132a0107819b8041e046a010782dd8041e0f1a010781498041e050a0107832d8041e01020107803c8041e0cfe010782308041e0ada010781068041e0aee01078128815ea01ff03e3007fc188c01ff052b007fc01fc01ff007d007fc169401ff067f007fc196c01ff0461007fc174c01ff056d007fc1bdc01ff087f007fc0dc401ff035b007fc1e4401ff028703ab4022e07c6008b83118022e0466008b82308022e00f6008b803c8022e0cfe008b832d8022e0ba6008b837b8022e05260790802bc01cc00af006d002bc265400af023302304011607ae004585378011615ca0045856f8011601a600458357801160d6e00458241801160c1a00458242801160842004582118011608c600458140801160c460045833b8011608ee004580718011614ce004582078011615da0045836c8011601160045807f80116020e004583478011606aa004581ab8011606ba00458089801160b4e004581a88011615de004581a68011608fa004584df8011612420045840d80116102a0045841e801161062004581f38011607d60045802180116008a0057835c8015e023e0057808d8015e0cfe005782e1811e2008703d90021c0f740087078d0021c1c540087061b0021c197c0087004302e4401161036004581ee80116102a00458243801160c460045833b8011600d200458230801160466004583bf801160c360045810e80116008a005783398015e00ae060e8089c038c022709430089c0274022705c30089c044c0cfd010785378041e15ca0107856f8041e01a6010783578041e0d6e010782418041e0c1a010782428041e0c460107833b8041e08ee010782078041e15da0107836c8041e083e010782c18041e1366010785348041e0d46010782d38041e0b46010782d48041e0d32010784c38041e15de0107823e8041e0d86010785258041e137e010780348251201ff03fb007fc0f5c01ff0a6f007fc108401ff0423007fc118c01ff0281007fc188c01ff0ae5007fc2b7c01ff00d3007fc1abc01ff00e3007fc299c01ff065b007fc106c01ff0191007fc1a3c01ff041f007fc29a401ff05a7007fc16a401ff009d007fc11f401ff01ff007fc07dc01ff01fb007fc11e401ff098d007fc11ec01ff05c3007fc19fc01ff010d007fc041c01ff0685007fc1ae401ff031f007fc0ce401ff0345007fc0c9401ff07c7007fc0ddc01ff0985007fc21dc01ff051d007fc09840f2d) (ReplayFast.packedGroup 4 0x1f823b8007e0846001f82108007e08c6001f81408007e0cb6001f83858007e08fa001f825c8007e0a56001f80698007e0d5e001f835b8007e0906001f802b8007e0d1e001f83868007e000e001f84ff8007e0516001f81468007e07da001f80718007e0c46001f833f8007e0ba6001f84ca8007e0526001f85338007e0b06001f83518007e0d32001f83618007e09b6001f83be8007e010a001f85348007e12fe001f81f18007e0c1a001f82428007e0bd2001f833b8007e0f7a001f80368007e0e9a001f81068007e0422001f82bd8007e0cea001f82eb8007e0d7a001f81e48007e07aa001f82928007e0582001f800f801ce145600738472801ce10be00738471801ce03ea00738540801ce03c2007383fd801ce0c6200738312801ce0f6e0073823c801ce15960073818d8167200db06230036c19fc00db00570036c1a3c00db09950036c16ac00db04230036c14ac00db04210036c12e400db0a670036c118c00db02810036c160c00db06a30036c1a6400db06c30036c29a400db09b30036c107c00db097f0036c034c00db06af0036c1adc00db04830036c183400db04850036c17a400db04770036c038c00db04db0036c1b6400db04090036c0ccc00db05f10036c0cec00db024d0036c1b4400db06850036c199c00db094d0036c238c00db01af0036c01b400e703fb0039c0c6c00e7030f0039c1a2c00e7009d0039c189400e701f904e3401b601c6006d8210801b60846006d8231801b60502))
def a14 : List (Nat × Nat) := [(15,0xd9840017e0ba037010007403601880a002000e), (33,0x31115501d80e805e02e81700b005200bc056027), (34,0x6cc1de0c005d028407c03a01b00c003e00e), (43,0x3660ba03880e806c031), (60,0x3c417c0b805a02c015a0a904882100e2040)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x966803bc16a410d100758434801d610ce04628039c272400e7041f0039c149c00e7041d0039c12d400e705830039c15c400e7006d0039c1fc400e707eb0039c1b0c00e7013b0039c04e400e701350039c1a6400e70b290039c273400e706a30039c299c0ce1006d83f8801b613ba07ea802dc183400b70485002dc17a400b706db002dc106c00b709cb002dc22ec14e50059832d80166146e00598211801660a560059821080166097200598140801660b0600598351801660d32005983618016613660059820f8016601a600598357801660d6e00598241801660c1a00598242801660bd200598472801660b4e0059826d801660db6005981eb8016600b2005b802f8016e00da005b81fd8016e06de005b81848016e0616005b81838016e0d0a005b83458016e0dea005b835c8016e0bce005b80ba8016e12b2005b85778016e1402005b80a48016e03ae005b845d8016a00db04230036c14ac00db041f0036c017c00db03d70036c196c00db09b30036c169c00db041b0036c108400db04b90036c034c00db06af0036c1adc00db04830036c183400db04850036c11dc00db04db0036c1b6400db0a0f0036c26bc00db0aef0036c0f3400db05e70036c001c00db06f50036c28c400db03b50036c20c400db047d0036c2c441241005f82d38017e061e005f8300826ba00b303d7002cc28ac00b305ef002cc160c00b3041f002cc108400b304b9002cc108c00b3052b002cc034c00b306af002cc1adc00b30483002cc183400b30485002cc17a400b308e5002cc169c00b3041b002cc136c00b306d9002cc177c00b305db002cc178c00b30007002cc11f400b30711002cc1a2c00b306f5002cc260400b30413002cc0cfc00b30857002cc0c3c00b30831002cc1f6400b3037d002cc076400b3040d002cc016c00b30821002cc1ae400b301c9002cc0d0c0da5001f82118007e0a56001f82d38007e132a001f82108007e08c6001f81408007e0c46001f80718007e14ce001f825c8007e07c6001f802b8007e00b2001f83478007e051e001f81458007e050a001f800f8017e083e005f82d58017e15de005f81638017e0e12005f82fb8017e0cb6005f83248017e12d6005f83798017e0cfe005f80238017e061e005f807e8017e141e005f81cc8017e0b7a005f829d8017e154a005f85618017e00ba005f802f801b61456006d8388801b6067e006d831c801b60e86006d828781bfa00bf034b043b401760a3a0796802dc160c00b7041b002dc108400b704db002dc28ac00b708e5002dc1c4400b70139002dc104c00b707d904214016600ae0059834780166083a0059853380166128a0059802c8016e00ba005b802d8017e132a005f82d58017e0846005f82958017e0842005f825c8017e08c6005f81408017e0b06005f83518017e0d32005f83618017e09b6005f83be8017e010e005f85348017e1366005f84bf8017e07c6005f80698017e0d5e005f835b8017e0906005f83068017e090a005f82f48017e0c46005f833b8017e08ee005f80718017e0db2005f802f801b60cfe006d8035801b612d6006d8577801b60cb6006d82d1801b6113a006d811a801b61382006d8149801b60fc6006d83aa801b612fa006d82f2801b61166006d804e801b609be006d81e2801b609de006d8003801b61282006d8204801b60666006d82f8801b60676006d847e801b60ce6006d83b1801b6106a006d83a7801b60da2006d8342801b6129a006d8471801b60ac2006d8208801b601d6006d8086801b600da007383c8801ce0e3600738396801ce160a007382ea801ce0f520073835f801ce08fa00738345801ce0e5e00738013801ce03f2007382008254a00db060d0036c121400db06d10036c17a400db041b0036c0edc00db03bd0036c0f0c00db047d0036c239400db068b0036c2c0400db06e9052e4017e14ce005f802b8017e0d1e005f85348017e12fe005f82108017e0846005f82318017e0502005f82958017e0972005f802f801b612de006d8577801b60b4609a2802fc0f3c00bf0057002fc1a3c00bf0995002fc16ac00bf0423002fc14ac00bf0421002fc12e400bf0a67002fc118c00bf0281002fc160c00bf06a3002fc1a6400bf06c3002fc136c00bf077d002fc022400bf0a69002fc26cc00bf097f002fc0f8c00bf00d3002fc1abc00bf06b7002fc120c00bf060d002fc121400bf05e9002fc188c00bf0677002fc11dc00bf00e3002fc1b6400bf065b002fc20ec00bf0293002fc174c00bf03e1002fc1e4c00bf0791002fc0b0c00bf041b002fc0edc00bf03c1002fc0f0c00bf08e5002fc1ea400bf047d002fc238c00bf068b002fc141400bf0521002fc2c4400bf0a73002fc1af400bf0133002fc017c00db03fb0036c0c4c00db03190036c0c3c00db06b90036c1a1400db009d0036c04e400db06050036c03a400db015703f74017e01c6005f82108017e0846005f82318017e0502005f82e98017e0a56005f825c8017e14ce005f802b8017e0d1e005f82c18017e0d46005f834c8017e0d86005f85348017e07c6005f80698017e0d5e005f835b8017e0906005f823b8017e0cb2005f85138017e0f3a005f80038017e14fa005f804e8017e143e005f810a8017e0c4a005f83428017e021209c6800fc188c003f0057000fc1a3c003f0a67000fc2514003f006b000fc19fc003f041d000fc017c003f005b000fc25bc003f065b000fc108c003f052b000fc1084003f04b9000fc118c003f0281000fc160c003f06a3000fc1a64003f06c3000fc29a4003f09b3000fc25fc003f00d3000fc1abc003f06b7000fc120c003f060d000fc1214003f05e9000fc19dc003f0477000fc136c003f06d9000fc0fb4003f070d000fc1c2c003f0007000fc11f4003f09ff000fc190c003f0b11000fc007c00db041b0036c0f0400db03bd0036c0f0c00db0a810036c239400db068b0036c07b400db01e10036c07cc00db01eb0036c189400db0a530036c276c00db08070036c1fec00db03fb0036c274c00db0a270036c22640139) (ReplayFast.packedGroup 3 0x4b90045c299c011705710045c160c011706a30045c1a64011706c30045c29a40117041f0045c038c011705e70045c177c0117007b0045c022401170a0f0045c26bc0117065b0045c29bc0117040f0045c16c4011703d70045c2434011709710045c2744011700850045c284c153500898293802260b4e008982ef826ba010b04790042c15cc08d50083820f8020e09d2008382b88020e10ae0083832b822920103041f0040c13a4010305710040c215c1149007f8534801fe083e007f8293801fe09d2007f82b8801fe079a007f853d801fe059a089c803ec29a400fb041f003ec149c00fb04e9003ec107400fb04b5003ec15c400fb03ed003ec032c00fb0aef003ec17941139007b82b8801ee0e1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe782c18039e0d4600e7834c8039e0d8600e780b88039e0cee00e785348039e136600e7826d8039e15de00e785198039e0c8600e784b78039e120200e7840d8039e129600e784a28039e112a00e7802a81bba0197041b0065c07fc019702050065c181c090100a5847880296128200a5832d802960c0209c48045c108c0117052b0045c10840117) (ReplayFast.packedGroup 0 0xe7832d8039e084600e782958039e084200e7825c8039e0ae2))))
def a15 : List (Nat × Nat) := [(15,0x366101078839019e0ba01d00d8062028), (44,0x6220d986942e810107e03c41c80cf06002e816e0a104200e806002d), (45,0x35896982c010107881c80c20540280134092020), (46,0x1800bd05d02d01580a1), (47,0x7883901bc0cf0528288122084), (54,0xd625a60b002000c205e02a014009a020), (57,0x1ac434a16004001840bc05002680e806c020), (58,0x8003fc1dc0e4051027c074036), (59,0x4001fe0f107202dc14409f), (61,0x1a5067830416609f), (62,0x188834a0f104f81fc08203f), (63,0x188834a0f105b827c09e00f), (64,0x6941e20e4068028012208e), (65,0x6941e20e4068027c12208e), (66,0x1b30700180074036), (68,0x3c41c80d0067829413e08e), (69,0x6cc34a0d0067827c074036), (82,0x5d00d283901a00cf0510278108021), (101,0x7f03c41dc0e406802c014408404081c00c2041), (115,0x18883661a5099830015c080037017804001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21807380086010e00218075800860c7a002184c68008602260021806e80086100e002183fd80086005200218376800860046002180108009e0b920027801380262005308070014c00a4021b0897030b4007e14ce001f82108007e0972001f82118007e0a56001f82c18007e02e2001f80718007e00b2001f83008007e0cfe001f82b88007e0bee001f85778007e00d6001f81e68007e07f6001f85348007e0d46001f834c8007e0116001f80528007e14de001f82f78007e000e001f83618007e0cee001f826d8007e0efa001f84d98007e1392001f808e8007e0246001f80848007e003e010d80438043601d6010d831e80436020e010d84c6804360cb6010d851980436040a010d80898043601ba010d808680456100e011583768045600520115844b8185a0227065b0089c20c4022709370089c02fc1289010d832d80436040a010d80a88043601ba010d83fd804360982010d8010804360fda010d809e80262003f0421000fc136c003f09c9000fc160c003f077d000fc022c003f0007000fc0424003f00e3000fc108c003f052b000fc299c003f0a69000fc15c4003f06a3000fc1a64003f00a5000fc29bc003f05ef000fc007c021b00eb0086c18f4021b098d0086c041c021b065b0086c081401cd010980a080426028606ec8083c0edc12790071826d801c609720071840d801c6112a0071802a81bba00d7006b0038c01c41289001f82b88007e0846001f82958007e0842001f825c8007e14ce001f85778007e01c6001f85348007e0b06001f83518007e0d32001f80458007e014a001f85378007e0bde001f80038007e02e2001f833b8007e1392001f820f8007e01a6001f826d8007e0db2001f853e8007e003e010782b98041e0d66010782338041e0d6e010781488041e09060107820d8041e0c1a010784df8041e090a010780768041e128a01078035801a2003f0423000fc14ac003f0a67000fc29a4003f00e3000fc15c4003f0583000fc1a8c003f0699000fc022c003f00a5000fc29bc003f05a7000fc17bc003f0007000fc1084003f04b9000fc05c4003f0677000fc2724003f041f000fc034c003f04db000fc1b64003f06af000fc11c4003f06b7000fc1934003f0483000fc106c003f060d000fc26fc003f0485000fc03b4003f0945000fc007c00d100ed80388252a00b30423002cc14ac00b30a67002cc29a400b303fb002cc038c00b30571002cc160c00b306a3002cc1a6400b3008b002cc029400b30a6f002cc169c00b305ef002cc001c00b30421002cc12e400b30171002cc19dc00b304db002cc1df400b309b3002cc272400b3041f002cc034c00b300d7002cc100c00b305db002cc178c00b30085002cc03ac00b300590076c2bbc01db0a7d0076c190c01db00870076c03fc01db0a270076c214c01db067f0076c047401db01230076c03b4020f05730083c1abc020f04710083c11cc020f06b70083c1934020f03410083c120c020f041b0083c0cf4020f09bf0083c186c020f007104a5403b6084600ed8295803b614d200ed8537803b60b4e00ed82f7803b607f600ed80768041e0b12010782338041e08ca0107819880d0201ff0421007fc26cc01ff0571007fc108c01ff052b007fc12e401ff0aef007fc021c01ff065b007fc07fc01cd00ed8211803b60a5600ed8534803b614de00ed82d3803b607f600ed806b803b6080600ed82f7803b6084200ed825c803b60b0600ed80b8803b601da00ff8232803fe024600ff808a803fe0cfe00ff8233803fe138a00ff8148803fe083600e68076c108c01db052b0076c29a401db0a6f0076c169c01db03fb0076c035c01db04030076c17bc01db04210076c12e401db05830076c05c401db064d0076c106c01db00e70076c289c01db067f0076c047401db04670076c0bdc01db03430076c0d0401db05bd0076c0bc401a900598211801660a56005985338016614d2005981fd8016601c6005982b8801660b0600598351801660d320059804580166014a00598537801660b4e0059806b801660bc600598042801660bde00598210801660972005980b880166083e0059842e80166113a0059802c803b60cfe00ed808e803b6024600ed8076803fe08c600ff8233803fe08ca00ff8154803fe055a00ff8148803fe068200ff82dc803fe06be00ff817b81ed201db04230076c14ac01db05a70076c15cc01db06490076c11c401db04730076c0d0401db08cf0076c094c0b7100eb8237803ae0ae6047c8043c136c010f04b90043c0604010f018503774016614ce005985348016607f60059807180166084600598295801660ae2005982c1801660d460059834c801660116005980528016614de0059804080166083e0059842b801660b4e0059806b801660bc600598042801660bde005982108016609b6005983be80166010e0059825c80166113a005981cc8016601da005981ed801660b560059802c803ae01d600ff83e1803fe066600ff812c803fe003e03788076c0f8401db00d30076c0fec01db00ed007fc1ddc01ff0649007fc0f6401ff06b3007fc119401ff09f7007fc04540d7100ed82b8803b6083e00ed83b2803b607c200ed81e7803b604a600ed845e803b604ba00ed82c4803b6078a00ed83b3803b6080e00ed841b803b60a1e095e802cc299c00b30a69002cc0fec00b300e3002cc108c00b3052b002cc15c400b30583002cc1a8c00b30699002cc022c00b300a5002cc29bc00b30081002cc107c00b30857002cc0e6400b3089d002cc271400b305a7002cc035c00b305e3002cc021400b305db002cc17bc00b30421002cc136c00b3077d002cc06b400b30995002cc251400b305ab002cc03ac00b307c3002cc08e400b30333002cc096400b3095b002cc0de400b3037d002cc0d2c00b100eb8333803ae084200eb825c803ae084600eb8295803ae01a600eb81fd803ae0b1200eb8075803b60eee00ed812c803b60de600ed82b0803b60d5e00ed8238803b601aa00ed808a81ae201d70a290075c08dc01d705bd0075c14ec0df1) (ReplayFast.packedGroup 3 0x1130013c0704004f00dd0013c0764004f08050013c2094004f09470013c1f64004f00bf0013c0304004f09450013c264c004f06170013c0284004f05b70013c1294004f08410013c101c1025002382f18008e0846002382958008e0b4e002380718008e07fa002380a38008e01d6002381da8008e00de002383268008e0046002782448009e07920027833a8009e11b20027827981eea004705c90011c19cc004703c50011c1e0400470551037c400860cb600218519800860ae200218211800860a5600218210800860972002185338008615de00218537800860bde002182c1800860d460021834c800860d86002180b8800860cee0021826d800860efa00218534800861366002184e48008601c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b0011c029400470a6f0011c169c004705ef0011c001c004706c30011c19dc004704db0011c1df4004701ad0011c06fc004709b30011c27240047065b0011c28cc004700210011c008c004f06ed0013c0514004f04cd0013c132c004f04c70013c03ac004f03b50013c01bc004f063d0013c0dec004f04090013c28ac004f098d0013c1034004f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b90011c108c0047052b0011c160c004701710011c038c004706010011c19fc004705710011c17dc00470aef0011c01ac004703cd0011c29a4004706a30011c1a640047) (ReplayFast.packedGroup 0 0x470a670011c10840047))))))
def a16 : List (Nat × Nat) := [(15,0xd9869419e0b00308144074036), (16,0x3661a506803001600ae0400178074036018008003e00e), (17,0x6cc34a0e1068033c1800b00478200074036), (20,0x5a62aa04780bc05b01f008003e00e), (44,0x6cc34a0cf0470144074036), (53,0x6220d280c405e011), (56,0x155026612e037019007c03301800bc05a00e), (67,0x26607f037819006602f), (117,0x1b307f01f8074036), (118,0x3661a509703900dc03e01780a402200e), (127,0x18883661a5099830015c07f030817804001f), (131,0x6941fe0f1072033c1820b3), (132,0x266072030817c0a801f), (137,0xc445a60d2850018008003e80f8060020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x11b83b58046e05ee011b855b8046e0bda011b82c48046e072a08d6808cc043402330573008cc119c0233011902324006e0bc6001b82028006e14de001b82d38006e07f6001b81f98006e1106001b857a8006e1072001b83328006e0036011b800082002022b0a67008ac29a4022b0423008ac14ac022b0115008dc16e402370339008dc0e840237094d03994045607f601158333804560c1201158086804560ae6011582338045602320464806ec107c01bb001f006ec108c01bb052b006ec038c01bb0059006ec180401bb05f7006ec0fec01bb0a67006ec29a401bb0571006ec160c01bb06a3006ec1a6401bb008b006ec029401bb0a6f006ec214c01bb0247006ec1e6401bb0263006ec186c01bb0361006ec001c01bb065b006ec28cc01bb0421006ec12e401bb0aef006ec05c401bb067f006ec0f3401bb06c3006ec19dc01bb04db006ec1df401bb09b3006ec107401bb00dd008ac03ac022b0087008ac07dc022b01fb008ac2594022b098d008ac280c022b0485008ac17a4022b08e3008ac0ce4022b0667008ac1824022b010d008ac15cc022b0467008ac046408c9010d82388043602320472806ec107c01bb0423006ec14ac01bb00e3006ec180401bb05f7006ec299c01bb0a69006ec15c401bb0583006ec1a8c01bb0699006ec022c01bb00a5006ec29bc01bb0853006ec091c01bb0799006ec098c01bb0361006ec178c01bb05a7006ec025401bb00dd0086c1624021b05b90086c1544021b054f0086c199c021b07bb0086c1e04021b07cf0086c0ab4021b0aa70086c2ab4021b0609055e40376083200dd820f80376084600dd82958037601c600dd8300803760bee00dd85338037614d200dd82b8803760b0600dd8351803760d3200dd804580376014a00dd85378037610a600dd8123803760f3200dd81308037606c200dd8202803760cb600dd82f780376084200dd826d803760efa00dd810580376018200dd84c6803760faa00dd81d080376082600dd84a681cca018305e30060c169c018304170060c0804018300230060c1eec01830ac90060c15a4018307b10060c28bc0183038b02364008e04b6002381b08008e0bc6002381818008e0f6a002385518008e0a6e002381748008e0cce0ad2800fc0164003f0423000fc14ac003f0a67000fc29a4003f03fb000fc038c003f0571000fc160c003f06a3000fc1a64003f008b000fc0294003f0a6f000fc169c003f05ef000fc007c004700850011c178c004700270011c196c004700230060c106c0183037b0060c181c018303790060c19340183098d0060c07dc018300eb0060c0284018304f30060c1544018305f50060c16240183055d03e7402860b4e00a183dd802860f0208d88013c178c004f04230013c14ac004f05a70013c17bc004f05710013c107c004f05bf0013c0f0c004f08590013c1754004f05850013c2644004f03790013c0334004f073b0013c1d14004f024b0013c16ac004f02670013c1f5c004f07bd0013c145c0e1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x98d0005c101c0017000b002ac02fc00ab06ef002ac200400ab00550030c0184102d001b804e8006e0bc6001b82118006e0a56001b80718006e00b2001b82fb8006e07f6001b80458006e000e001b85338006e14d2001b82b88006e0b06001b83518006e0d32001b80528006e14de001b820f8006e003e001b84298006e0cb6001b85198006e0842001b825c8006e02e2001b83008006e0cfe001b85778006e00d6001b81e68006e0bde001b83618006e09b6001b83be8006e0252001b84d98006e083a001b81238006e06c2001b830d8006e0f32001b81318006e04c2001b806e8006e1262001b80438006e01d6001b808a8006e131a001b80898006e01b6001b800d8046e0cce011b808c8046e0f16) (ReplayFast.packedGroup 1 0x5c17bc001706c30005c136c0017077d0005c04a4001709b30005c199c001701190005c0fdc0017000f0005c0d14001705f90005c20e40017))))
def a17 : List (Nat × Nat) := [(5,0x6222e806cc34a0f107683901c20d0064028811e08403601800a204e02080e806c03401980c005e02d011008002200e), (13,0x1b30d284001d20e10288138074036), (15,0x6cc34a0cf0580144074036), (17,0x4001fe0fc07883b81d60e9072038419e0c705882b414a08f), (19,0x6cc34a0f107203841a00cf06082c0108036), (80,0x10007f83c41c80de068033c18c0b005102100fc070), (96,0x2000ff07883ac1d20e4070834019e0b1056829414408f04081f4082036), (134,0x1980c805d0144074011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1433 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1433 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1433 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1433 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1433 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1433 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1433 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1433 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1433 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1433 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1433 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1433 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1433 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1433 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1433 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1433 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1433 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1433 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1433 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1433 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1433 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1433 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1433 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1433 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1433 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1433 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1433 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1433 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1433 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1433 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1433 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1433 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1433 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1433 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1433 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1433 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1433 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1433 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1433 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1433 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1433 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1433 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1433 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1433 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1433 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1433 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1433 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1433 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1433 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1433 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1433 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1433 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1433 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1433 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1433 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1433 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1433 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1433 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1433 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1433 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1433 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1433 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1433 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1433 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 14, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1433 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4110) : outRef i%2≠0 → outRef i/2<1433 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
    · by_cases he0_8 : i<512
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
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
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
        · by_cases he12_14 : i<896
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
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
        · by_cases he16_18 : i<1152
          · by_cases he16_17 : i<1088
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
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
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases he24_28 : i<1792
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
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
          · by_cases he30_31 : i<1984
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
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
      · by_cases he40_44 : i<2816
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
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
          · by_cases he50_51 : i<3264
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
        · by_cases he52_54 : i<3456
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4110 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4110 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4110 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4110 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4110 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4110 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4110 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4110 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4110 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4110 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4110 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4110 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4110 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4110 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4110 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4110 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4110 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4110 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4110 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4110 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4110 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4110 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 25, newAt (1408+i.val)<4110 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1433) : newAt i<4110 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
